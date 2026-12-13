import {
  checkedUint, computationBinding, decodeLedgerCbor, domainStateRoot, equalBytes, executionFrontierHash,
  expectTag, exportId, fixedBytes, inputFrontierHash, MAX_CBOR_BYTES, sha256, U64_MAX,
  type Bytes32, type ClaimBundle, type ComputationBinding, type ComputationFact, type ProofBackendDescriptor,
  type ProofReceipt, type ProofSoundnessModel, type SignatureVerifier, type StateOrValueRef, type VerifiedSettlementBatch,
} from '@chronolog-ledger/core'
import {
  ESCROW_V1_REF, Rejection, settlementInputFrontier, type AuthoritySnapshot, type BatchContext,
} from '@chronolog-ledger/crl-ref'
import { digest, encode, requireRule, verifyLedgerFact } from './certificates.js'
import { decodeTransitionWitness } from './settlement-cbor.js'
import { CrlWasmInterpreter } from './wasm-interpreter.js'
import { encodeTransitionWitness, verifyStep, type TransitionWitness } from './witness.js'
import { outboxExportCore } from './workspace.js'

type Failure = { readonly ok: false; readonly code: string }
type Verification = Failure | {
  readonly ok: true
  readonly publicJournalDigest: Bytes32
  readonly fuelUsed: bigint
}

/** Synchronous ledger boundary for CR-8. Digests remain binary and fuel is exact. */
export interface LedgerProofBackend {
  readonly descriptor: ProofBackendDescriptor
  verify(receipt: ProofReceipt, expectedRelationId: Bytes32, publicInputs: Uint8Array, fuelBudget: bigint): Verification
}

export interface ValidityProofPins {
  /** From verifier configuration, independently of the portable claim. */
  readonly expected: ProofBackendDescriptor
  readonly preDomainStateRoot: Bytes32
  readonly fuelBudget: bigint
}

export type ValidityProofResult = Failure | {
  readonly ok: true
  readonly fact: Extract<ComputationFact, { kind: 'validity-proven' }>
  readonly fuelUsed: bigint
}

const fail = (code: string): Failure => ({ ok: false, code })
const mismatch = 'CORROBORATION_BINDING_MISMATCH'
const soundness = new Set<ProofSoundnessModel>([
  'transparent-pq-128', 'transparent-pq-conjectured', 'transparent-classical-96', 'custom-qualified',
])
const isDigest = (x: unknown) => x instanceof Uint8Array && x.length === 32
const fuelValid = (n: bigint) => typeof n === 'bigint' && n >= 0n && n <= U64_MAX

function matches(a: ProofBackendDescriptor, b: ProofBackendDescriptor) {
  return a.backendId === b.backendId && a.securityProfile === b.securityProfile &&
    a.soundnessModel === b.soundnessModel && isDigest(b.relationId) && equalBytes(a.relationId, b.relationId) &&
    isDigest(b.verifierDigest) && equalBytes(a.verifierDigest, b.verifierDigest) &&
    isDigest(b.imageDigest) && equalBytes(a.imageDigest, b.imageDigest)
}

function copyDescriptor(d: ProofBackendDescriptor): ProofBackendDescriptor {
  const { backendId, securityProfile, soundnessModel, relationId, verifierDigest, imageDigest } = d
  return { backendId, securityProfile, soundnessModel, relationId: new Uint8Array(relationId),
    verifierDigest: new Uint8Array(verifierDigest), imageDigest: new Uint8Array(imageDigest) }
}

/** Draft ledger journal = SHA-256 of these strict CBOR bytes. The binding includes
 * both frontier hashes, output and dependencies. The reference additionally
 * identifies the post-root and the particular export, object or query. */
export function ledgerProofPublicInputs(descriptor: ProofBackendDescriptor, preDomainStateRoot: Bytes32,
    binding: ComputationBinding, reference: StateOrValueRef): Uint8Array {
  fixedBytes(binding.logId)
  if (binding.contractHash !== null) fixedBytes(binding.contractHash)
  checkedUint(binding.epoch)
  fixedBytes(binding.programHash)
  fixedBytes(binding.configHash)
  fixedBytes(binding.inputFrontierHash)
  fixedBytes(binding.executionFrontierHash)
  fixedBytes(binding.dependencyCommitmentsDigest)
  fixedBytes(reference.domainStateRoot)
  if (!equalBytes(fixedBytes(reference.claimedOutputDigest), fixedBytes(binding.claimedOutputDigest)))
    throw new TypeError(mismatch)
  return encode([copyDescriptor(descriptor), fixedBytes(preDomainStateRoot), binding, reference])
}

export class LedgerProofBackendRegistry {
  readonly #backends = new Map<string, LedgerProofBackend>()

  register(backend: LedgerProofBackend): void {
    const d = backend.descriptor
    if (typeof d.backendId !== 'string' || !d.backendId.trim() || typeof d.securityProfile !== 'string' ||
        !d.securityProfile.trim() || !soundness.has(d.soundnessModel) || !isDigest(d.relationId) ||
        !isDigest(d.verifierDigest) || !isDigest(d.imageDigest) || typeof backend.verify !== 'function')
      throw new TypeError('PROOF_BACKEND_INVALID')
    if (this.#backends.has(d.backendId)) throw new TypeError('PROOF_BACKEND_ALREADY_REGISTERED')
    const descriptor = copyDescriptor(d)
    const verify = backend.verify.bind(backend)
    this.#backends.set(d.backendId, {
      descriptor,
      verify: (...args) => matches(descriptor, backend.descriptor) ? verify(...args) : fail('PROOF_BACKEND_MISMATCH'),
    })
  }

  get(backendId: string): LedgerProofBackend | undefined {
    const backend = this.#backends.get(backendId)
    return backend && { descriptor: copyDescriptor(backend.descriptor), verify: backend.verify }
  }

  qualifiedDescriptors(): ReadonlyMap<string, ProofBackendDescriptor> {
    return new Map(Array.from(this.#backends, ([id, backend]) => [id, copyDescriptor(backend.descriptor)] as const))
  }

  /** Verifies computation only. The caller separately verifies ordering, authority,
   * availability and the provenance of the pre-state. */
  verifyValidityProofExecution(bundle: ClaimBundle, receipt: ProofReceipt, pins: ValidityProofPins): ValidityProofResult {
    const { expected, preDomainStateRoot, fuelBudget } = pins
    const backend = this.#backends.get(receipt.backendId)
    if (!backend) return fail('PROOF_BACKEND_UNKNOWN')
    const d = backend.descriptor
    if (!matches(d, expected)) return fail('PROOF_BACKEND_MISMATCH')
    if (!isDigest(receipt.relationId) || !equalBytes(d.relationId, receipt.relationId)) return fail('PROOF_RELATION_MISMATCH')
    if (!fuelValid(fuelBudget)) return fail('PROOF_FUEL_INVALID')
    if (Object.keys(receipt).length !== 5 || !isDigest(receipt.publicJournalDigest) || !isDigest(receipt.receiptDigest) ||
        !(receipt.receiptCbor instanceof Uint8Array) || receipt.receiptCbor.length > MAX_CBOR_BYTES ||
        !equalBytes(sha256(receipt.receiptCbor), receipt.receiptDigest)) return fail('PROOF_RECEIPT_INVALID')

    let binding: ComputationBinding, inputs: Uint8Array
    try {
      const { coverage: f, execution: e, subject: s, artifacts } = bundle
      const x = artifacts.certifiedFrontier.execution
      if (bundle.schema !== 'chronolog-claim-bundle/v1-draft' || !e || !x ||
          f.kind !== 'settlement-batch' || f.orderingMode !== 'settled-sequence' ||
          !equalBytes(s.logId, f.logId) || s.domainId !== f.domainId || s.epoch !== f.epoch ||
          !s.contractHash || !equalBytes(s.contractHash, f.contractHash) ||
          s.authorityHeight !== f.authorityLink.authorityHeight || !equalBytes(s.authorityRoot, f.authorityLink.authorityRoot) ||
          !equalBytes(e.domainStateRoot, s.stateOrValueRef.domainStateRoot) ||
          bundle.dependencyCommitments.length !== bundle.requiredDependencies.length ||
          bundle.requiredDependencies.some((slot, i) => !equalBytes(slot.commitment, fixedBytes(bundle.dependencyCommitments[i]!))))
        return fail(mismatch)
      binding = structuredClone(computationBinding(bundle))
      if (!equalBytes(binding.inputFrontierHash, e.inputFrontierHash) ||
          !equalBytes(binding.inputFrontierHash, inputFrontierHash(x.executedInputFrontier)) ||
          !equalBytes(binding.executionFrontierHash, executionFrontierHash(x.executionFrontier))) return fail(mismatch)
      const cert = x.executionCert
      if (cert.kind === 'validity-proof' && (cert.backendId !== d.backendId || !equalBytes(cert.relationId, d.relationId) ||
          !equalBytes(cert.verifierDigest, d.verifierDigest) || !equalBytes(cert.imageDigest, d.imageDigest) ||
          !equalBytes(cert.receiptCbor, receipt.receiptCbor))) return fail('PROOF_BACKEND_MISMATCH')
      inputs = ledgerProofPublicInputs(d, preDomainStateRoot, binding, s.stateOrValueRef)
    } catch (error) {
      if (error instanceof TypeError || error instanceof RangeError) return fail(mismatch)
      throw error
    }

    const publicJournalDigest = sha256(inputs)
    if (!equalBytes(publicJournalDigest, receipt.publicJournalDigest)) return fail(mismatch)
    const receiptDigest = new Uint8Array(receipt.receiptDigest)
    const result = backend.verify(structuredClone(receipt), new Uint8Array(d.relationId), inputs, fuelBudget)
    if (!result.ok) return result
    if (!fuelValid(result.fuelUsed) || result.fuelUsed > fuelBudget) return fail('PROOF_FUEL_INVALID')
    if (!isDigest(result.publicJournalDigest) || !equalBytes(result.publicJournalDigest, publicJournalDigest)) return fail(mismatch)
    return { ok: true, fuelUsed: result.fuelUsed, fact: {
      kind: 'validity-proven', ...copyDescriptor(d), binding, publicJournalDigest, receiptDigest,
    } }
  }
}

export interface ReferenceStepOptions {
  readonly wasmBytes: Uint8Array
  readonly batch: VerifiedSettlementBatch
  readonly priorFactCount: bigint
  readonly authority: AuthoritySnapshot
  readonly perStatementMaxFuel: bigint
  readonly verifySignature?: SignatureVerifier
  /** Explicit policy simulation only. No security level is inferred from WASM execution. */
  readonly simulatedSoundness: ProofSoundnessModel
}

/** TEST ONLY. A transparent witness and one WASM re-execution of escrow_v1 Release.
 * This is neither a STARK nor a qualified PQ backend. Never register for value movement.
 * Both parties supply the same verified batch and authority snapshot independently. */
export function createReferenceStepProofBackend(options: ReferenceStepOptions): LedgerProofBackend & {
  prove(witness: TransitionWitness): ProofReceipt
} {
  const { wasmBytes, verifySignature, perStatementMaxFuel, simulatedSoundness } = options
  const batch = structuredClone(options.batch), authority = structuredClone(options.authority)
  const f = settlementInputFrontier(batch, options.priorFactCount)
  const fact = batch.orderedFacts[0]
  requireRule(batch.orderedFacts.length === 1 && fact?.intent && verifyLedgerFact(fact) &&
    !Object.keys(f.dependencies).length && checkedUint(perStatementMaxFuel) > 0n, 'PROOF_STEP_INVALID')
  const intent = fact.intent
  const interpreter = new CrlWasmInterpreter(wasmBytes)
  const descriptor: ProofBackendDescriptor = {
    backendId: 'reference-escrow-release', securityProfile: 'test-only-witness-reexecution',
    soundnessModel: simulatedSoundness, relationId: digest(['escrow_v1', 'Release', ESCROW_V1_REF[1]]),
    verifierDigest: sha256(wasmBytes), imageDigest: ESCROW_V1_REF[1].slice(),
  }
  const ctx: BatchContext = {
    authority, authorityCut: batch.authorityCut, verifySignature, height: f.height, batchIndex: 0,
    effectiveTimeMs: f.effectiveTimeMs, orderingMode: 'settled-sequence', factId: fact.factId,
    principalId: fact.principalId, agreements: fact.agreements, remainingStatementFuel: perStatementMaxFuel - 1n,
  }
  const inputHash = inputFrontierHash(f)

  function run(witness: TransitionWitness, budget: bigint) {
    requireRule(fuelValid(budget) && budget > 0n, 'PROOF_FUEL_INVALID')
    const h = witness.domainHeader, pre = domainStateRoot(h)
    requireRule(equalBytes(h.logId, f.logId) && h.domainId === f.domainId, mismatch)
    // Same dispatch charge as DomainFoldEngine. Cap WASM work independently
    // of the statement limit committed by the execution being verified.
    let remaining = budget - 1n, budgetExceeded = false
    const wasmInterpreter: NonNullable<BatchContext['wasmInterpreter']> = {
      runProgram(program, view, redeemer, limit) {
        const cap = limit < remaining ? limit : remaining
        const result = interpreter.runProgram(program, view, redeemer, cap)
        if (result.result.tag === 'fuelExhausted' && remaining < limit) budgetExceeded = true
        remaining -= result.steps
        return result
      },
    }
    let step: ReturnType<typeof verifyStep>
    try { step = verifyStep(pre, witness, intent, { ...ctx, wasmInterpreter }) }
    catch (err) {
      if (budgetExceeded) throw new Rejection('PROOF_FUEL_INVALID')
      throw err
    }
    if (budgetExceeded) throw new Rejection('PROOF_FUEL_INVALID')
    if (!step.ok) throw new Rejection(step.code === 'predicate:fuel_exhausted' ? 'PROOF_FUEL_INVALID' : step.code)
    const effect = step.effects[0]
    requireRule(step.effects.length === 1 && effect?.effectKind === 'escrow.released', 'PROOF_STEP_INVALID')
    const core = outboxExportCore(effect), domainRoot = step.postDomainStateRoot, fuelUsed = step.fuelUsed + 1n
    const execution = { inputFrontierHash: inputHash, domainStateRoot: domainRoot, statementFuelUsed: fuelUsed }
    const binding: ComputationBinding = {
      logId: f.logId, domainId: f.domainId, epoch: f.epoch, contractHash: f.contractHash,
      programHash: ESCROW_V1_REF[1], configHash: h.paramsRoot ?? digest([]),
      inputFrontierHash: inputHash, executionFrontierHash: executionFrontierHash(execution),
      claimedOutputDigest: core.payloadDigest, dependencyCommitmentsDigest: digest([digest(f.authorityLink)]),
    }
    const inputs = ledgerProofPublicInputs(descriptor, pre, binding, {
      kind: 'certified-export', exportId: exportId(core), domainStateRoot: domainRoot, claimedOutputDigest: core.payloadDigest,
    })
    return { inputs, fuelUsed }
  }

  return {
    get descriptor() { return copyDescriptor(descriptor) },
    prove(witness) {
      const { inputs } = run(witness, U64_MAX)
      const publicJournalDigest = sha256(inputs)
      const receiptCbor = encode([publicJournalDigest, encodeTransitionWitness(witness)])
      return { backendId: descriptor.backendId, relationId: descriptor.relationId.slice(),
        publicJournalDigest, receiptCbor, receiptDigest: sha256(receiptCbor) }
    },
    verify(receipt, relation, publicInputs, fuelBudget) {
      try {
        if (receipt.backendId !== descriptor.backendId || !equalBytes(relation, descriptor.relationId) ||
            !equalBytes(receipt.relationId, relation)) return fail('PROOF_RELATION_MISMATCH')
        if (!equalBytes(sha256(receipt.receiptCbor), receipt.receiptDigest)) return fail('PROOF_RECEIPT_INVALID')
        const tuple = expectTag(decodeLedgerCbor(receipt.receiptCbor), 'array').items
        if (tuple.length !== 2) return fail('PROOF_RECEIPT_INVALID')
        const publicJournalDigest = sha256(publicInputs)
        if (!equalBytes(expectTag(tuple[0], 'bytes').value, publicJournalDigest) ||
            !equalBytes(receipt.publicJournalDigest, publicJournalDigest)) return fail(mismatch)
        const witness = decodeTransitionWitness(expectTag(tuple[1], 'bytes').value)
        const result = run(witness, fuelBudget)
        if (!equalBytes(result.inputs, publicInputs)) return fail(mismatch)
        return { ok: true, publicJournalDigest, fuelUsed: result.fuelUsed }
      } catch (error) {
        if (error instanceof Rejection) return fail(error.code)
        if (error instanceof TypeError || error instanceof RangeError) return fail('PROOF_RECEIPT_INVALID')
        throw error
      }
    },
  }
}

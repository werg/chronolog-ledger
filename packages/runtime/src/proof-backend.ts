import {
  checkedUint, compareBytes, decodeLedgerCbor, encodeLedgerCbor, equalBytes, executionFrontierHash, expectTag, fixedBytes, fromHex,
  MAX_CBOR_BYTES, prefixedHash, sha256, toCbor, toHex, U64_MAX,
  type Bytes32, type ComputationBinding, type ComputationFact, type ProofBackendDescriptor, type ProofReceipt,
  type ProofSoundnessModel, type TransitionIntent,
} from '@chronolog-ledger/core'
import { ESCROW_V1_REF } from '@chronolog-ledger/ledger-program'
import { Rejection, type BatchContext } from '@chronolog-ledger/ledger-program'
import { CRL_INTERPRETER_SHA256, CrlWasmInterpreter } from './wasm-interpreter.js'
import {
  decodeTransitionWitness, effectRequestKey, effectsDigest, encodeTransitionWitness, verifyStep, witnessStateDigest,
  type EffectRequest, type TransitionWitness,
} from './witness.js'

type Failure = { readonly ok: false; readonly code: string }
type Verification = Failure | {
  readonly ok: true
  readonly publicJournalDigest: Bytes32
  readonly fuelUsed: bigint
}

const encode = (x: unknown) => encodeLedgerCbor(toCbor(x))
const digest = (x: unknown) => sha256(encode(x))
function requireRule(condition: unknown, code: string): asserts condition {
  if (!condition) throw new Rejection(code)
}

/** Synchronous ledger boundary for CR-8. Digests remain binary and fuel is exact. */
export interface LedgerProofBackend {
  readonly descriptor: ProofBackendDescriptor
  verify(receipt: ProofReceipt, expectedRelationId: Bytes32, publicInputs: Uint8Array, fuelBudget: bigint): Verification
}

/** A Chronolog final cut: the domain's facts authored through `throughMs` are final. */
export interface ChronologCut {
  readonly logId: Bytes32
  readonly domain: string
  readonly throughMs: bigint
}

/**
 * What a one-step validity proof proves: the ledger transition of Chronolog fact `factId` (ledger
 * transaction `txId`) took the ledger tables from `preStateDigest` to `postStateDigest`
 * (`ledgerStateRoot`, the tables root), spent `statementFuelUsed` statement fuel and intended the effects digested
 * by `effectsDigest` under the Chronolog effect ids of request `effectRequestKey` (the fact's
 * `commandRequestKey`), with its predicates (`programRefs`) run by the CRL interpreter `interpreterDigest`.
 * `cut` names the Chronolog final cut the fact is in, when the verifier needs one.
 */
export interface LedgerStepStatement {
  readonly logId: Bytes32
  readonly domainId: string
  readonly factId: Bytes32
  readonly txId: Bytes32
  readonly preStateDigest: Bytes32
  readonly postStateDigest: Bytes32
  readonly statementFuelUsed: bigint
  readonly interpreterDigest: Bytes32
  /** Sorted digests of the predicate programs the transition invoked (`escrow_v1` is `ESCROW_V1_REF`). */
  readonly programRefs: readonly Bytes32[]
  /** The fact's Chronolog request (`commandRequestKey`): its effect ids derive from it and the slots. */
  readonly effectRequestKey: Bytes32
  /** `effectsDigest(effects, request)`: each effect intention with the effect id it is released under. */
  readonly effectsDigest: Bytes32
  readonly cut: ChronologCut | null
}

export interface ValidityProofPins {
  /** From verifier configuration, independently of the portable claim. */
  readonly expected: ProofBackendDescriptor
  /** The pre-state the verifier trusts (from its own replica or an earlier verified step). */
  readonly preStateDigest: Bytes32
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

const bytes32 = (x: Uint8Array) => new Uint8Array(fixedBytes(x))
/** A validated copy carrying exactly the statement's fields. Throws TypeError or RangeError. */
function copyStatement(s: LedgerStepStatement): LedgerStepStatement {
  if (typeof s.domainId !== 'string' || !Array.isArray(s.programRefs)) throw new TypeError('ledger step statement')
  const programRefs = s.programRefs.map(bytes32)
  if (programRefs.some((r, i) => i > 0 && compareBytes(programRefs[i - 1]!, r) >= 0)) throw new TypeError('program refs unsorted')
  let cut: ChronologCut | null = null
  if (s.cut !== null) {
    if (typeof s.cut.domain !== 'string') throw new TypeError('ledger step cut')
    cut = { logId: bytes32(s.cut.logId), domain: s.cut.domain, throughMs: checkedUint(s.cut.throughMs) }
  }
  return {
    logId: bytes32(s.logId), domainId: s.domainId, factId: bytes32(s.factId), txId: bytes32(s.txId),
    preStateDigest: bytes32(s.preStateDigest), postStateDigest: bytes32(s.postStateDigest),
    statementFuelUsed: checkedUint(s.statementFuelUsed), interpreterDigest: bytes32(s.interpreterDigest), programRefs,
    effectRequestKey: bytes32(s.effectRequestKey), effectsDigest: bytes32(s.effectsDigest), cut,
  }
}

/**
 * The evidence framework's `ComputationBinding` for a ledger step. A page log has no settlement
 * contract (`contractHash: null`) and no settlement input frontier: the input
 * hash commits to the step's input instead (cut, fact, transaction, pre-state and request), and the
 * execution frontier to the post-state and statement fuel. The program hash commits to the
 * interpreter and predicate pins; no dependency is required.
 */
export function ledgerStepBinding(statement: LedgerStepStatement): ComputationBinding {
  const s = copyStatement(statement)
  const inputFrontierHash = prefixedHash('chronolog-ledger/step-input/v3',
    encode([s.cut, s.factId, s.txId, s.preStateDigest, s.effectRequestKey]))
  return {
    logId: s.logId, domainId: s.domainId, contractHash: null,
    programHash: prefixedHash('chronolog-ledger/step-programs/v1', encode([s.interpreterDigest, s.programRefs])),
    configHash: digest([]), inputFrontierHash,
    executionFrontierHash: executionFrontierHash({ inputFrontierHash, domainStateRoot: s.postStateDigest,
      statementFuelUsed: s.statementFuelUsed }),
    claimedOutputDigest: s.effectsDigest, dependencyCommitmentsDigest: digest([]),
  }
}

/** Ledger journal = SHA-256 of these strict CBOR bytes: the descriptor, the statement and its binding. */
export function ledgerProofPublicInputs(descriptor: ProofBackendDescriptor, statement: LedgerStepStatement): Uint8Array {
  const s = copyStatement(statement)
  return encode([copyDescriptor(descriptor), s, ledgerStepBinding(s)])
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
  verifyValidityProofExecution(statement: LedgerStepStatement, receipt: ProofReceipt, pins: ValidityProofPins): ValidityProofResult {
    const { expected, preStateDigest, fuelBudget } = pins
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
      const s = copyStatement(statement)
      if (!isDigest(preStateDigest) || !equalBytes(s.preStateDigest, preStateDigest)) return fail(mismatch)
      binding = ledgerStepBinding(s)
      inputs = ledgerProofPublicInputs(d, s)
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
  /** The CRL interpreter; it must be the pinned build (`CRL_INTERPRETER_SHA256`). */
  readonly wasmBytes: Uint8Array
  readonly logId: Bytes32
  readonly domainId: string
  /** The Chronolog fact's transition and the context every replica derives for it. */
  readonly intent: TransitionIntent
  readonly context: Omit<BatchContext, 'wasmInterpreter' | 'programs'>
  /** The fact's Chronolog request (log, partition, author, `commandId`), as every replica reads it from the fact. */
  readonly request: EffectRequest
  readonly cut?: ChronologCut | null
  /** Explicit policy simulation only. No security level is inferred from WASM execution. */
  readonly simulatedSoundness: ProofSoundnessModel
}

/** TEST ONLY. A transparent witness and one WASM re-execution of escrow_v1 Release.
 * This is neither a STARK nor a qualified PQ backend. Never register for value movement.
 * Prover and verifier supply the same Chronolog fact (intent and context) independently. */
export function createReferenceStepProofBackend(options: ReferenceStepOptions): LedgerProofBackend & {
  prove(witness: TransitionWitness): { statement: LedgerStepStatement; receipt: ProofReceipt }
} {
  const { wasmBytes, domainId, simulatedSoundness } = options
  const logId = bytes32(options.logId), intent = structuredClone(options.intent), cut = options.cut ?? null
  const c = options.context
  const context: Omit<BatchContext, 'wasmInterpreter' | 'programs'> = {
    ...c, factId: bytes32(c.factId), authority: structuredClone(c.authority),
    ...(c.agreements && { agreements: structuredClone(c.agreements) }),
  }
  const request: EffectRequest = { logId: options.request.logId, topic: options.request.topic,
    partition: options.request.partition, author: options.request.author, commandId: options.request.commandId }
  let requestKey: Bytes32
  try { requestKey = effectRequestKey(request) } catch { throw new Rejection('PROOF_STEP_INVALID') }
  requireRule(equalBytes(intent.body.logId, logId) && intent.body.domainId === domainId && request.logId === toHex(logId) &&
    checkedUint(context.remainingStatementFuel) > 0n, 'PROOF_STEP_INVALID')
  const interpreter = new CrlWasmInterpreter(wasmBytes, CRL_INTERPRETER_SHA256)
  const interpreterDigest = fromHex(CRL_INTERPRETER_SHA256)
  const descriptor: ProofBackendDescriptor = {
    backendId: 'reference-escrow-release', securityProfile: 'test-only-witness-reexecution',
    soundnessModel: simulatedSoundness, relationId: digest(['escrow_v1', 'Release', ESCROW_V1_REF[1]]),
    verifierDigest: interpreterDigest.slice(), imageDigest: ESCROW_V1_REF[1].slice(),
  }

  function run(witness: TransitionWitness, budget: bigint) {
    requireRule(fuelValid(budget) && budget > 0n, 'PROOF_FUEL_INVALID')
    const pre = { logId, domainId, stateDigest: witnessStateDigest(witness) }
    // Cap WASM work independently of the statement limit committed by the execution being verified.
    let remaining = budget, budgetExceeded = false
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
    try { step = verifyStep(pre, witness, intent, { ...context, wasmInterpreter }) }
    catch (err) {
      if (budgetExceeded) throw new Rejection('PROOF_FUEL_INVALID')
      throw err
    }
    if (budgetExceeded) throw new Rejection('PROOF_FUEL_INVALID')
    if (!step.ok) throw new Rejection(step.code === 'predicate:fuel_exhausted' ? 'PROOF_FUEL_INVALID' : step.code)
    requireRule(step.effects.length === 1 && step.effects[0]!.topic === 'escrow.released', 'PROOF_STEP_INVALID')
    const statement: LedgerStepStatement = {
      logId, domainId, factId: context.factId, txId: step.txId,
      preStateDigest: pre.stateDigest, postStateDigest: step.postStateDigest, statementFuelUsed: step.fuelUsed,
      interpreterDigest, programRefs: step.programRefs, effectRequestKey: requestKey,
      effectsDigest: effectsDigest(step.effects, request), cut,
    }
    return { statement, inputs: ledgerProofPublicInputs(descriptor, statement), fuelUsed: step.fuelUsed }
  }

  return {
    get descriptor() { return copyDescriptor(descriptor) },
    prove(witness) {
      const { statement, inputs } = run(witness, U64_MAX)
      const publicJournalDigest = sha256(inputs)
      const receiptCbor = encode([publicJournalDigest, encodeTransitionWitness(witness)])
      return { statement, receipt: { backendId: descriptor.backendId, relationId: descriptor.relationId.slice(),
        publicJournalDigest, receiptCbor, receiptDigest: sha256(receiptCbor) } }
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

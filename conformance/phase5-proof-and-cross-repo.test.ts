import { execFileSync } from 'node:child_process'
import { existsSync, readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { tsImport } from 'tsx/esm/api'
import { describe, expect, it } from 'vitest'
import {
  committeeConfigHash, compareBytes, computationBinding, domainStateRoot, encodeClaimBundle, encodeDomainHeader,
  encodeLedgerCbor, equalBytes, evaluateClosedAdmissionPolicy, executionAttestationPreimage, POLICY_BFT_PREFIX,
  principalId, settlementCommitPreimage, settlementReadinessPreimage, sha256, toCbor, toHex,
  verifyCertifiedExport, verifySettlementQC, type CertifiedExport, type ClaimBundle, type ClosedPolicyContext,
  type CommitteeConfig, type DomainHeader, type ExportEnvironment, type ProofReceipt, type ProofSoundnessModel,
  type SettlementQC, type SettlementSignable,
} from '@chronolog-ledger/core'
import {
  assertFloatFreeWasm, createReferenceStepProofBackend, CrlWasmInterpreter, decodeSettlementCborFrame,
  encodeSettlementCborFrame, encodeTransitionWitness, generateTransitionWitness, LedgerProofBackendRegistry, ledgerProofPublicInputs,
  ledgerProgramSeal, verifyCarolOffline, type LedgerProofBackend,
} from '@chronolog-ledger/runtime'
import {
  carolEnvironment, committee, escrowIntent, funded, ledgerOptions, quorum, registry as authorityUpdate,
  release, signedFact, workspaceWithAuthority,
} from '../examples/escrow-demo/escrow-demo.js'
import { ALICE_PK, fixed, fixtureVerify } from './ledger-fixtures.js'

const wasmBytes = new Uint8Array(readFileSync(new URL(
  '../crates/crl-interpreter/target/wasm32-unknown-unknown/release/crl_interpreter.wasm', import.meta.url)))
const bindingMismatch = { ok: false, code: 'CORROBORATION_BINDING_MISMATCH' }

function releaseFixture() {
  const wasmInterpreter = new CrlWasmInterpreter(wasmBytes)
  const ledger = { ...ledgerOptions(), wasmInterpreter }
  const { workspace, agreement, escrow, cut } = funded(ledger)
  const before = workspace.readView()
  const state = before.ledgerState('escrow')
  const fact = signedFact(escrowIntent(agreement, escrow, release), agreement)
  const batch = workspace.prepareBatch('escrow', [fact], 300n, cut)
  const registryCert = before.certifiedFrontier('authority')!.inputCert
  if (registryCert.kind !== 'committee-quorum') throw new Error('missing registry QC')
  const registryQC = registryCert.quorumCertCbor
  const authority = workspaceWithAuthority(registryQC, true, () => 0n).workspace.authorityAt(cut.authorityHeight)!
  const witness = generateTransitionWitness(state, fact.intent!, {
    authority, authorityCut: cut, wasmInterpreter, verifySignature: fixtureVerify, height: batch.height,
    batchIndex: 0, effectiveTimeMs: batch.effectiveTimeMs, orderingMode: 'settled-sequence',
    factId: fact.factId, principalId: fact.principalId, agreements: fact.agreements,
    remainingStatementFuel: ledger.perStatementMaxFuel - 1n,
  })
  const result = workspace.foldBatch(batch, quorum)
  const effect = result.outcomes[0]?.effects?.[0]
  if (effect?.effectKind !== 'escrow.released') throw new Error('Release failed')
  const exported = workspace.readView().exportCertifiedOutbox('escrow', effect.effectId)
  const options = { wasmBytes, batch, priorFactCount: before.inputFrontier('escrow')!.factCount,
    authority, perStatementMaxFuel: ledger.perStatementMaxFuel, verifySignature: fixtureVerify }
  return { exported, options, witness, registryQC, preDomainStateRoot: state.domainStateRoot }
}

function attachProof(obj: CertifiedExport, backend: LedgerProofBackend, receipt: ProofReceipt): CertifiedExport {
  const bundle = obj.claimBundle, cf = bundle.artifacts.certifiedFrontier
  const { backendId, relationId, imageDigest, verifierDigest } = backend.descriptor
  return { ...obj, claimBundle: { ...bundle, artifacts: {
    ...bundle.artifacts, proofReceipts: [receipt], certifiedFrontier: { ...cf, execution: { ...cf.execution!,
      executionCert: { kind: 'validity-proof', backendId, relationId, verifierDigest, imageDigest, receiptCbor: receipt.receiptCbor },
    } },
  } } }
}

function proofFixture(simulatedSoundness: ProofSoundnessModel = 'transparent-pq-128') {
  const { exported, options, witness, registryQC, preDomainStateRoot } = releaseFixture()
  const prover = createReferenceStepProofBackend({ ...options, simulatedSoundness })
  const certifiedExport = attachProof(exported, prover, prover.prove(witness))
  // Pin a one-entry fixture publication before transporting the claim to the verifier.
  const publicationRoot = sha256(encodeLedgerCbor(encodeClaimBundle(certifiedExport.claimBundle)))
  const frame = decodeSettlementCborFrame(encodeSettlementCborFrame({ kind: 'certified-export', certifiedExport }))
  if (frame.kind !== 'certified-export') throw new Error('wrong frame')
  const obj = frame.certifiedExport
  const bundle = obj.claimBundle, receipt = bundle.artifacts.proofReceipts![0]!
  const backend = createReferenceStepProofBackend({ ...options, simulatedSoundness })
  const registry = new LedgerProofBackendRegistry()
  registry.register(backend)
  const pins = { expected: backend.descriptor, preDomainStateRoot, fuelBudget: 120000n }
  const offline = carolEnvironment(registryQC)
  if (!offline.closedEnvironment) throw new Error('expected closed verifier')
  const policyContext: ClosedPolicyContext = { ...offline.policyContext, trustAnchors: {
    ...offline.policyContext.trustAnchors, qualifiedProofBackends: registry.qualifiedDescriptors(),
  } }
  const env: ExportEnvironment = {
    ...offline, policyContext,
    verifyValidityProof: (b, r) => registry.verifyValidityProofExecution(b, r, pins),
    verifyRetention: b => equalBytes(sha256(encodeLedgerCbor(encodeClaimBundle(b))), publicationRoot)
      ? { kind: 'externally-retained', mechanism: { subtype: 'publicly-reconstructible',
          publicationLogId: fixed(65), publicationHeight: 8n, dataAvailabilityRoot: publicationRoot } }
      : null,
  }
  return { registry, backend, pins, witness, obj, bundle, receipt, env, policyContext }
}

describe('Phase 5 A — one-step validity evidence (test-only soundness profiles)', () => {
  it('accepts a WASM escrow_v1 Release and its exact export under POLICY_BFT_PREFIX without escrow history', () => {
    const { registry, backend, pins, witness, obj, bundle, receipt, env, policyContext } = proofFixture()
    expect(backend.prove(witness)).toEqual(receipt)
    const verified = registry.verifyValidityProofExecution(bundle, receipt, pins)
    if (!verified.ok) throw new Error(verified.code)
    expect(verified.fuelUsed).toBe(bundle.execution!.statementFuelUsed)
    expect(verified.fuelUsed).toBeGreaterThan(1n)
    expect(verified.fact).toEqual({ kind: 'validity-proven', ...pins.expected, binding: computationBinding(bundle),
      publicJournalDigest: receipt.publicJournalDigest, receiptDigest: receipt.receiptDigest })
    expect(env.replay).toBeUndefined()
    const result = verifyCertifiedExport(obj, POLICY_BFT_PREFIX, env)
    if (!result.ok || 'localObservations' in result.claim) throw new Error('closed proof verification failed')
    expect(result.computation).toBe('validity-proven')
    expect([...result.claim.computationFacts]).toEqual([verified.fact])
    expect(evaluateClosedAdmissionPolicy(POLICY_BFT_PREFIX, result.claim, policyContext).status).toBe('accepted')
    const ledger = ledgerOptions()
    const genesis = { ledger, authority: { committee, update: { ...authorityUpdate, sealPrograms: [ledgerProgramSeal(ledger)] } } }
    const offline = verifyCarolOffline(obj, POLICY_BFT_PREFIX, genesis, {
      verifySignature: fixtureVerify, validityProof: { ...pins, registry, verifyRetention: env.verifyRetention },
    })
    expect(offline.ok && offline.computation).toBe('validity-proven')
    expect(verifyCertifiedExport(obj, POLICY_BFT_PREFIX, { ...env, verifyRetention: undefined }).ok).toBe(false)
    expect(verifyCertifiedExport(obj, POLICY_BFT_PREFIX, { ...env, verifyValidityProof: undefined }).ok).toBe(false)
  })

  it('EV-13 rejects different executions, outputs, programs, parameters, dependencies and pre-states', () => {
    const { registry, bundle, receipt, pins, witness, backend, obj } = proofFixture()
    const { subject, artifacts, requiredDependencies } = bundle, cf = artifacts.certifiedFrontier
    const execution = { ...bundle.execution!, statementFuelUsed: bundle.execution!.statementFuelUsed + 1n }
    const changed: ClaimBundle[] = [
      { ...bundle, execution, artifacts: { ...artifacts, certifiedFrontier: { ...cf,
        execution: { ...cf.execution!, executionFrontier: execution } } } },
      { ...bundle, subject: { ...subject, stateOrValueRef: { ...subject.stateOrValueRef, claimedOutputDigest: fixed(99) } } },
      { ...bundle, subject: { ...subject, programHash: fixed(99) } },
      { ...bundle, subject: { ...subject, configHash: fixed(99) } },
      { ...bundle, requiredDependencies: [{ ...requiredDependencies[0]!, commitment: fixed(99) }],
        dependencyCommitments: [fixed(99)] },
    ]
    for (const other of changed) expect(registry.verifyValidityProofExecution(other, receipt, pins)).toEqual(bindingMismatch)
    expect(registry.verifyValidityProofExecution(bundle, receipt, { ...pins, preDomainStateRoot: fixed(99) })).toEqual(bindingMismatch)
    expect(registry.verifyValidityProofExecution(bundle, { ...receipt, publicJournalDigest: fixed(99) }, pins)).toEqual(bindingMismatch)

    // Rewrite both public digests and the certificate to match the false execution.
    // Only re-executing the witness now distinguishes this from the genuine payout.
    const other = changed[0]!
    const publicJournalDigest = sha256(ledgerProofPublicInputs(pins.expected, pins.preDomainStateRoot,
      computationBinding(other), other.subject.stateOrValueRef))
    const receiptCbor = encodeLedgerCbor(toCbor([publicJournalDigest, encodeTransitionWitness(witness)]))
    const forged = { ...receipt, publicJournalDigest, receiptCbor, receiptDigest: sha256(receiptCbor) }
    const altered = attachProof({ ...obj, claimBundle: other }, backend, forged)
    expect(registry.verifyValidityProofExecution(altered.claimBundle, forged, pins)).toEqual(bindingMismatch)
  })

  it('pins every descriptor field and isolates the registry from mutable bytes', () => {
    const { registry, backend, bundle, receipt, pins } = proofFixture()
    const { backendId } = pins.expected
    expect(new LedgerProofBackendRegistry().verifyValidityProofExecution(bundle, receipt, pins))
      .toEqual({ ok: false, code: 'PROOF_BACKEND_UNKNOWN' })
    expect(() => registry.register(backend)).toThrow('PROOF_BACKEND_ALREADY_REGISTERED')
    expect(registry.verifyValidityProofExecution(bundle, { ...receipt, relationId: fixed(42) }, pins))
      .toEqual({ ok: false, code: 'PROOF_RELATION_MISMATCH' })
    for (const changes of [{ backendId: 'other' }, { securityProfile: 'other' }, { soundnessModel: 'custom-qualified' as const },
      { relationId: fixed(42) }, { verifierDigest: fixed(42) }, { imageDigest: fixed(42) }]) {
      expect(registry.verifyValidityProofExecution(bundle, receipt, { ...pins, expected: { ...pins.expected, ...changes } }))
        .toEqual({ ok: false, code: 'PROOF_BACKEND_MISMATCH' })
    }
    registry.qualifiedDescriptors().get(backendId)!.relationId.fill(0)
    registry.get(backendId)!.descriptor.verifierDigest.fill(0)
    expect(registry.get(backendId)!.descriptor).toEqual(pins.expected)
    const mutable = { ...backend, descriptor: backend.descriptor }
    const pinned = new LedgerProofBackendRegistry()
    pinned.register(mutable)
    mutable.descriptor.verifierDigest.fill(0)
    expect(pinned.verifyValidityProofExecution(bundle, receipt, pins)).toEqual({ ok: false, code: 'PROOF_BACKEND_MISMATCH' })
    const cert = bundle.artifacts.certifiedFrontier.execution!.executionCert
    if (cert.kind !== 'validity-proof') throw new Error('missing proof')
    cert.imageDigest.fill(0)
    expect(registry.verifyValidityProofExecution(bundle, receipt, pins)).toEqual({ ok: false, code: 'PROOF_BACKEND_MISMATCH' })
  })

  it.each(['transparent-pq-conjectured', 'transparent-classical-96'] as const)(
    'EV-05 rejects a verified %s receipt at the policy boundary', simulated => {
      const { registry, pins, bundle, receipt, obj, env, policyContext } = proofFixture(simulated)
      const verified = registry.verifyValidityProofExecution(bundle, receipt, pins)
      expect(verified.ok && verified.fact.soundnessModel).toBe(simulated)
      const inspected = verifyCertifiedExport(obj, { kind: 'requireComputation', allowed: ['validity-proven'] }, env)
      if (!inspected.ok || 'localObservations' in inspected.claim) throw new Error('proof failed before policy gate')
      const verdict = evaluateClosedAdmissionPolicy(POLICY_BFT_PREFIX, inspected.claim, policyContext)
      expect(verdict.status).toBe('rejected')
      expect(verdict.unmetObligations.map(x => x.code)).toContain('PROOF_SOUNDNESS_INSUFFICIENT')
      expect(verifyCertifiedExport(obj, POLICY_BFT_PREFIX, env)).toEqual({ ok: false, code: 'export:policy_rejected' })
    })

  it('rejects tampering even if the sender recomputes the receipt hash and replaces the certificate bytes', () => {
    const { registry, backend, obj, witness, bundle, receipt, pins } = proofFixture()
    const damaged = receipt.receiptCbor.slice()
    damaged[0] = 0xff
    expect(registry.verifyValidityProofExecution(bundle, { ...receipt, receiptCbor: damaged }, pins))
      .toEqual({ ok: false, code: 'PROOF_RECEIPT_INVALID' })
    witness.consumedInputs[0]!.objectProof.valueBytes!.fill(0)
    const receiptCbor = encodeLedgerCbor(toCbor([receipt.publicJournalDigest, encodeTransitionWitness(witness)]))
    const forged = { ...receipt, receiptCbor, receiptDigest: sha256(receiptCbor) }
    const other = attachProof(obj, backend, forged)
    expect(registry.verifyValidityProofExecution(other.claimBundle, forged, pins)).toEqual({ ok: false, code: 'WITNESS_INCOMPLETE' })
  })

  it('checks both actual step fuel and the backend-reported budget and journal', () => {
    const { registry, backend, bundle, receipt, pins } = proofFixture()
    for (const fuelBudget of [-1n, bundle.execution!.statementFuelUsed - 1n]) {
      expect(registry.verifyValidityProofExecution(bundle, receipt, { ...pins, fuelBudget }))
        .toEqual({ ok: false, code: 'PROOF_FUEL_INVALID' })
    }
    const incorrect = (fuelUsed: bigint, publicJournalDigest: Uint8Array) => {
      const other = new LedgerProofBackendRegistry()
      other.register({ descriptor: backend.descriptor, verify: () => ({ ok: true, fuelUsed, publicJournalDigest }) })
      return other.verifyValidityProofExecution(bundle, receipt, pins)
    }
    expect(incorrect(pins.fuelBudget + 1n, receipt.publicJournalDigest)).toEqual({ ok: false, code: 'PROOF_FUEL_INVALID' })
    expect(incorrect(1n, fixed(42))).toEqual(bindingMismatch)
  })
})

const worktree = new URL('file:///home/werg/chronolog-worktrees/ledger-cr/')
// Load actual sibling TypeScript with its workspace dependencies. Only absence
// of the worktree skips these tests. Missing files and import errors must fail.
const upstream = (source: string) => tsImport(new URL('packages/' + source, worktree).href, import.meta.url)

describe.skipIf(!existsSync(worktree))('Phase 5 B — Chronolog ledger-cr parity', () => {
  it('CR-3 matches the Lean 4 GV-01 principal bit for bit', async () => {
    const { principalIdSync } = await upstream('canonical/src/hash.ts')
    const oracle = fileURLToPath(new URL('../formal/lean/.lake/build/bin/crl-oracle', import.meta.url))
    const lean = JSON.parse(execFileSync(oracle, ['principal'], { encoding: 'utf8' }))
    expect(toHex(principalId(ALICE_PK))).toBe(lean.principalId)
    expect(toHex(principalIdSync(ALICE_PK))).toBe(lean.principalId)
  })

  it('matches the nine-slot DomainHeader CBOR and domainStateRoot with populated and null roots', async () => {
    const kernel = await upstream('kernel/src/domain-fold.ts')
    const header: DomainHeader = { logId: fixed(1), domainId: 'escrow', paramsRoot: fixed(2), topicsRoot: fixed(3),
      prefixBindingsRoot: fixed(4), headsRoot: fixed(5), sealsRoot: fixed(6), requestRoot: fixed(7), receiptsRoot: fixed(8) }
    for (const h of [header, { ...header, paramsRoot: null, headsRoot: null, receiptsRoot: null }]) {
      expect(kernel.encodeDomainHeader(h)).toEqual(encodeLedgerCbor(encodeDomainHeader(h)))
      expect(kernel.computeDomainStateRoot(h)).toEqual(domainStateRoot(h))
    }
  })

  it('CR-7 agrees on all transcripts and real ML-DSA-65 QCs under [4,1,1,1]', async () => {
    const kernel = await upstream('kernel/src/settlement-qc.ts')
    const crypto = await upstream('protocol/src/primitives.ts')
    const keys = [11, 12, 13, 14].map(n => {
      const seed = fixed(n), pubKey: Uint8Array = crypto.mldsa65PublicKeyFromSeedSync(seed)
      return { seed, pubKey, principalId: principalId(pubKey) }
    }).sort((a, b) => compareBytes(a.principalId, b.principalId))
    const committee: CommitteeConfig = { members: keys.map(({ principalId, pubKey }, i) =>
      ({ principalId, pubKey, weight: i === 0 ? 4n : 1n })) }
    const hash = committeeConfigHash(committee)
    expect(kernel.committeeConfigHash(committee)).toEqual(hash)
    const ctx = { logId: fixed(1), domainId: 'escrow', contractHash: fixed(2), epoch: 3n, height: (1n << 54n) + 1n }
    const commit = { ...ctx, committeeConfigHash: hash, statementHash: fixed(3), inputFrontierHash: fixed(4),
      predecessorHash: fixed(5) }
    const readiness = { logId: ctx.logId, domainId: ctx.domainId, predecessorContractHash: fixed(6),
      successorContractHash: ctx.contractHash, successorCommitteeConfigHash: hash, successorEpoch: ctx.epoch,
      activationHeight: ctx.height, transitionStatementHash: fixed(7) }
    const execution = { logId: ctx.logId, domainId: ctx.domainId, contractHash: ctx.contractHash, epoch: ctx.epoch,
      committeeConfigHash: hash, atInputHeight: ctx.height, signedAtHeight: ctx.height + 2n,
      executedInputFrontierHash: fixed(4), executionFrontierHash: fixed(8), domainStateRoot: fixed(9) }
    const transcripts: [SettlementQC['qcKind'], SettlementSignable, Uint8Array, Uint8Array][] = [
      ['commit', commit, settlementCommitPreimage(commit), kernel.settlementCommitPreimage(commit)],
      ['readiness', readiness, settlementReadinessPreimage(readiness), kernel.settlementReadinessPreimage(readiness)],
      ['execution', execution, executionAttestationPreimage(execution), kernel.executionAttestationPreimage(execution)],
    ]
    for (const [qcKind, signable, preimage, upstreamPreimage] of transcripts) {
      expect(upstreamPreimage).toEqual(preimage)
      const signatures = keys.map(k => crypto.signMLDSA65Sync(k.seed, preimage) as Uint8Array)
      const check = (mask: number, expected: ReturnType<typeof verifySettlementQC>) => {
        const qc: SettlementQC = { format: 'chronolog-settlement-qc/v1', qcKind, committeeConfigHash: hash,
          signerBitmap: Uint8Array.of(mask), signatures: signatures.filter((_, i) => mask & (1 << i)) }
        expect(kernel.encodeSettlementQC(qc)).toEqual(encodeLedgerCbor(toCbor(qc)))
        expect(kernel.verifySettlementQC(signable, qc, committee, ctx)).toEqual(expected)
        expect(verifySettlementQC(signable, qc, committee, ctx)).toEqual(expected)
      }
      check(0x0e, { ok: false, code: 'qc:insufficient_weight' })
      check(0x01, { ok: false, code: 'qc:insufficient_weight' })
      check(0x03, { ok: true, signedWeight: 5n, totalWeight: 7n, indices: [0, 1] })
      check(0x13, { ok: false, code: 'qc:nonzero_bitmap_padding' })
      signatures[0]![0] = signatures[0]![0]! ^ 1
      check(0x03, { ok: false, code: 'qc:invalid_signature' })
    }
  })

  it('CR-6 strictly instruments the release crl_interpreter.wasm and leaves it float-free', async () => {
    const { instrumentWasmModule, WASM_FUEL_GLOBAL_EXPORT } = await upstream('materializer/src/wasm-instrumentation.ts')
    const options = { forbidFloats: true, memoryMaxBytes: 64 * 1024 * 1024 }
    const result = instrumentWasmModule(wasmBytes, options)
    expect(result.bytes.length).toBeGreaterThan(wasmBytes.length)
    expect(result.maxMemoryBytes).toBeGreaterThan(0)
    expect(result.maxMemoryBytes).toBeLessThanOrEqual(options.memoryMaxBytes)
    assertFloatFreeWasm(result.bytes)
    const exports = WebAssembly.Module.exports(new WebAssembly.Module(result.bytes))
    expect(exports).toContainEqual({ name: 'eval_crl', kind: 'function' })
    expect(exports).toContainEqual({ name: WASM_FUEL_GLOBAL_EXPORT, kind: 'global' })
    // Both an unused () -> f32 type and unreachable f64.const must be refused.
    const header = [0, 97, 115, 109, 1, 0, 0, 0]
    const floatType = Uint8Array.of(...header, 1, 5, 1, 96, 0, 1, 0x7d)
    const floatOp = Uint8Array.of(...header, 1, 4, 1, 96, 0, 0, 3, 2, 1, 0,
      10, 15, 1, 13, 0, 0, 0x44, 0, 0, 0, 0, 0, 0, 0, 0, 0x1a, 11)
    for (const invalid of [floatType, floatOp]) {
      expect(WebAssembly.validate(invalid)).toBe(true)
      expect(() => instrumentWasmModule(invalid, options)).toThrow(/float_forbidden/)
    }
  })
})

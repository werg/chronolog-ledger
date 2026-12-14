import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import {
  computationBinding, domainStateRoot, encodeClaimBundle, encodeLedgerCbor, equalBytes,
  evaluateClosedAdmissionPolicy, POLICY_FINAL_PREFIX, principalId, sha256, toCbor, verifyCertifiedExport, verifyMLDSA65Sync,
  type CertifiedExport, type ClaimBundle, type ClosedPolicyContext, type ExportEnvironment, type ProofReceipt,
  type ProofSoundnessModel,
} from '@chronolog-ledger/core'
import {
  createReferenceStepProofBackend, CrlWasmInterpreter, decodeSettlementCborFrame, encodeSettlementCborFrame,
  encodeTransitionWitness, generateTransitionWitness, LedgerProofBackendRegistry, ledgerProofPublicInputs,
  ledgerProgramSeal, verifyCarolOffline, type LedgerProofBackend,
} from '@chronolog-ledger/runtime'
import {
  carolEnvironment, committee, escrowIntent, funded, ledgerOptions, quorum, registry as authorityUpdate,
  release, signedFact, workspaceWithAuthority,
} from '../examples/escrow-demo/escrow-demo.js'
import { fixed } from './ledger-fixtures.js'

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
    authority, authorityCut: cut, wasmInterpreter, verifySignature: verifyMLDSA65Sync, height: batch.height,
    batchIndex: 0, effectiveTimeMs: batch.effectiveTimeMs, orderingMode: 'settled-sequence',
    factId: fact.factId, principalId: fact.principalId, agreements: fact.agreements,
    remainingStatementFuel: ledger.perStatementMaxFuel - 1n,
  })
  const result = workspace.foldBatch(batch, quorum)
  const effect = result.outcomes[0]?.effects?.[0]
  if (effect?.effectKind !== 'escrow.released') throw new Error('Release failed')
  const exported = workspace.readView().exportCertifiedOutbox('escrow', effect.effectId)
  const options = { wasmBytes, batch, priorFactCount: before.inputFrontier('escrow')!.factCount,
    authority, perStatementMaxFuel: ledger.perStatementMaxFuel, verifySignature: verifyMLDSA65Sync }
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
  it('accepts a WASM escrow_v1 Release and its exact export under POLICY_FINAL_PREFIX without escrow history', () => {
    const { registry, backend, pins, witness, obj, bundle, receipt, env, policyContext } = proofFixture()
    expect(backend.prove(witness)).toEqual(receipt)
    const verified = registry.verifyValidityProofExecution(bundle, receipt, pins)
    if (!verified.ok) throw new Error(verified.code)
    expect(verified.fuelUsed).toBe(bundle.execution!.statementFuelUsed)
    expect(verified.fuelUsed).toBeGreaterThan(1n)
    expect(verified.fact).toEqual({ kind: 'validity-proven', ...pins.expected, binding: computationBinding(bundle),
      publicJournalDigest: receipt.publicJournalDigest, receiptDigest: receipt.receiptDigest })
    expect(env.replay).toBeUndefined()
    const result = verifyCertifiedExport(obj, POLICY_FINAL_PREFIX, env)
    if (!result.ok || 'localObservations' in result.claim) throw new Error('closed proof verification failed')
    expect(result.computation).toBe('validity-proven')
    expect([...result.claim.computationFacts]).toEqual([verified.fact])
    expect(evaluateClosedAdmissionPolicy(POLICY_FINAL_PREFIX, result.claim, policyContext).status).toBe('accepted')
    const ledger = ledgerOptions()
    const genesis = { ledger, authority: { committee, update: { ...authorityUpdate, sealPrograms: [ledgerProgramSeal(ledger)] } } }
    const offline = verifyCarolOffline(obj, POLICY_FINAL_PREFIX, genesis, {
      verifySignature: verifyMLDSA65Sync, validityProof: { ...pins, registry, verifyRetention: env.verifyRetention },
    })
    expect(offline.ok && offline.computation).toBe('validity-proven')
    expect(verifyCertifiedExport(obj, POLICY_FINAL_PREFIX, { ...env, verifyRetention: undefined }).ok).toBe(false)
    expect(verifyCertifiedExport(obj, POLICY_FINAL_PREFIX, { ...env, verifyValidityProof: undefined }).ok).toBe(false)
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
      const verdict = evaluateClosedAdmissionPolicy(POLICY_FINAL_PREFIX, inspected.claim, policyContext)
      expect(verdict.status).toBe('rejected')
      expect(verdict.unmetObligations.map(x => x.code)).toContain('PROOF_SOUNDNESS_INSUFFICIENT')
      expect(verifyCertifiedExport(obj, POLICY_FINAL_PREFIX, env)).toEqual({ ok: false, code: 'export:policy_rejected' })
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

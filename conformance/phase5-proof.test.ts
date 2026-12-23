import { describe, expect, it } from 'vitest'
import { encodeLedgerCbor, executionFrontierHash, fromHex, sha256, toCbor, toHex, type ProofReceipt, type ProofSoundnessModel } from '@chronolog-ledger/core'
import type { IntentPlan } from '@chronolog-ledger/kit'
import { executeTransition, ledgerStateRoot, Rejection } from '@chronolog-ledger/ledger-program'
import {
  createReferenceStepProofBackend, CRL_INTERPRETER_SHA256, CrlWasmInterpreter, decodeLedgerWitness, effectRequestKey, effectsDigest,
  encodeLedgerWitness, generateTransitionWitness, LedgerProofBackendRegistry, ledgerProofPublicInputs, ledgerStepBinding,
  type EffectRequest, type LedgerProofBackend, type LedgerStepStatement, type ReferenceStepOptions,
} from '@chronolog-ledger/runtime'
import { applicationEffectId } from '@chronolog/peer-session/effects'
import { binary, escrowLedger } from './interpreter-fixture.js'

const bindingMismatch = { ok: false, code: 'CORROBORATION_BINDING_MISMATCH' }
const fixed = (b: number) => new Uint8Array(32).fill(b)
const wasm = new CrlWasmInterpreter(binary, CRL_INTERPRETER_SHA256)
type Options = Omit<ReferenceStepOptions, 'simulatedSoundness'>

/** One transition as the prover and the verifier of its proof have it: neither gets the ledger's history. */
function stepOf({ ledger }: ReturnType<typeof escrowLedger>, plan: IntentPlan, commandId: string) {
  const { logId, domainId } = ledger.ref, intent = ledger.sign(plan), { effectId: _, ...context } = ledger.context(intent, { statements: plan.statements ?? [] })
  // The fact's Chronolog request: its effects' ids derive from it
  const request: EffectRequest = { logId: toHex(logId), topic: 'application', partition: 'public', author: 'ab'.repeat(32), commandId }
  const ctx = { ...context, effectId: (slot: string) => applicationEffectId(request, slot), wasmInterpreter: wasm }
  const expected = executeTransition(ledger.state, intent, ctx)
  if (!expected.ok) throw new Error(expected.code)
  const options: Options = { wasmBytes: binary, logId, domainId, intent, context, request, cut: { logId, domain: domainId, throughMs: ledger.now } }
  return { ledger, logId, domainId, context, expected, options, request, witness: generateTransitionWitness(ledger.state, intent, ctx),
    preStateDigest: ledgerStateRoot(ledger.state) }
}
/** The release of an escrow at 300, on a ledger where `extra` more transfers happened before. */
function releaseFixture(extra = false) {
  const e = escrowLedger(), { ledger, p, deal, lock, buyer } = e, [box] = ledger.apply(lock)
  if (extra) ledger.apply({ signers: [buyer.principalId], inputs: [{ object: p.coins[1]! }], outputs: [{ ownership: p.coins[1]!.ownership, resources: p.coins[1]!.resources }] })
  ledger.now = 300n
  return stepOf(e, p.settle(box!, deal, 'Release'), 'release-1')
}
const lockFixture = () => { const e = escrowLedger(); return stepOf(e, e.lock, 'lock-1') }

function proofFixture(simulatedSoundness: ProofSoundnessModel = 'transparent-pq-128', f = releaseFixture()) {
  const prover = createReferenceStepProofBackend({ ...f.options, simulatedSoundness })
  const proven = prover.prove(f.witness)
  // Transport: the statement and receipt are all the verifier receives.
  const { statement, receipt } = structuredClone(proven)
  const backend = createReferenceStepProofBackend({ ...f.options, simulatedSoundness })
  const registry = new LedgerProofBackendRegistry()
  registry.register(backend)
  const pins = { expected: backend.descriptor, preStateDigest: f.preStateDigest, fuelBudget: 120000n }
  return { ...f, prover, registry, backend, pins, statement, receipt }
}

function forge(statement: LedgerStepStatement, receipt: ProofReceipt, witnessBytes: Uint8Array,
    descriptor: LedgerProofBackend['descriptor']): ProofReceipt {
  const publicJournalDigest = sha256(ledgerProofPublicInputs(descriptor, statement))
  const receiptCbor = encodeLedgerCbor(toCbor([publicJournalDigest, witnessBytes]))
  return { ...receipt, publicJournalDigest, receiptCbor, receiptDigest: sha256(receiptCbor) }
}

describe('Phase 5 A — one-step validity evidence (test-only soundness profiles)', () => {
  it('accepts an escrow release run in WASM and binds the page-log step without the escrow\'s history', () => {
    const { registry, backend, pins, witness, statement, receipt, expected, context, logId, domainId, request } = proofFixture()
    expect(backend.prove(witness)).toEqual({ statement, receipt })
    expect(decodeLedgerWitness(encodeLedgerWitness(witness))).toEqual(witness)
    expect(statement).toEqual({
      logId, domainId, factId: context.factId, txId: expected.txId,
      preStateDigest: pins.preStateDigest, postStateDigest: ledgerStateRoot(expected.state),
      statementFuelUsed: expected.fuelUsed, interpreterDigest: fromHex(CRL_INTERPRETER_SHA256),
      effectRequestKey: effectRequestKey(request), effectsDigest: effectsDigest(expected.effects),
      cut: { logId, domain: domainId, throughMs: 300n },
    })
    expect(expected.effects.map(e => e.topic)).toEqual(['ledger.consumed'])
    const verified = registry.verifyValidityProofExecution(statement, receipt, pins)
    if (!verified.ok) throw new Error(verified.code)
    expect(verified.fuelUsed).toBe(statement.statementFuelUsed)
    expect(verified.fuelUsed).toBeGreaterThan(0n)
    const binding = ledgerStepBinding(statement)
    expect(verified.fact).toEqual({ kind: 'validity-proven', ...pins.expected, binding,
      publicJournalDigest: receipt.publicJournalDigest, receiptDigest: receipt.receiptDigest })
    expect(binding).toMatchObject({ logId, domainId, contractHash: null,
      claimedOutputDigest: statement.effectsDigest, executionFrontierHash: executionFrontierHash({
        inputFrontierHash: binding.inputFrontierHash, domainStateRoot: statement.postStateDigest,
        statementFuelUsed: statement.statementFuelUsed }) })
  })

  it('EV-13 rejects different executions, outputs, interpreters, facts, cuts and pre-states', () => {
    const { registry, statement, receipt, pins, witness, backend } = proofFixture()
    const changed: LedgerStepStatement[] = [
      { ...statement, statementFuelUsed: statement.statementFuelUsed + 1n },
      { ...statement, postStateDigest: fixed(99) },
      { ...statement, effectsDigest: fixed(99) },
      { ...statement, effectRequestKey: fixed(99) },
      { ...statement, interpreterDigest: fixed(99) },
      { ...statement, factId: fixed(99) },
      { ...statement, txId: fixed(99) },
      { ...statement, logId: fixed(99) },
      { ...statement, domainId: 'other' },
      { ...statement, cut: { ...statement.cut!, throughMs: 301n } },
      { ...statement, cut: null },
    ]
    for (const other of changed) expect(registry.verifyValidityProofExecution(other, receipt, pins)).toEqual(bindingMismatch)
    expect(registry.verifyValidityProofExecution(statement, receipt, { ...pins, preStateDigest: fixed(99) })).toEqual(bindingMismatch)
    expect(registry.verifyValidityProofExecution(statement, { ...receipt, publicJournalDigest: fixed(99) }, pins)).toEqual(bindingMismatch)

    // Rewrite the public digest for each false statement. Only re-executing the witness now
    // distinguishes these from the genuine payout.
    const raw = encodeLedgerWitness(witness)
    for (const other of changed.slice(0, 3)) {
      const forged = forge(other, receipt, raw, pins.expected)
      expect(registry.verifyValidityProofExecution(other, forged, pins)).toEqual(bindingMismatch)
    }
    expect(backend.verify(forge(changed[0]!, receipt, raw, pins.expected), pins.expected.relationId,
      ledgerProofPublicInputs(pins.expected, changed[0]!), pins.fuelBudget)).toEqual(bindingMismatch)
  })

  it('O3: binds the payout to the Chronolog effect id of the fact\'s own request', () => {
    const { registry, statement, receipt, pins, options, request, expected } = proofFixture()
    // The digest commits to each effect's id: the same intentions under another request differ
    const retried = { ...request, commandId: 'release-2' }
    const slot = expected.effects[0]!.payload as { objectId: string; version: string }
    const under = (r: EffectRequest) => expected.effects.map(e => ({ ...e, id: applicationEffectId(r, slot.objectId + ':' + slot.version) }))
    expect(under(request)).toEqual(expected.effects)
    expect(toHex(effectsDigest(under(retried)))).not.toBe(toHex(effectsDigest(expected.effects)))
    // A verifier reading another request from the fact (author or commandId) refuses the proof
    for (const other of [retried, { ...request, author: 'cd'.repeat(32) }]) {
      const verifier = new LedgerProofBackendRegistry()
      verifier.register(createReferenceStepProofBackend({ ...options, request: other, simulatedSoundness: 'transparent-pq-128' }))
      expect(verifier.verifyValidityProofExecution(statement, receipt, pins)).toEqual(bindingMismatch)
    }
    // A statement naming the right effects under another request's ids does not verify either
    const renamed = { ...statement, effectRequestKey: effectRequestKey(retried), effectsDigest: effectsDigest(under(retried)) }
    expect(registry.verifyValidityProofExecution(renamed, receipt, pins)).toEqual(bindingMismatch)
    // A request of another log is no request of this step
    expect(() => createReferenceStepProofBackend({ ...options, request: { ...request, logId: '00'.repeat(32) },
      simulatedSoundness: 'transparent-pq-128' })).toThrow(new Rejection('PROOF_STEP_INVALID'))
  })

  it('binds the verifier\'s own fact, log and pre-state, not the prover\'s', () => {
    const { registry, statement, receipt, pins, options } = proofFixture()
    // A verifier configured for another fact re-executes it and refuses the proof.
    const otherFact = new LedgerProofBackendRegistry()
    otherFact.register(createReferenceStepProofBackend({ ...options, simulatedSoundness: 'transparent-pq-128',
      context: { ...options.context, factId: fixed(98) } }))
    expect(otherFact.verifyValidityProofExecution(statement, receipt, pins)).toEqual(bindingMismatch)
    expect(() => createReferenceStepProofBackend({ ...options, logId: fixed(9), simulatedSoundness: 'transparent-pq-128' }))
      .toThrow(new Rejection('PROOF_STEP_INVALID'))
    // A proof of the same release from a different pre-state is a different step.
    const later = releaseFixture(true)
    const elsewhere = createReferenceStepProofBackend({ ...later.options, simulatedSoundness: 'transparent-pq-128' }).prove(later.witness)
    expect(elsewhere.statement.preStateDigest).not.toEqual(pins.preStateDigest)
    expect(registry.verifyValidityProofExecution(elsewhere.statement, elsewhere.receipt, pins)).toEqual(bindingMismatch)
  })

  it('proves any transition the kernel accepts, and none it refuses', () => {
    const { registry, statement, receipt, pins, expected } = proofFixture('transparent-pq-128', lockFixture())
    expect(registry.verifyValidityProofExecution(statement, receipt, pins)).toMatchObject({ ok: true, fuelUsed: expected.fuelUsed })
    expect(statement.effectsDigest).toEqual(effectsDigest([]))
    // The release's proof is of another step: its witness does not hold what this one reads
    const release = proofFixture()
    expect(registry.verifyValidityProofExecution(release.statement, release.receipt, release.pins)).toEqual({ ok: false, code: 'WITNESS_INCOMPLETE' })
    // Released at the deadline: the witness is whole, the transition is refused
    const f = releaseFixture(), expired = { ...f.options, context: { ...f.context, effectiveTimeMs: 500n } }
    expect(() => createReferenceStepProofBackend({ ...expired, simulatedSoundness: 'transparent-pq-128' }).prove(f.witness))
      .toThrow(new Rejection('predicate:rejected(1005)'))
  })

  it('pins every descriptor field and isolates the registry from mutable bytes', () => {
    const { registry, backend, statement, receipt, pins } = proofFixture()
    const { backendId } = pins.expected
    expect(new LedgerProofBackendRegistry().verifyValidityProofExecution(statement, receipt, pins))
      .toEqual({ ok: false, code: 'PROOF_BACKEND_UNKNOWN' })
    expect(() => registry.register(backend)).toThrow('PROOF_BACKEND_ALREADY_REGISTERED')
    expect(registry.verifyValidityProofExecution(statement, { ...receipt, relationId: fixed(42) }, pins))
      .toEqual({ ok: false, code: 'PROOF_RELATION_MISMATCH' })
    for (const changes of [{ backendId: 'other' }, { securityProfile: 'other' }, { soundnessModel: 'custom-qualified' as const },
      { relationId: fixed(42) }, { verifierDigest: fixed(42) }, { imageDigest: fixed(42) }]) {
      expect(registry.verifyValidityProofExecution(statement, receipt, { ...pins, expected: { ...pins.expected, ...changes } }))
        .toEqual({ ok: false, code: 'PROOF_BACKEND_MISMATCH' })
    }
    expect(backend.descriptor.verifierDigest).toEqual(fromHex(CRL_INTERPRETER_SHA256))
    expect(backend.descriptor.imageDigest).toEqual(fromHex(CRL_INTERPRETER_SHA256))
    registry.qualifiedDescriptors().get(backendId)!.relationId.fill(0)
    registry.get(backendId)!.descriptor.verifierDigest.fill(0)
    expect(registry.get(backendId)!.descriptor).toEqual(pins.expected)
    const mutable = { ...backend, descriptor: backend.descriptor }
    const pinned = new LedgerProofBackendRegistry()
    pinned.register(mutable)
    mutable.descriptor.verifierDigest.fill(0)
    expect(pinned.verifyValidityProofExecution(statement, receipt, pins)).toEqual({ ok: false, code: 'PROOF_BACKEND_MISMATCH' })
    // The interpreter is pinned: another build is refused before any verification.
    const other = binary.slice()
    other[other.length - 1]! ^= 1
    expect(() => createReferenceStepProofBackend({ ...releaseFixture().options, wasmBytes: other,
      simulatedSoundness: 'transparent-pq-128' })).toThrow('WASM SHA-256 mismatch')
  })

  it.each(['transparent-pq-conjectured', 'transparent-classical-96'] as const)(
    'EV-05 reports a verified %s receipt with its simulated soundness model', simulated => {
      const { registry, pins, statement, receipt } = proofFixture(simulated)
      const verified = registry.verifyValidityProofExecution(statement, receipt, pins)
      expect(verified.ok && verified.fact.soundnessModel).toBe(simulated)
      expect(registry.verifyValidityProofExecution(statement, receipt,
        { ...pins, expected: { ...pins.expected, soundnessModel: 'transparent-pq-128' } }))
        .toEqual({ ok: false, code: 'PROOF_BACKEND_MISMATCH' })
    })

  it('rejects tampering even if the sender recomputes the receipt hash', () => {
    const { registry, statement, witness, receipt, pins } = proofFixture()
    const damaged = receipt.receiptCbor.slice()
    damaged[0] = 0xff
    expect(registry.verifyValidityProofExecution(statement, { ...receipt, receiptCbor: damaged }, pins))
      .toEqual({ ok: false, code: 'PROOF_RECEIPT_INVALID' })
    const rehashed = { ...receipt, receiptCbor: damaged, receiptDigest: sha256(damaged) }
    expect(registry.verifyValidityProofExecution(statement, rehashed, pins)).toEqual({ ok: false, code: 'PROOF_RECEIPT_INVALID' })
    witness.nodes[0]!.bytes.fill(0)
    const forged = forge(statement, receipt, encodeLedgerWitness(witness), pins.expected)
    expect(forged.publicJournalDigest).toEqual(receipt.publicJournalDigest)
    expect(registry.verifyValidityProofExecution(statement, forged, pins)).toEqual({ ok: false, code: 'WITNESS_INCOMPLETE' })
  })

  it('checks both actual step fuel and the backend-reported budget and journal', () => {
    const { registry, backend, statement, receipt, pins } = proofFixture()
    for (const fuelBudget of [-1n, statement.statementFuelUsed - 1n]) {
      expect(registry.verifyValidityProofExecution(statement, receipt, { ...pins, fuelBudget }))
        .toEqual({ ok: false, code: 'PROOF_FUEL_INVALID' })
    }
    expect(registry.verifyValidityProofExecution(statement, receipt, { ...pins, fuelBudget: statement.statementFuelUsed }))
      .toMatchObject({ ok: true })
    const incorrect = (fuelUsed: bigint, publicJournalDigest: Uint8Array) => {
      const other = new LedgerProofBackendRegistry()
      other.register({ descriptor: backend.descriptor, verify: () => ({ ok: true, fuelUsed, publicJournalDigest }) })
      return other.verifyValidityProofExecution(statement, receipt, pins)
    }
    expect(incorrect(pins.fuelBudget + 1n, receipt.publicJournalDigest)).toEqual({ ok: false, code: 'PROOF_FUEL_INVALID' })
    expect(incorrect(1n, fixed(42))).toEqual(bindingMismatch)
  })
})

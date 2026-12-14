import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import {
  executionFrontierHash, fromHex, principalId, sha256, toCbor, encodeLedgerCbor, toHex, utf8, verifyMLDSA65Sync,
  type ProofReceipt, type ProofSoundnessModel,
} from '@chronolog-ledger/core'
import { ESCROW_V1_REF } from '@chronolog-ledger/ledger-program'
import {
  executeTransition, genesisState, LedgerState, ledgerStateRoot, Rejection,
  type BatchContext, type LedgerSignatureVerifier,
} from '@chronolog-ledger/ledger-program'
import {
  cash, createReferenceStepProofBackend, CRL_INTERPRETER_SHA256, CrlWasmInterpreter, decodeTransitionWitness, effectsDigest,
  encodeTransitionWitness, escrowGenesis, escrowIntent, escrowParties, escrowTransition, generateTransitionWitness, hash,
  LedgerProofBackendRegistry, ledgerProofPublicInputs, ledgerStepBinding, outputRef, signedAgreement,
  effectIds, effectRequestKey,
  type EffectRequest, type LedgerProofBackend, type LedgerStepStatement, type ReferenceStepOptions,
} from '@chronolog-ledger/runtime'

const wasmBytes = new Uint8Array(readFileSync(new URL(
  '../crates/crl-interpreter/target/wasm32-unknown-unknown/release/crl_interpreter.wasm', import.meta.url)))
const bindingMismatch = { ok: false, code: 'CORROBORATION_BINDING_MISMATCH' }
const fixed = (b: number) => new Uint8Array(32).fill(b)
// Real ML-DSA-65 signatures over the kernel's text message (lowercase hex of the signed digest).
const verifySignature: LedgerSignatureVerifier = (pk, text, sig) => verifyMLDSA65Sync(pk, utf8(text), sig)

/**
 * A funded escrow on a ledger topic and the Chronolog fact releasing it. The verifier of the proof
 * holds only the pre-state digest and the fact (intent and context): no escrow history.
 */
function releaseFixture(coins = 1) {
  const p = escrowParties(fixed(1))
  const agreement = signedAgreement(p, hash('Purchase one desk for 100 TEST_USD.'))
  const genesis = new LedgerState(p.logId, p.domainId, genesisState(escrowGenesis(p, coins)))
  const fundBody = escrowIntent(p, agreement, cash(0), { kind: 'Init' })
  const fund = escrowTransition(p, fundBody, agreement)
  const authority = { authorityCutMs: 1n, keys: new Map(fund.keys.map(k => [toHex(principalId(k)), k] as const)) }
  const fundContext: BatchContext = { factId: hash('fund fact'), effectiveTimeMs: 200n, authority,
    remainingStatementFuel: 120000n, agreements: [agreement], verifySignature }
  const funded = executeTransition(genesis, fund.intent, fundContext)
  if (!funded.ok) throw new Error(funded.code)
  const release = escrowTransition(p, escrowIntent(p, agreement, outputRef(fundBody),
    { kind: 'Release', agreementSignedByBoth: true }), agreement)
  const context = { ...fundContext, factId: hash('release fact'), effectiveTimeMs: 300n }
  const expected = executeTransition(funded.state, release.intent, { ...context, wasmInterpreter: new CrlWasmInterpreter(wasmBytes) })
  if (!expected.ok) throw new Error(expected.code)
  const witness = generateTransitionWitness(funded.state, release.intent, context)
  // The release fact's Chronolog request: its payout's effect id derives from it
  const request: EffectRequest = { logId: toHex(p.logId), topic: 'application', partition: 'public',
    author: 'ab'.repeat(32), commandId: 'release-1' }
  const options: Omit<ReferenceStepOptions, 'simulatedSoundness'> = { wasmBytes, logId: p.logId, domainId: p.domainId,
    intent: release.intent, context, request, cut: { logId: p.logId, domain: p.domainId, throughMs: 300n } }
  return { p, agreement, funded, fund, fundContext, release, context, expected, witness, options, request,
    preStateDigest: ledgerStateRoot(funded.state) }
}

function proofFixture(simulatedSoundness: ProofSoundnessModel = 'transparent-pq-128') {
  const f = releaseFixture()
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
  it('accepts a WASM escrow_v1 Release and binds the page-log step without escrow history', () => {
    const { registry, backend, pins, witness, statement, receipt, expected, context, p, request } = proofFixture()
    expect(backend.prove(witness)).toEqual({ statement, receipt })
    expect(decodeTransitionWitness(encodeTransitionWitness(witness))).toEqual(witness)
    expect(statement).toEqual({
      logId: p.logId, domainId: p.domainId, factId: context.factId, txId: expected.txId,
      preStateDigest: pins.preStateDigest, postStateDigest: ledgerStateRoot(expected.state),
      statementFuelUsed: expected.fuelUsed, interpreterDigest: fromHex(CRL_INTERPRETER_SHA256),
      programRefs: [ESCROW_V1_REF[1]], effectRequestKey: effectRequestKey(request), effectsDigest: effectsDigest(expected.effects, request),
      cut: { logId: p.logId, domain: p.domainId, throughMs: 300n },
    })
    expect(expected.effects.map(e => e.topic)).toEqual(['escrow.released'])
    const verified = registry.verifyValidityProofExecution(statement, receipt, pins)
    if (!verified.ok) throw new Error(verified.code)
    expect(verified.fuelUsed).toBe(statement.statementFuelUsed)
    expect(verified.fuelUsed).toBeGreaterThan(0n)
    const binding = ledgerStepBinding(statement)
    expect(verified.fact).toEqual({ kind: 'validity-proven', ...pins.expected, binding,
      publicJournalDigest: receipt.publicJournalDigest, receiptDigest: receipt.receiptDigest })
    expect(binding).toMatchObject({ logId: p.logId, domainId: p.domainId, contractHash: null,
      claimedOutputDigest: statement.effectsDigest, executionFrontierHash: executionFrontierHash({
        inputFrontierHash: binding.inputFrontierHash, domainStateRoot: statement.postStateDigest,
        statementFuelUsed: statement.statementFuelUsed }) })
  })

  it('EV-13 rejects different executions, outputs, programs, facts, cuts and pre-states', () => {
    const { registry, statement, receipt, pins, witness, backend } = proofFixture()
    const changed: LedgerStepStatement[] = [
      { ...statement, statementFuelUsed: statement.statementFuelUsed + 1n },
      { ...statement, postStateDigest: fixed(99) },
      { ...statement, effectsDigest: fixed(99) },
      { ...statement, effectRequestKey: fixed(99) },
      { ...statement, programRefs: [fixed(99)] },
      { ...statement, programRefs: [] },
      { ...statement, interpreterDigest: fixed(99) },
      { ...statement, factId: fixed(99) },
      { ...statement, txId: fixed(99) },
      { ...statement, logId: fixed(99) },
      { ...statement, domainId: 'other' },
      { ...statement, cut: { ...statement.cut!, throughMs: 301n } },
      { ...statement, cut: null },
    ]
    for (const other of changed) expect(registry.verifyValidityProofExecution(other, receipt, pins)).toEqual(bindingMismatch)
    expect(registry.verifyValidityProofExecution({ ...statement, programRefs: [fixed(2), fixed(1)] }, receipt, pins))
      .toEqual(bindingMismatch)
    expect(registry.verifyValidityProofExecution(statement, receipt, { ...pins, preStateDigest: fixed(99) })).toEqual(bindingMismatch)
    expect(registry.verifyValidityProofExecution(statement, { ...receipt, publicJournalDigest: fixed(99) }, pins)).toEqual(bindingMismatch)

    // Rewrite the public digest for each false statement. Only re-executing the witness now
    // distinguishes these from the genuine payout.
    const raw = encodeTransitionWitness(witness)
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
    expect(effectIds(expected.effects, retried)).not.toEqual(effectIds(expected.effects, request))
    expect(toHex(effectsDigest(expected.effects, retried))).not.toBe(toHex(effectsDigest(expected.effects, request)))
    // A verifier reading another request from the fact (author or commandId) refuses the proof
    for (const other of [retried, { ...request, author: 'cd'.repeat(32) }]) {
      const verifier = new LedgerProofBackendRegistry()
      verifier.register(createReferenceStepProofBackend({ ...options, request: other, simulatedSoundness: 'transparent-pq-128' }))
      expect(verifier.verifyValidityProofExecution(statement, receipt, pins)).toEqual(bindingMismatch)
    }
    // A statement naming the right effects under another request's ids does not verify either
    const renamed = { ...statement, effectRequestKey: effectRequestKey(retried), effectsDigest: effectsDigest(expected.effects, retried) }
    expect(registry.verifyValidityProofExecution(renamed, receipt, pins)).toEqual(bindingMismatch)
    // A request of another log is no request of this step
    expect(() => createReferenceStepProofBackend({ ...options, request: { ...request, logId: '00'.repeat(32) },
      simulatedSoundness: 'transparent-pq-128' })).toThrow(new Rejection('PROOF_STEP_INVALID'))
  })

  it('binds the verifier\'s own fact, log and pre-state, not the prover\'s', () => {
    const { registry, statement, receipt, pins, options, witness } = proofFixture()
    // A verifier configured for another fact re-executes it and refuses the proof.
    const otherFact = new LedgerProofBackendRegistry()
    otherFact.register(createReferenceStepProofBackend({ ...options, simulatedSoundness: 'transparent-pq-128',
      context: { ...options.context, factId: fixed(98) } }))
    expect(otherFact.verifyValidityProofExecution(statement, receipt, pins)).toEqual(bindingMismatch)
    expect(() => createReferenceStepProofBackend({ ...options, logId: fixed(9), simulatedSoundness: 'transparent-pq-128' }))
      .toThrow(new Rejection('PROOF_STEP_INVALID'))
    // A proof of the same release from a different pre-state (two coins at genesis) is a different step.
    const twoCoins = releaseFixture(2)
    const elsewhere = createReferenceStepProofBackend({ ...twoCoins.options, simulatedSoundness: 'transparent-pq-128' })
      .prove(twoCoins.witness)
    expect(elsewhere.statement.preStateDigest).not.toEqual(pins.preStateDigest)
    expect(registry.verifyValidityProofExecution(elsewhere.statement, elsewhere.receipt, pins)).toEqual(bindingMismatch)
    expect(registry.verifyValidityProofExecution(elsewhere.statement, elsewhere.receipt,
      { ...pins, preStateDigest: twoCoins.preStateDigest })).toMatchObject({ ok: true })
    // The relation is escrow_v1 Release: the fund step is not in it.
    const f = releaseFixture()
    const fundProver = createReferenceStepProofBackend({ ...f.options, intent: f.fund.intent, context: f.fundContext,
      simulatedSoundness: 'transparent-pq-128' })
    const fundWitness = generateTransitionWitness(new LedgerState(f.p.logId, f.p.domainId, genesisState(escrowGenesis(f.p))),
      f.fund.intent, f.fundContext)
    expect(() => fundProver.prove(fundWitness)).toThrow(new Rejection('PROOF_STEP_INVALID'))
    expect(witness.programs).toHaveLength(1)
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
    expect(backend.descriptor.imageDigest).toEqual(ESCROW_V1_REF[1])
    registry.qualifiedDescriptors().get(backendId)!.relationId.fill(0)
    registry.get(backendId)!.descriptor.verifierDigest.fill(0)
    expect(registry.get(backendId)!.descriptor).toEqual(pins.expected)
    const mutable = { ...backend, descriptor: backend.descriptor }
    const pinned = new LedgerProofBackendRegistry()
    pinned.register(mutable)
    mutable.descriptor.verifierDigest.fill(0)
    expect(pinned.verifyValidityProofExecution(statement, receipt, pins)).toEqual({ ok: false, code: 'PROOF_BACKEND_MISMATCH' })
    // The interpreter is pinned: another build is refused before any verification.
    const other = wasmBytes.slice()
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
    const forged = forge(statement, receipt, encodeTransitionWitness(witness), pins.expected)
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

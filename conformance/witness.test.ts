import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import {
  encodeLedgerCbor, fromHex, nil, record, toCbor, toHex, bytes, bool, array, uint, sha256, u256ToBytes,
  type ObjectRef, type ResourceDescriptor, type SignedBilateralAgreement, type TransitionIntent, type VersionedObject,
} from '@chronolog-ledger/core'
import { encodeProgram, programRef, UnitTy, type Program } from '@chronolog-ledger/crl-ref'
import { ESCROW_V1_REF } from '@chronolog-ledger/ledger-program'
import {
  executeTransition, genesisState, LedgerState, ledgerStateDigest, materializeOutputs, readObject,
  type BatchContext, type LedgerAuthority, type LedgerSignatureVerifier,
} from '@chronolog-ledger/ledger-program'
import {
  CRL_INTERPRETER_SHA256, CrlWasmInterpreter, decodeTransitionWitness, encodeTransitionWitness, generateTransitionWitness,
  ledgerStateRoots, stateDigestOfRoots, verifyStep, type LedgerPreState,
} from '@chronolog-ledger/runtime'
import {
  AGREEMENT_REF, ALICE, ALICE_PK, ALICE_REF, BOB, BOB_PK, LOG_ID, USD, fixed, fixtureVerify, makeAgreement, makeFund,
  makeSpend, makeTransfer, signIntent,
} from './ledger-fixtures.js'

const artifact = new URL('../crates/crl-interpreter/target/wasm32-unknown-unknown/release/crl_interpreter.wasm', import.meta.url)
// The build must reproduce the committed digest; a self-computed pin would accept any binary.
const wasm = new CrlWasmInterpreter(new Uint8Array(readFileSync(artifact)), CRL_INTERPRETER_SHA256)
const DOMAIN = 'escrow'
// Fixture signatures sign the digest bytes; the kernel hands the verifier their lowercase hex.
const verifySignature: LedgerSignatureVerifier = (pk, text, sig) => fixtureVerify(pk, fromHex(text), sig)
const authority: LedgerAuthority = { authorityHeight: 1n, keys: new Map([[toHex(ALICE), ALICE_PK], [toHex(BOB), BOB_PK]]) }
const agreement = makeAgreement()
const ctx: BatchContext = {
  height: 1n, batchIndex: 0, factId: fixed(16), effectiveTimeMs: 200n, authority, remainingStatementFuel: 120000n,
  agreements: [agreement], verifySignature,
}
const next: BatchContext = { ...ctx, height: 2n, effectiveTimeMs: 300n, factId: fixed(17) }
const init = makeFund(agreement)
const fundedOutput = materializeOutputs(init.body)[0]!
const escrowRef: ObjectRef = { objectId: fundedOutput.objectId, version: fundedOutput.version }
const payout = makeSpend(escrowRef, { kind: 'Release', agreementSignedByBoth: false }, { kind: 'ownedByPrincipal', principalId: BOB })
const refund = makeSpend(escrowRef, { kind: 'Refund' }, { kind: 'ownedByPrincipal', principalId: ALICE })
const ESCROW = [ESCROW_V1_REF[1]]

/** Alice's cash, the signed agreement as an immutable object, and capped USD. */
function genesis(a: SignedBilateralAgreement): LedgerState {
  const provenance = { originLogId: LOG_ID, originDomainId: DOMAIN, createdTxId: fixed(0) }
  const cash: VersionedObject = { ...ALICE_REF, domainId: DOMAIN, ownership: { kind: 'ownedByPrincipal', principalId: ALICE },
    resources: [{ resourceId: USD, fungibleAmount: 100n }], datum: encodeLedgerCbor(nil), capability: null, provenance }
  const view = record({
    agreementDigest: bytes(a.agreementDigest), amount: bytes(u256ToBytes(a.core.amount)),
    arbiter: a.core.arbiter ? array([uint(1n), bytes(a.core.arbiter)]) : nil, buyer: bytes(a.core.buyer),
    deadlineMs: uint(a.core.deadlineMs), domainIdHash: bytes(sha256(new TextEncoder().encode(a.core.targetDomainId))),
    logId: bytes(a.core.targetLogId), resourceId: bytes(a.core.resourceId), seller: bytes(a.core.seller),
    signedByBuyer: bool(true), signedBySeller: bool(true),
  })
  const ag: VersionedObject = { ...AGREEMENT_REF, domainId: DOMAIN, ownership: { kind: 'immutable' }, resources: [],
    datum: encodeLedgerCbor(view), capability: null, provenance }
  const usd: ResourceDescriptor = { resourceId: USD, kind: 'fungible', displayDecimals: 2, supplyPolicy: 'capped',
    maxSupply: 1000000n, policyPredicateRef: null, originLogId: LOG_ID, originDomainId: DOMAIN, issuerPrincipalId: ALICE,
    salt: fixed(9), metadataDigest: fixed(8) }
  return new LedgerState(LOG_ID, DOMAIN, genesisState({ logId: LOG_ID, domainId: DOMAIN, objects: [cash, ag], resources: [usd] }))
}

const preOf = (state: LedgerState): LedgerPreState => ({ logId: LOG_ID, domainId: DOMAIN, stateDigest: ledgerStateDigest(state) })

/** The kernel on the full state and `verifyStep` on the witness alone, by both evaluators, agree exactly. */
function compareStep(state: LedgerState, intent: TransitionIntent, batch: BatchContext, programRefs: Uint8Array[] = []) {
  const before = JSON.stringify(state.toJson())
  const expected = executeTransition(state, intent, batch)
  const w = generateTransitionWitness(state, intent, batch)
  const raw = encodeTransitionWitness(w)
  expect(JSON.stringify(state.toJson())).toBe(before)
  expect(decodeTransitionWitness(raw)).toEqual(w)
  expect(stateDigestOfRoots(ledgerStateRoots(state))).toEqual(ledgerStateDigest(state))
  for (const wasmInterpreter of [undefined, wasm]) {
    const result = verifyStep(preOf(state), structuredClone(w), intent, { ...batch, wasmInterpreter })
    if (!expected.ok) expect(result).toEqual({ ok: false, code: expected.code, stage: expected.stage })
    else expect(result).toEqual({ ok: true, postStateDigest: ledgerStateDigest(expected.state), txId: expected.txId,
      effects: expected.effects, programRefs, fuelUsed: expected.fuelUsed, witnessBytes: raw.length })
  }
  return expected
}

describe('stateless ledger verification', () => {
  it('preserves untouched leaves and coalesces successors across GV-07 and GV-08', () => {
    const state = genesis(agreement), transfer = makeTransfer()
    const first = compareStep(state, transfer, ctx)
    if (!first.ok) throw new Error(first.code)
    // The agreement object is untouched by the transfer and keeps its leaf.
    expect(first.state.objects.bytes(toHex(AGREEMENT_REF.objectId))).toEqual(state.objects.bytes(toHex(AGREEMENT_REF.objectId)))
    expect(compareStep(first.state, transfer, next)).toMatchObject({ ok: false, code: 'object:already_consumed' })
    const command = makeTransfer(true, 1n, fixed(42))
    const accepted = compareStep(state, command, ctx)
    if (!accepted.ok) throw new Error(accepted.code)
    expect(Object.keys(accepted.state.requests)).toHaveLength(1)
    expect(compareStep(accepted.state, command, next)).toMatchObject({
      ok: false, code: 'intent:duplicate_already_committed',
    })
  })

  it('preserves syntax and conservation rejection stages from proven state', () => {
    const state = genesis(agreement)
    const malformed = makeTransfer().body
    malformed.proposedOutputs[1]!.identity = { kind: 'successor', inputIndex: 9 }
    expect(compareStep(state, signIntent(malformed), ctx)).toMatchObject({
      ok: false, code: 'intent:malformed_inputs', stage: 1,
    })
    const unknown = makeTransfer().body
    unknown.proposedOutputs[0]!.resources[0]!.resourceId = fixed(77)
    expect(compareStep(state, signIntent(unknown), ctx)).toMatchObject({
      ok: false, code: 'conservation:unknown_resource', stage: 4,
    })
    const unbalanced = makeTransfer().body
    unbalanced.proposedOutputs[0]!.resources[0]!.fungibleAmount = 71n
    expect(compareStep(state, signIntent(unbalanced), ctx)).toMatchObject({
      ok: false, code: 'conservation:fungible_mismatch', stage: 4,
    })
  })

  it('recomputes escrow state and payout intents for fund, release and refund', () => {
    const first = compareStep(genesis(agreement), init, ctx, ESCROW)
    if (!first.ok) throw new Error(first.code)
    expect(first.effects).toEqual([])
    expect(first.state.objects.has(toHex(escrowRef.objectId))).toBe(true)
    const released = compareStep(first.state, payout, next, ESCROW)
    if (!released.ok) throw new Error(released.code)
    expect(released.effects).toEqual([{ slot: 'escrow:' + toHex(escrowRef.objectId) + ':0', topic: 'escrow.released',
      payload: expect.objectContaining({ kind: 'escrow.released', beneficiary: toHex(BOB), amount: '100' }) }])
    expect(released.state.objects.has(toHex(escrowRef.objectId))).toBe(false)
    // A refund is the buyer's only after the deadline.
    expect(compareStep(first.state, refund, next, ESCROW)).toMatchObject({
      ok: false, stage: 5, code: 'escrow:refund_unauthorized_or_early',
    })
    const refunded = compareStep(first.state, refund, { ...next, effectiveTimeMs: 600n }, ESCROW)
    expect(refunded.ok && refunded.effects.map(e => [e.topic, (e.payload as { beneficiary: string }).beneficiary]))
      .toEqual([['escrow.refunded', toHex(ALICE)]])
    const body = structuredClone(payout.body)
    body.redeemersByTarget[0]!.fuelLimit = 1n
    expect(compareStep(first.state, signIntent(body), next, ESCROW)).toMatchObject({
      ok: false, stage: 5, code: 'predicate:fuel_exhausted',
    })
  })

  it('replays a mint with a read-only capability and a closure-supplied policy program', () => {
    const state = genesis(agreement)
    const cap = { objectId: fixed(88), version: 0n }
    state.objects.set(toHex(cap.objectId), {
      ...readObject(state, ALICE_REF, false), ...cap, resources: [],
      capability: {
        capId: fixed(89), spec: { kind: 'MintCap', resourceIds: [USD] },
        quantitativeCap: null, delegationDepth: 0,
        temporalBound: { validFromHeight: null, expiresAtHeight: null, expiresAtAuthorityHeight: null },
        revocationAnchor: { authorityLogId: LOG_ID, revocationKey: fixed(90), minAuthorityHeight: 1n },
      },
    })
    const policy: Program = {
      version: 1, datumTy: UnitTy, redeemerTy: UnitTy,
      body: { tag: 'ite', cond: { tag: 'eq', a: { tag: 'vecLen', vecE: { tag: 'ctxResourceDeltas' } },
        b: { tag: 'litU64', n: 1n } }, thenE: { tag: 'accept' }, elseE: { tag: 'reject', code: 1 } },
    }
    const ref = programRef(policy)
    state.definitions.set(toHex(USD), { ...state.definitions.get(toHex(USD))!, policyPredicateRef: ref })
    const body = makeTransfer().body
    body.readOnlyRefs.push({ kind: 'object', objectRef: cap })
    body.resourceDeltas.push({ resourceId: USD, direction: 'mint', fungibleAmount: 5n, authorizingCapRef: cap })
    body.proposedOutputs[0]!.resources[0]!.fungibleAmount += 5n
    body.declaredBounds.maxFuel = 50n
    body.redeemersByTarget.push({ target: { kind: 'resourceDelta', index: 0 }, fuelLimit: 50n,
      redeemer: encodeLedgerCbor(toCbor({ _unit: true })) })
    const signed = signIntent(body)
    const batch = { ...ctx, programs: new Map([[toHex(ref[1]), policy]]) }
    const result = compareStep(state, signed, batch, [ref[1]])
    if (!result.ok) throw new Error(result.code)
    expect(result.state.supply.get(toHex(USD))!.circulating).toBe(105n)
    // The verifier needs no program store: the witness carries the program its digest names.
    const w = generateTransitionWitness(state, signed, batch)
    expect(verifyStep(preOf(state), w, signed, { ...ctx, wasmInterpreter: wasm }))
      .toMatchObject({ ok: true, postStateDigest: ledgerStateDigest(result.state) })
    // Without the program the kernel refuses the fact, and a witness cannot stand in for it.
    expect(executeTransition(state, signed, ctx)).toMatchObject({ ok: false, code: 'predicate:missing_program', stage: 5 })
    expect(verifyStep(preOf(state), generateTransitionWitness(state, signed, ctx), signed, ctx))
      .toEqual({ ok: false, code: 'WITNESS_INCOMPLETE', stage: 0 })
    const other: Program = { ...policy, body: { tag: 'accept' } }
    expect(verifyStep(preOf(state), { ...w, programs: [encodeProgram(other)] }, signed, ctx))
      .toEqual({ ok: false, code: 'CAS_HASH_MISMATCH', stage: 0 })
  })

  it('fails closed on forged, missing, misbound and oversized proofs', () => {
    const state = genesis(agreement), pre = preOf(state)
    const w = generateTransitionWitness(state, init, ctx)
    expect(verifyStep(pre, w, init, ctx)).toMatchObject({ ok: true })
    expect(verifyStep({ ...pre, stateDigest: fixed(0) }, w, init, ctx))
      .toEqual({ ok: false, code: 'ERR_PRESTATE_HEADER_MISMATCH', stage: 0 })
    // The tables do not commit to the ledger's identity: the verifier's own pins decide it.
    expect(verifyStep({ ...pre, logId: fixed(2) }, w, init, ctx)).toMatchObject({ ok: false, code: 'intent:wrong_domain', stage: 1 })
    expect(verifyStep({ ...pre, domainId: 'other' }, w, init, ctx)).toEqual({ ok: false, code: 'WITNESS_INCOMPLETE', stage: 0 })
    const size = encodeTransitionWitness(w).length
    expect(verifyStep(pre, w, init, { ...ctx, maxWitnessBytes: size })).toMatchObject({ ok: true })
    expect(verifyStep(pre, w, init, { ...ctx, maxWitnessBytes: size - 1 }))
      .toEqual({ ok: false, code: 'WITNESS_BUDGET_EXCEEDED', stage: 0 })

    const tampered = structuredClone(w)
    tampered.consumedInputs[0]!.objectProof.leaves[0]![1].fill(0)
    const forgedRef = structuredClone(w)
    forgedRef.readOnlyObjects[0] = { ...forgedRef.readOnlyObjects[0]!, kind: 'absence', valueBytes: null }
    const otherState = generateTransitionWitness(genesis(makeAgreement(600n)), init, ctx)
    const t = w.consumedInputs[0]!
    const forged = [
      tampered, forgedRef,
      { ...w, readOnlyObjects: otherState.readOnlyObjects },
      { ...w, definitions: [] }, { ...w, supply: [] }, { ...w, readOnlyObjects: [] }, { ...w, programs: [] },
      { ...w, existingOutputs: [] }, { ...w, consumedInputs: [] },
      { ...w, consumedInputs: [{ ...t, objectProof: { ...t.objectProof, domain: 'other' } }] },
      { ...w, consumedInputs: [{ ...t, objectProof: { ...t.objectProof, key: fixed(1) } }] },
      { ...w, consumedInputs: [{ ...t, consumedProof: t.objectProof }] },
      // Openings the transition does not name are refused, not ignored.
      { ...w, requestProof: t.objectProof }, { ...w, consumedExportProofs: [] },
    ]
    for (const [i, f] of forged.entries()) {
      expect(verifyStep(pre, f, init, ctx), 'forgery ' + i).toMatchObject({ ok: false, stage: 0 })
    }
    expect(verifyStep(pre, { ...w, roots: otherState.roots }, init, ctx))
      .toEqual({ ok: false, code: 'ERR_PRESTATE_HEADER_MISMATCH', stage: 0 })
    expect(verifyStep(pre, { ...w, roots: w.roots.slice(0, 6) }, init, ctx)).toEqual({ ok: false, code: 'WITNESS_INCOMPLETE', stage: 0 })

    const raw = encodeTransitionWitness(w)
    expect(() => decodeTransitionWitness(raw.slice(0, -1))).toThrow()
    expect(() => decodeTransitionWitness(encodeLedgerCbor(toCbor({ ...w, format: 'chronolog-ledger-witness/v1' })))).toThrow(TypeError)
  })
})

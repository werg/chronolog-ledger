import { afterEach, describe, expect, it } from 'vitest'
import { createHash } from 'node:crypto'
import {
  bytes, committeeConfigHash, decodeLedgerCbor, encodeIntentBody, encodeLedgerCbor, encodeSignedStatement, encodeVersionedObject, executionAttestationPreimage, principalId, sha256, sigPayload, statementDigest, toHex, planId, txId, utf8, verifySettlementQC,
  type CommitteeConfig, type ExecutionSignable, type IntentBody, type OwnershipGuard, type SettlementQC, type VersionedObject,
} from '@chronolog-ledger/core'
import { checkProgram, encodeProgram, staticMaxSteps } from '@chronolog-ledger/crl-ref'
import {
  buildIntent, checkedVault, escrow, ESCROW_AGREEMENT, ESCROW_REF, hold, HOLD_REF, motion, MOTION_REF, NOTES_REF, offer, OFFER_REF, office, OFFICE_REF, order, ORDER_REF, person, PERSON_REF, posts,
  treasury, TREASURY_REF, vault, VAULT_REF, vesting, VESTING_REF, type IntentPlan, type NewOutput,
} from '@chronolog-ledger/kit'
import { owned } from '@chronolog-ledger/kit/testing'
import { materializeOutputs } from '@chronolog-ledger/ledger-program'
import {
  alice, asLean, bob, dave, encode, fixed, fixtureSign, fixtureVerify, kernelRows, key, leanRows, LEDGER, named, oracle,
  reducerRows, Scenario, SIGNERS,
} from './ledger-fixtures.js'
import { escrowDeal, gate, lockAndRelease, world } from './ledger-scenarios.js'

/** A scenario's rows, the same in Lean, in the kernel with either evaluator and in the Node reducer, and as written. */
function decided(s: Scenario) {
  const rows = kernelRows(s), brief = rows.map(({ code, root }) => ({ code, root }))
  expect(named(s, rows.map(({ code }) => ({ code })))).toEqual(named(s, s.steps.map(x => ({ code: x.expected }))))
  expect(named(s, kernelRows(s, 'wasm'))).toEqual(named(s, rows))
  for (const predicates of ['reference', 'wasm'] as const) expect(named(s, reducerRows(s, predicates))).toEqual(named(s, brief))
  expect(named(s, leanRows([s])[0]!)).toEqual(named(s, rows.map(asLean)))
  return rows
}
interface LeanTx { cbor: string; txId: string; planId: string; sigPayload: string; requestKey: string | null; objectIds: string[]; versions: string[]; objects: string[] }
/** The kernel's bytes and ids of a transition body, compared with Lean's. */
function sameTx(body: IntentBody) {
  const cbor = encodeLedgerCbor(encodeIntentBody(body)), id = txId(body), outputs = materializeOutputs(body, id)
  const [lean] = oracle(['tx'], [cbor]) as [LeanTx]
  expect({ cbor: toHex(cbor), txId: toHex(id), planId: toHex(planId(body)), sigPayload: toHex(sigPayload(body.logId, body.domainId, id)), objectIds: outputs.map(o => toHex(o.objectId)),
    versions: outputs.map(o => o.version.toString()), objects: outputs.map(o => toHex(encodeLedgerCbor(encodeVersionedObject(o)))) })
    .toEqual({ cbor: lean.cbor, txId: lean.txId, planId: lean.planId, sigPayload: lean.sigPayload, objectIds: lean.objectIds, versions: lean.versions, objects: lean.objects })
  return { id, outputs }
}

/** GV-07: Alice's 100 to 70 for Bob and 30 for herself, under the object she had. */
const w = world()
const transfer: IntentPlan = { signers: [alice.principalId], inputs: [{ object: w.money }],
  outputs: [{ ownership: owned(bob), resources: [w.cash(70n)] }, { ownership: owned(alice), successorOf: w.money, resources: [w.cash(30n)] }] }

// Authored order (GV-03) is Chronolog's: a page log orders its facts and the ledger consumes that
// order. GV-04, GV-05 (settled batches), GV-14, GV-15 (CAS interruption and resume of a batch fold),
// GV-16 (collaborative domain) and GV-17 (ledger checkpoint) tested removed shapes; Chronolog's own
// suites cover ordering, CAS and checkpoints. IDs are never reused.
// These tests compute without a pause; vitest's worker answers its host only when the event loop turns
afterEach(() => new Promise<void>(done => { setImmediate(done) }))

describe('Golden conformance vectors (TS ↔ Lean 4 parity)', () => {
  it('SHA-256 matches Node crypto & Strict Ledger CBOR rejects floats/non-canonical encodings', () => {
    for (const msg of ['', 'abc', 'chronolog/principal/v1', 'a'.repeat(1000)]) {
      const b = new TextEncoder().encode(msg)
      expect(toHex(sha256(b))).toBe(createHash('sha256').update(b).digest('hex'))
    }
    expect(() => decodeLedgerCbor(new Uint8Array([0xfb, 0x3f, 0xf0, 0, 0, 0, 0, 0, 0]))).toThrow()
    expect(() => decodeLedgerCbor(new Uint8Array([0x9f, 0xff]))).toThrow()
    expect(() => decodeLedgerCbor(new Uint8Array([0x18, 0x05]))).toThrow()
    const bounds = checkProgram(escrow)
    expect(bounds.maxSteps).toBeGreaterThan(0n)
    expect(staticMaxSteps(escrow)).toBe(bounds.maxSteps)
  })

  it('GV-01: a principal is the hash of its public key', () => {
    for (const s of SIGNERS) expect(oracle(['principal', toHex(s.publicKey)])).toEqual([{ principalId: toHex(s.principalId) }])
    expect(alice.principalId).toEqual(sha256(Uint8Array.from([...utf8('chronolog/principal/v1'), ...alice.publicKey])))
  })

  it('GV-02: the body\'s canonical bytes, transaction id, signed payload and materialized outputs', () => {
    const body = buildIntent(LEDGER, { ...transfer, outputs: [...transfer.outputs!, { ownership: { kind: 'immutable' }, datum: encode({ outputOrdinal: 0 }) }] })
    const { outputs } = sameTx(body)
    expect(outputs.map(o => [o.version, toHex(o.objectId) === toHex(w.money.objectId)])).toEqual([[0n, false], [1n, true], [0n, false]])
  })

  it('GV-06: a key withdrawn at a later authority cut refuses its signer, and so does a revocation', () => {
    const s = new Scenario('GV-06', w.genesis), [, rest] = s.run('at the first cut', transfer) as [VersionedObject, VersionedObject]
    const spend: IntentPlan = { signers: [alice.principalId], inputs: [{ object: rest }], outputs: [{ ownership: owned(bob), resources: [w.cash(30n)] }] }
    const later = { edit: (b: IntentBody) => { b.authorityCutMs = 2n }, binding: { cut: 2n } }
    s.run('at a later cut without the key', spend, 'auth:unknown_principal@2', { ...later, keys: SIGNERS.slice(1).map(x => x.publicKey) })
    s.run('at a later cut that revoked her', spend, 'auth:revoked@2', { ...later, binding: { cut: 2n, revoked: [alice.principalId] } })
    s.run('naming the first cut', spend, 'auth:authority_cut_mismatch@2', { binding: { cut: 2n } })
    s.run('at a later cut with the key', spend, 'accepted', later)
    decided(s)
  })

  it('GV-07 & GV-08: a transfer, then another of the same input and the same one again', () => {
    const s = new Scenario('GV-07', w.genesis)
    sameTx(buildIntent(LEDGER, transfer))
    s.run('GV-07', transfer)
    s.run('GV-08 another transfer of the input', { ...transfer, outputs: [{ ownership: owned(bob), resources: [w.cash(100n)] }] }, 'object:already_consumed@3')
    s.run('GV-08 the same transfer', transfer, 'intent:duplicate_already_committed@1')
    const [first, other, again] = decided(s)
    expect([other!.root, again!.root]).toEqual([first!.root, first!.root])
  })

  it('GV-09 & GV-10: the escrow program and its agreement, a lock and a release', () => {
    expect(oracle(['escrow-ref'])).toEqual([{ ref: toHex(ESCROW_REF[1]), program: toHex(encodeProgram(escrow)), agreementType: toHex(ESCROW_AGREEMENT) }])
    // So are the other programs the Lean library proves something about
    for (const [name, ref, program] of [['vault', VAULT_REF, vault], ['vesting', VESTING_REF, vesting], ['treasury', TREASURY_REF, treasury], ['motion', MOTION_REF, motion],
      ['offer', OFFER_REF, offer], ['order', ORDER_REF, order], ['office', OFFICE_REF, office],
      ['hold', HOLD_REF, hold], ['person', PERSON_REF, person]] as const) {
      expect(oracle([name + '-ref']), name).toEqual([{ ref: toHex(ref[1]), program: toHex(encodeProgram(program)) }])
    }
    // And those of posts and checked vaults, which name others (CheckedProofs.lean)
    expect(oracle(['checked-refs', toHex(NOTES_REF[1])])).toEqual([{ posts: toHex(encodeProgram(posts)), checkedVault: toHex(encodeProgram(checkedVault)) }])
    const { s, lock, box, agreement, settle } = lockAndRelease()
    expect(oracle(['statement'], [encodeLedgerCbor(encodeSignedStatement(agreement))])).toEqual([{ digest: toHex(statementDigest(agreement.core)) }])
    expect(sameTx(buildIntent(LEDGER, lock)).outputs[0]!.objectId).toEqual(box.objectId)
    sameTx(buildIntent(LEDGER, settle(box, 'Release', alice)))
    const [locked, released] = decided(s)
    expect(locked!.effects).toEqual([])
    expect(released!.effects).toMatchObject([{ topic: 'ledger.consumed', payload: { objectId: toHex(box.objectId), version: '0', predicate: toHex(ESCROW_REF[1]),
      outputs: [{ owner: toHex(bob.principalId), resources: [{ resourceId: toHex(w.usd.resourceId), quantity: '100', units: [] }] }] } }])
  })

  it('GV-11, GV-12 & GV-13: two escrows and one payout, a payout nobody can spend, and the deadline', () => {
    const { deal, lock, settle } = escrowDeal({ deadlineMs: 500n }), s = new Scenario('GV-11', w.genesis)
    s.now = 200n
    const [one] = s.run('locked', lock) as [VersionedObject]
    // 45 minted and the 5 of `locked` make `more` another 100
    const [two] = s.run('a second one', { ...lock, inputs: [{ object: w.more }, { object: w.locked, redeemer: encode(1n) }], refs: [w.mint],
      deltas: [{ entry: w.cash(45n), direction: 'mint', capability: w.mint }] }) as [VersionedObject]
    s.now = 300n
    const to = (who: typeof bob, allocatedTo?: VersionedObject): NewOutput =>
      ({ ownership: owned(who), resources: [w.cash(100n)], ...(allocatedTo ? { allocatedTo } : {}) })
    const both = (...outputs: NewOutput[]): IntentPlan => ({ signers: [alice.principalId], inputs: [one, two].map(o => settle(o, 'Release', alice).inputs![0]!), outputs })
    const wrong = 'predicate:rejected(1008)@5'
    for (const [name, mine, theirs] of [['the payout to the first', one, undefined], ['the payout to the second', two, undefined], ['one each', one, two],
      ['one each, crossed', two, one], ['both to the first', one, one], ['both to the second', two, two], ['none', undefined, undefined]] as const)
      s.run('GV-11 one payout, allocated: ' + name, both(to(bob, mine), to(dave, theirs)), wrong)
    const paid = s.branch('a payout for each')
    paid.run('GV-11 two payouts', both(to(bob, one), to(bob, two)))
    const shared: OwnershipGuard = { kind: 'sharedByPredicate', domainId: LEDGER.domainId, predicateRef: ESCROW_REF, paramsDigest: ESCROW_AGREEMENT }
    for (const [name, ownership] of [['a predicate', { ...gate, checkOnInit: false }], ['a shared predicate', shared], ['nobody', { kind: 'immutable' }]] as const)
      s.run('GV-12 a payout owned by ' + name, settle(one, 'Release', alice, { ownership, datum: one.datum, ...(name === 'a shared predicate' ? { redeemer: lock.outputs![0]!.redeemer! } : {}) }), wrong)
    for (const [time, release, refund] of [[499n, null, 1007], [500n, 1005, null], [501n, 1005, null]] as const)
      for (const [how, code] of [['Release', release], ['Refund', refund]] as const) {
        const at = s.branch(`GV-13 ${how} at ${time}`)
        at.run('decided', settle(one, how, alice), code === null ? 'accepted' : `predicate:rejected(${code})@5`, { time })
        decided(at)
      }
    decided(s)
    decided(paid)
  })

  it('GV-18: a certificate counts by the weight of who signed, over the state and cut it names', () => {
    const keys = [key(11), key(12), key(13), key(14)], logId = LEDGER.logId, domainId = 'escrow', contractHash = fixed(21)
    const committee: CommitteeConfig = { members: keys.map((pubKey, i) => ({ principalId: principalId(pubKey), pubKey, weight: i ? 1n : 4n })) }
    const signable: ExecutionSignable = { logId, domainId, contractHash, committeeConfigHash: committeeConfigHash(committee), executedThroughMs: 1n,
      executedInputFrontierHash: fixed(22), executionFrontierHash: fixed(23), domainStateRoot: fixed(24) }
    const ctx = { logId, domainId, contractHash, throughMs: 1n, verifySignature: fixtureVerify }
    const qcOf = (s: ExecutionSignable, bitmap: number, signers: number[]): SettlementQC => ({ format: 'chronolog-settlement-qc/v1', qcKind: 'execution',
      committeeConfigHash: s.committeeConfigHash, signerBitmap: Uint8Array.of(bitmap), signatures: signers.map(i => fixtureSign(keys[i]!, executionAttestationPreimage(s))) })
    const [lean] = oracle(['weighted-qc']) as [{ bitmaps: Record<string, { accepted: boolean; code: string }> }]
    // The three light members, the heavy one alone, the heavy one with another, and a bit nobody has
    for (const [bitmap, signers, code] of [[0x0e, [1, 2, 3], 'qc:insufficient_weight'], [0x01, [0], 'qc:insufficient_weight'], [0x03, [0, 1], 'accepted'],
      [0x13, [0, 1], 'qc:nonzero_bitmap_padding']] as const) {
      const r = verifySettlementQC(signable, qcOf(signable, bitmap, [...signers]), committee, ctx)
      expect(r.ok ? 'accepted' : r.code).toBe(code)
      expect(lean.bitmaps[bitmap.toString(16).padStart(2, '0')]).toMatchObject({ accepted: code === 'accepted', code })
    }
    // Well signed over another cut, it says nothing of this one, and signatures over one state say nothing of another
    const later = { ...signable, executedThroughMs: 2n }, good = qcOf(signable, 0x03, [0, 1])
    expect(verifySettlementQC(later, qcOf(later, 0x03, [0, 1]), committee, { ...ctx, throughMs: 2n }).ok).toBe(true)
    expect(verifySettlementQC(later, qcOf(later, 0x03, [0, 1]), committee, ctx)).toEqual({ ok: false, code: 'qc:context_mismatch' })
    expect(verifySettlementQC({ ...signable, domainStateRoot: fixed(25) }, good, committee, ctx)).toEqual({ ok: false, code: 'qc:invalid_signature' })
    // What a transition's codec refuses first, for whoever holds a certificate that was never encoded
    expect(verifySettlementQC(signable, { ...good, format: 'chronolog-settlement-qc/v2' as never }, committee, ctx)).toEqual({ ok: false, code: 'qc:invalid_config' })
    expect(verifySettlementQC(signable, { ...good, qcKind: 'commit' as never }, committee, ctx)).toEqual({ ok: false, code: 'qc:context_mismatch' })
    expect(verifySettlementQC(signable, { ...good, signatures: [good.signatures[0]!, good.signatures[1]!.slice(1)] }, committee, ctx)).toEqual({ ok: false, code: 'qc:invalid_sig_length' })
  })
})

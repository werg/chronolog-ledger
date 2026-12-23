import { describe, expect, it } from 'vitest'
import { encodeLedgerCbor, planId, sha256, toCbor, toHex, utf8, type ResourceEntry } from '@chronolog-ledger/core'
import { programRef, UnitTy, type Program } from '@chronolog-ledger/crl-ref'
import { ESCROW_REF, pay, type IntentPlan } from '@chronolog-ledger/kit'
import { capability, owned, TestLedger, testSigner } from '@chronolog-ledger/kit/testing'
import { accountKey, executeTransition, ledgerStateRoot, MissingTableNode, type BatchContext, type LedgerState } from '@chronolog-ledger/ledger-program'
import {
  CRL_INTERPRETER_SHA256, CrlWasmInterpreter, decodeLedgerWitness, encodeLedgerWitness, generateTransitionWitness, openWitness,
  verifyStep, witnessReads, witnessStateDigest, type LedgerPreState,
} from '@chronolog-ledger/runtime'
import { binary, escrowLedger } from './interpreter-fixture.js'

// The build must reproduce the committed digest; a self-computed pin would accept any binary.
const wasm = new CrlWasmInterpreter(binary, CRL_INTERPRETER_SHA256)
const zero = new Uint8Array(32)
const preOf = (state: LedgerState): LedgerPreState => ({ logId: state.logId, domainId: state.domainId, stateDigest: ledgerStateRoot(state) })

/** The kernel on the full state and `verifyStep` on the witness alone, by both evaluators, agree exactly. */
function compareStep(l: TestLedger, plan: IntentPlan) {
  const state = l.state, intent = l.sign(plan), ctx: BatchContext = l.context(intent, { statements: plan.statements ?? [] })
  const before = JSON.stringify(state.toJson())
  const expected = executeTransition(state, intent, ctx)
  const w = generateTransitionWitness(state, intent, ctx), raw = encodeLedgerWitness(w)
  expect(JSON.stringify(state.toJson())).toBe(before)
  expect(decodeLedgerWitness(raw)).toEqual(w)
  expect(witnessStateDigest(w)).toEqual(ledgerStateRoot(state))
  for (const wasmInterpreter of [undefined, wasm]) {
    const result = verifyStep(preOf(state), structuredClone(w), intent, { ...ctx, ...(wasmInterpreter ? { wasmInterpreter } : {}) })
    if (!expected.ok) expect(result).toEqual({ ok: false, code: expected.code, stage: expected.stage })
    else expect(result).toEqual({ ok: true, postStateDigest: ledgerStateRoot(expected.state), txId: expected.txId,
      effects: expected.effects, fuelUsed: expected.fuelUsed, witnessBytes: raw.length })
  }
  return expected
}
/** Compare, then keep the accepted state. */
function step(l: TestLedger, plan: IntentPlan) {
  const result = compareStep(l, plan)
  if (!result.ok) throw new Error(result.code)
  l.state = result.state
  return result
}

describe('stateless ledger verification', () => {
  it('leaves untouched entries as they were and refuses a consumed input and a repeated command from proven state', () => {
    const { ledger: l, p, buyer, seller } = escrowLedger(), [coin, other] = p.coins
    const kept = l.state.objects.bytes(toHex(other!.objectId))
    const pay: IntentPlan = { signers: [buyer.principalId], inputs: [{ object: coin! }], outputs: [{ ownership: owned(seller), resources: coin!.resources }] }
    const command: IntentPlan = { ...pay, commandId: sha256(utf8('pay-1')) }
    const first = step(l, command)
    expect(l.state.objects.bytes(toHex(other!.objectId))).toEqual(kept)
    expect(l.state.receipts.has(toHex(planId(l.sign(command).body)))).toBe(true)
    expect(compareStep(l, pay)).toMatchObject({ ok: false, code: 'object:already_consumed' })
    expect(compareStep(l, command)).toMatchObject({ ok: false, code: 'intent:duplicate_already_committed', stage: 1 })
  })

  it('refuses at the same stage and with the same code as the kernel', () => {
    const { ledger: l, p, buyer, seller } = escrowLedger(), [coin] = p.coins
    const pay = (r: ResourceEntry): IntentPlan => ({ signers: [buyer.principalId], inputs: [{ object: coin! }], outputs: [{ ownership: owned(seller), resources: [r] }] })
    expect(compareStep(l, pay({ resourceId: p.usd.resourceId, amount: 101n }))).toMatchObject({ ok: false, code: 'conservation:mismatch' })
    expect(compareStep(l, pay({ resourceId: zero, amount: 100n }))).toMatchObject({ ok: false, code: 'conservation:unknown_resource' })
    expect(compareStep(l, { ...pay(coin!.resources[0]!), signers: [seller.principalId] })).toMatchObject({ ok: false, code: 'auth:missing_owner_signature' })
    expect(compareStep(l, { ...pay(coin!.resources[0]!), signers: [seller.principalId, buyer.principalId], validUntilMs: 1n })).toMatchObject({ ok: false, code: 'bounds:invalid_window', stage: 1 })
  })

  it('recomputes the state and effects of an escrow locked, released and refunded', () => {
    const { ledger: l, p, deal, lock, seller, buyer } = escrowLedger()
    const locked = step(l, lock), box = locked.outputs[0]!
    expect(locked.effects).toEqual([])
    l.now = 300n
    expect(compareStep(l, p.settle(box, deal, 'Refund'))).toMatchObject({ ok: false, code: 'predicate:rejected(1007)' })
    const starved = p.settle(box, deal, 'Release')
    expect(compareStep(l, { ...starved, inputs: [{ ...starved.inputs![0]!, fuel: 1n }] })).toMatchObject({ ok: false, code: 'predicate:fuel_exhausted' })
    const paid = (how: 'Release' | 'Refund') => {
      const r = compareStep(l, p.settle(box, deal, how))
      if (!r.ok) throw new Error(r.code)
      expect(r.state.objects.has(toHex(box.objectId))).toBe(false)
      return r.effects.map(e => [e.topic, (e.payload as { outputs: { owner: string }[] }).outputs.map(o => o.owner)])
    }
    expect(paid('Release')).toEqual([['ledger.consumed', [toHex(seller.principalId)]]])
    l.now = 600n
    expect(paid('Refund')).toEqual([['ledger.consumed', [toHex(buyer.principalId)]]])
  })

  it('replays a payment between accounts from a witness, and proves one balance or its absence alone', () => {
    const payer = testSigner('payer'), payee = testSigner('payee'), ku = new TestLedger([payer]).descriptor(payer, 'ku')
    const l = new TestLedger([payer, payee], { resources: [ku], accounts: [{ principalId: payer.principalId, resourceId: ku.resourceId, amount: 50n }] })
    const send = (amount: bigint) => pay({ from: payer.principalId, to: payee.principalId, resourceId: ku.resourceId, amount })
    step(l, send(20n))
    expect(compareStep(l, send(31n))).toMatchObject({ ok: false, code: 'account:insufficient', stage: 4 })
    const key = accountKey(payee.principalId, ku.resourceId), none = accountKey(payee.principalId, zero)
    const w = witnessReads(l.state, t => { t.accounts.get(key); t.accounts.get(none) })
    const opened = openWitness(preOf(l.state), decodeLedgerWitness(encodeLedgerWitness(w)))
    expect(opened.accounts.get(key)).toEqual({ balance: 20n })
    expect(opened.accounts.get(none)).toBeUndefined()
  })

  it('runs a mint policy from the witness, which holds the program as an entry of the tables', () => {
    const issuer = testSigner('issuer')
    const policy: Program = { version: 1, datumTy: UnitTy, redeemerTy: UnitTy,
      body: { tag: 'ite', cond: { tag: 'eq', a: { tag: 'vecLen', vecE: { tag: 'ctxResourceDeltas' } }, b: { tag: 'litU64', n: 1n } },
        thenE: { tag: 'accept' }, elseE: { tag: 'reject', code: 1 } } }
    const l = new TestLedger([issuer], { programs: [policy] }), unit = encodeLedgerCbor(toCbor({ _unit: true }))
    const token = l.descriptor(issuer, 'token', { policyPredicateRef: programRef(policy) }), five: ResourceEntry = { resourceId: token.resourceId, amount: 5n }
    const defined = step(l, { signers: [issuer.principalId], definitions: [token],
      outputs: [{ ownership: owned(issuer), capability: capability({ kind: 'MintCap', resourceIds: [token.resourceId] }) }] })
    const cap = defined.outputs[0]!
    const mint: IntentPlan = { signers: [issuer.principalId], refs: [cap], deltas: [{ entry: five, direction: 'mint', capability: cap, redeemer: unit }],
      outputs: [{ ownership: owned(issuer), resources: [five] }] }
    const minted = compareStep(l, mint)
    if (!minted.ok) throw new Error(minted.code)
    expect(minted.state.supply.get(toHex(token.resourceId))!.circulating).toBe(5n)
    expect(compareStep(l, { ...mint, deltas: [mint.deltas![0]!, mint.deltas![0]!], outputs: [{ ownership: owned(issuer), resources: [{ ...five, amount: 10n }] }] }))
      .toMatchObject({ ok: false, code: 'predicate:rejected(1)' })
  })

  it('shows single entries, present or absent, under a root the reader trusts', () => {
    const { ledger: l, p, lock } = escrowLedger()
    step(l, lock)
    const pre = preOf(l.state), coin = toHex(p.coins[1]!.objectId), spent = toHex(p.coins[0]!.objectId)
    const w = witnessReads(l.state, t => { t.objects.get(coin); t.objects.get(spent) })
    const opened = openWitness(pre, decodeLedgerWitness(encodeLedgerWitness(w)))
    expect(opened.objects.get(coin)).toEqual(p.coins[1])
    expect(opened.objects.get(spent)).toBeUndefined()
    expect(() => openWitness(pre, { ...w, nodes: [] }).objects.get(coin)).toThrow(MissingTableNode)
    expect(() => openWitness({ ...pre, stateDigest: zero }, w)).toThrow('ERR_PRESTATE_HEADER_MISMATCH')
    expect(witnessReads(l.state, t => { t.programs.get(toHex(ESCROW_REF[1])) }).nodes.length).toBeGreaterThan(0)
  })

  it('fails closed on forged, missing, misbound and oversized proofs', () => {
    const { ledger: l, p, lock } = escrowLedger(), other = escrowLedger()
    // Commit the genesis so that the tree has nodes, on two ledgers whose tables differ
    step(l, { signers: [p.buyer.principalId], inputs: [{ object: p.coins[1]! }], outputs: [{ ownership: owned(p.seller), resources: p.coins[1]!.resources }] })
    step(other.ledger, { signers: [p.buyer.principalId], inputs: [{ object: p.coins[1]! }], outputs: [{ ownership: owned(p.buyer), resources: p.coins[1]!.resources }] })
    const intent = l.sign(lock), ctx = l.context(intent, { statements: lock.statements ?? [] }), pre = preOf(l.state)
    const w = generateTransitionWitness(l.state, intent, ctx), theirs = generateTransitionWitness(other.ledger.state, intent, ctx)
    const verify = (witness = w, trusted = pre, more: { maxWitnessBytes?: number } = {}) => verifyStep(trusted, witness, intent, { ...ctx, ...more })
    expect(verify()).toMatchObject({ ok: true })
    expect(verify(w, { ...pre, stateDigest: zero })).toEqual({ ok: false, code: 'ERR_PRESTATE_HEADER_MISMATCH', stage: 0 })
    // The tables do not commit to the ledger's identity: the verifier's own pins decide it.
    expect(verify(w, { ...pre, logId: zero })).toMatchObject({ ok: false, code: 'intent:wrong_domain', stage: 1 })
    expect(verify(w, { ...pre, domainId: 'other' })).toMatchObject({ ok: false, code: 'intent:wrong_domain', stage: 1 })
    const size = encodeLedgerWitness(w).length
    expect(verify(w, pre, { maxWitnessBytes: size })).toMatchObject({ ok: true })
    expect(verify(w, pre, { maxWitnessBytes: size - 1 })).toEqual({ ok: false, code: 'WITNESS_BUDGET_EXCEEDED', stage: 0 })

    // Every node the transition reads is needed: one dropped or changed byte leaves the walk short
    const changed = structuredClone(w), bytes = changed.nodes[0]!.bytes
    bytes[bytes.length - 1]! ^= 1
    const forged = [changed, ...w.nodes.map((_, i) => ({ ...w, nodes: w.nodes.filter((_n, k) => k !== i) })), { ...w, nodes: theirs.nodes }, { ...w, nodes: [] }]
    for (const [i, f] of forged.entries()) expect(verify(f), 'forgery ' + i).toEqual({ ok: false, code: 'WITNESS_INCOMPLETE', stage: 0 })
    expect(verify({ ...w, root: theirs.root })).toEqual({ ok: false, code: 'ERR_PRESTATE_HEADER_MISMATCH', stage: 0 })
    expect(verify({ ...w, root: theirs.root }, { ...pre, stateDigest: theirs.root })).toEqual({ ok: false, code: 'WITNESS_INCOMPLETE', stage: 0 })

    const raw = encodeLedgerWitness(w)
    expect(() => decodeLedgerWitness(raw.slice(0, -1))).toThrow()
    expect(() => decodeLedgerWitness(encodeLedgerCbor(toCbor({ ...w, format: 'chronolog-ledger-witness/v3' })))).toThrow(TypeError)
  })
})

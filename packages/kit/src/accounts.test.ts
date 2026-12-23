import { describe, expect, it } from 'vitest'
import { sha256, toHex, utf8, type ResourceEntry, type VersionedObject } from '@chronolog-ledger/core'
import { LedgerState } from '@chronolog-ledger/ledger-program'
import { capture, credit, deposit, hold, pay, payOut, placeHold, readHold, releaseExpired } from './accounts.js'
import { escrow, lockEscrow, settleEscrow, signEscrowAgreement } from './escrow.js'
import type { IntentPlan } from './intent.js'
import { capability, owned, TestLedger, testSigner } from './testing.js'

const alice = testSigner('alice'), bob = testSigner('bob'), carol = testSigner('carol')
const all = [alice, bob, carol]
/** Alice starts with 100 ku in her account, set by the genesis. */
function world() {
  const probe = new TestLedger(all), ku = probe.descriptor(alice, 'ku')
  const l = new TestLedger(all, { programs: [escrow, hold], resources: [ku], accounts: [{ principalId: alice.principalId, resourceId: ku.resourceId, amount: 100n }] })
  const amount = (n: bigint): ResourceEntry => ({ resourceId: ku.resourceId, amount: n })
  const send = (n: bigint, from = alice, to = bob) => pay({ from: from.principalId, to: to.principalId, resourceId: ku.resourceId, amount: n })
  return { l, ku, amount, send, balances: () => all.map(s => l.balance(s, ku)) }
}

describe('accounts', () => {
  it('pays from one account to another, with the payer signing', () => {
    const { l, send, balances, ku } = world()
    l.apply(send(30n))
    expect(balances()).toEqual([70n, 30n, 0n])
    expect(l.outcome({ ...send(30n), signers: [bob.principalId] })).toBe('auth:missing_owner_signature')
    expect(l.outcome(send(71n))).toBe('account:insufficient')
    expect(l.outcome(send(0n))).toBe('account:malformed')
    expect(l.outcome(send(1n, carol))).toBe('account:insufficient')
    // No object is made, and an emptied account leaves no record
    expect(l.state.objects.keys()).toEqual([])
    l.apply(send(70n))
    expect(balances()).toEqual([0n, 100n, 0n])
    expect(l.state.accounts.keys()).toHaveLength(1)
    expect(l.state.supply.get(toHex(ku.resourceId))).toMatchObject({ totalMinted: 100n, circulating: 100n })
  })
  it('keeps equal payments apart, and a retry the same', () => {
    const { l, send, balances } = world(), once = send(10n)
    l.apply(once)
    expect(l.outcome(once)).toBe('intent:duplicate_already_committed')
    // The same command for another amount is a mistake, not a second payment
    expect(l.outcome({ ...send(11n), commandId: once.commandId! })).toBe('intent:command_id_conflict')
    // Signed before the first one landed, and still good
    l.apply(send(10n))
    expect(balances()).toEqual([80n, 20n, 0n])
  })
  it('conserves what it moves, and never spends what the same transition pays in', () => {
    const { l, ku, amount, send } = world(), take = { principalId: alice.principalId, resourceId: ku.resourceId, amount: 10n }
    const base = send(10n)
    expect(l.outcome({ ...base, outputs: [credit(bob.principalId, amount(11n))] })).toBe('conservation:mismatch')
    expect(l.outcome({ ...base, outputs: [] })).toBe('conservation:mismatch')
    expect(l.outcome({ ...base, withdrawals: [] })).toBe('conservation:mismatch')
    expect(l.outcome({ ...base, withdrawals: [take, take] })).toBe('account:malformed')
    expect(l.outcome({ ...base, withdrawals: [{ ...take, amount: 101n }], outputs: [credit(alice.principalId, amount(101n))] })).toBe('account:insufficient')
    expect(l.outcome({ ...base, withdrawals: [{ ...take, resourceId: sha256(utf8('?')) }] })).toBe('conservation:unknown_resource')
    const twice: IntentPlan = { ...base, outputs: [credit(bob.principalId, amount(4n)), credit(bob.principalId, amount(6n))] }
    l.apply(twice)
    expect(l.balance(bob, ku)).toBe(10n)
  })
  it('refuses a payment that is more or less than an amount for a principal', () => {
    const { l, amount, send } = world(), to = credit(bob.principalId, amount(10n)), art = l.descriptor(bob, 'art', { kind: 'non-fungible' })
    const one: ResourceEntry = { resourceId: art.resourceId, units: [sha256(utf8('1'))] }
    const shape = (o: object) => l.outcome({ ...send(10n), outputs: [{ ...to, ...o }] })
    expect(shape({ datum: Uint8Array.of(1) })).toBe('account:malformed')
    expect(shape({ resources: [] })).toBe('account:malformed')
    expect(shape({ ownership: { kind: 'immutable' } })).toBe('account:malformed')
    expect(shape({ capability: capability({ kind: 'ActCap', grantor: alice.principalId, scope: 'x', targetObjectId: null, boundDigest: null }) })).toBe('account:malformed')
    expect(l.outcome({ signers: [bob.principalId], definitions: [art], deltas: [{ entry: one, direction: 'mint', capability: null }],
      outputs: [credit(bob.principalId, one)] })).toBe('account:malformed')
  })
  it('moves value between accounts and objects, and mints into an account', () => {
    const { l, ku, amount, balances } = world()
    const p = { from: alice.principalId, to: bob.principalId, resourceId: ku.resourceId, amount: 25n }
    const [coin] = l.apply(payOut(p)) as [VersionedObject]
    expect(balances()).toEqual([75n, 0n, 0n])
    expect(l.outcome(deposit(coin, alice.principalId))).toBe('auth:missing_owner_signature')
    l.apply(deposit(coin, bob.principalId, carol.principalId))
    expect(balances()).toEqual([75n, 0n, 25n])
    const gold = l.descriptor(bob, 'gold')
    l.apply({ signers: [bob.principalId], definitions: [gold], deltas: [{ entry: { resourceId: gold.resourceId, amount: 7n }, direction: 'mint', capability: null }],
      outputs: [credit(carol.principalId, { resourceId: gold.resourceId, amount: 7n })] })
    expect(l.balance(carol, gold)).toBe(7n)
    // Two resources out of accounts in one transition, each payer signing
    l.apply({ signers: [alice.principalId, carol.principalId], commandId: sha256(utf8('swap')), withdrawals: [
      { principalId: alice.principalId, resourceId: ku.resourceId, amount: 5n }, { principalId: carol.principalId, resourceId: gold.resourceId, amount: 7n }],
    outputs: [credit(carol.principalId, amount(5n)), credit(alice.principalId, { resourceId: gold.resourceId, amount: 7n })] })
    expect([l.balance(alice, gold), l.balance(carol, gold), l.balance(carol, ku)]).toEqual([7n, 0n, 30n])
  })
  it('spends an account by an allowance, exactly and within its limits', () => {
    const { l, ku, balances } = world()
    const allow = capability({ kind: 'SpendCap', grantor: alice.principalId, resourceIds: [ku.resourceId], allowedRecipients: [carol.principalId] },
      { limits: { total: 30n, perTx: 20n, period: { lengthMs: 1000n, amount: 25n } } })
    const [cap] = l.apply({ signers: [alice.principalId], outputs: [{ ownership: owned(bob), capability: allow }] }) as [VersionedObject]
    const spend = (n: bigint, to = carol, from = alice) => pay({ from: from.principalId, to: to.principalId, resourceId: ku.resourceId, amount: n,
      allowance: { capability: cap, by: bob.principalId } })
    expect(l.outcome(spend(21n))).toBe('capability:quantitative_exceeded')
    expect(l.outcome(spend(5n, bob))).toBe('capability:scope_violation')
    expect(l.outcome(spend(5n, carol, carol))).toBe('capability:scope_violation')
    expect(l.outcome({ ...spend(5n), uses: [] })).toBe('auth:missing_owner_signature')
    expect(l.outcome({ ...spend(5n), signers: [alice.principalId, bob.principalId] })).toBe('capability:unneeded_use')
    l.apply(spend(20n))
    expect(l.outcome(spend(6n))).toBe('capability:quantitative_exceeded')
    l.now = 2000n
    expect(l.outcome(spend(11n))).toBe('capability:quantitative_exceeded')
    l.apply(spend(10n))
    expect(balances()).toEqual([70n, 0n, 30n])
    expect(l.state.grants.get(toHex(cap.objectId))).toMatchObject({ used: 30n })
    l.apply({ signers: [alice.principalId], revoke: [cap] })
    expect(l.outcome(spend(1n))).toBe('capability:revoked')
  })
  it('pays an escrow out into an account', () => {
    const { l, ku, amount, balances } = world()
    const deal = { buyer: alice.principalId, seller: bob.principalId, arbiter: null, asset: amount(40n), deadlineMs: 2000n, documentDigest: sha256(utf8('deal')) }
    const agreement = signEscrowAgreement(l.ref, deal, alice, bob)
    const [box] = l.apply({ signers: [alice.principalId], statements: [agreement], outputs: [lockEscrow(l.ref, deal, agreement)],
      withdrawals: [{ principalId: alice.principalId, resourceId: ku.resourceId, amount: 40n }] }) as [VersionedObject]
    const { input, output } = settleEscrow(box, deal, 'Release')
    const settle = (o = output): IntentPlan => ({ signers: [alice.principalId], inputs: [input], outputs: [{ ...o, toAccount: true }] })
    expect(l.outcome(settle({ ...output, ownership: owned(carol) }))).toBe('predicate:rejected(1008)')
    const done = l.try(settle())
    expect(done.ok && done.effects[0]!.payload).toMatchObject({ outputs: [{ objectId: '', owner: toHex(bob.principalId), resources: [{ quantity: '40' }] }] })
    l.apply(settle())
    expect(balances()).toEqual([60n, 40n, 0n])
  })
  it('matches a simple model over a random run', () => {
    const { l, ku, balances } = world(), model = [100n, 0n, 0n]
    let x = 7
    const next = (n: number) => (x = (x * 1103515245 + 12345) & 0x7fffffff) % n
    for (let i = 0; i < 60; i++) {
      const from = next(3), to = next(3), n = BigInt(1 + next(60)), ok = model[from]! >= n
      const plan = pay({ from: all[from]!.principalId, to: all[to]!.principalId, resourceId: ku.resourceId, amount: n })
      const result = l.try(plan)
      expect(result.ok ? 'accepted' : result.code).toBe(ok ? 'accepted' : 'account:insufficient')
      if (!result.ok) continue
      l.state = result.state
      model[from]! -= n
      model[to]! += n
      expect(balances()).toEqual(model)
    }
    expect(balances().reduce((a, b) => a + b)).toBe(100n)
    // Read back from the tree alone
    l.state = new LedgerState(l.state.logId, l.state.domainId, l.state.toJson())
    expect(balances()).toEqual(model)
  })
})

describe('holds', () => {
  function held(n = 40n) {
    const w = world(), terms = { payer: alice.principalId, payee: bob.principalId, expiresMs: 5000n, reference: null }
    const [box] = w.l.apply(placeHold({ from: alice.principalId, to: bob.principalId, resourceId: w.ku.resourceId, amount: n, expiresMs: 5000n })) as [VersionedObject]
    return { ...w, terms, box }
  }
  it('sets an amount aside that the payee captures in part', () => {
    const { l, box, terms, balances } = held()
    expect(balances()).toEqual([60n, 0n, 0n])
    expect(readHold(box)).toEqual(terms)
    const plan = capture(box, terms, 25n)
    expect(l.outcome({ ...plan, signers: [alice.principalId] })).toBe('predicate:rejected(1102)')
    expect(l.outcome(releaseExpired(box, terms, alice.principalId))).toBe('predicate:rejected(1102)')
    l.apply(plan)
    expect(balances()).toEqual([75n, 25n, 0n])
    expect(l.outcome(plan)).toBe('intent:duplicate_already_committed')
    expect(() => capture(box, terms, 41n)).toThrow('hold: amount')
  })
  it('returns to the payer when the payee lets go or it expires, and only then', () => {
    const { l, box, terms, balances, amount } = held()
    expect(l.outcome(capture(box, terms, 0n))).toBe('accepted')
    l.now = 4999n
    expect(l.outcome(capture(box, terms, 40n))).toBe('accepted')
    l.now = 5000n
    expect(l.outcome(capture(box, terms, 40n))).toBe('predicate:rejected(1103)')
    expect(l.outcome(capture(box, terms, 1n))).toBe('predicate:rejected(1103)')
    const back = releaseExpired(box, terms, carol.principalId)
    // Whoever returns it cannot keep any: not beside the payment, and not by leaving the payment unallocated
    expect(l.outcome({ ...back, outputs: [{ ...credit(alice.principalId, amount(39n)), allocatedTo: box }, credit(carol.principalId, amount(1n))] })).toBe('predicate:rejected(1103)')
    expect(l.outcome({ ...back, outputs: [credit(alice.principalId, amount(40n))] })).toBe('predicate:rejected(1103)')
    l.apply(back)
    expect(balances()).toEqual([100n, 0n, 0n])
  })
  it('says what it is for, which changes nothing about what can be done with it', () => {
    const { l, ku, balances } = world(), order = sha256(utf8('order 7')), p = { from: alice.principalId, to: bob.principalId, resourceId: ku.resourceId, amount: 30n, expiresMs: 5000n }
    const [first, second] = [placeHold({ ...p, reference: order }), placeHold({ ...p, reference: order, commandId: sha256(utf8('again')) })].map(plan => l.apply(plan)[0]!)
    expect(readHold(first!)).toEqual({ payer: p.from, payee: p.to, expiresMs: 5000n, reference: order })
    l.apply(capture(first!, readHold(first!)!, 10n))
    l.now = 5000n
    l.apply(releaseExpired(second!, readHold(second!)!, carol.principalId))
    expect(balances()).toEqual([90n, 10n, 0n])
    expect(() => placeHold({ ...p, reference: order.slice(1) })).toThrow()
  })
  it('returns two expired holds at once, never counting one payment twice', () => {
    const s = held(30n), [second] = s.l.apply(placeHold({ from: alice.principalId, to: bob.principalId, resourceId: s.ku.resourceId, amount: 30n, expiresMs: 5000n })) as [VersionedObject]
    s.l.now = 6000n
    const plans = [s.box, second].map(b => releaseExpired(b, s.terms, carol.principalId))
    const both: IntentPlan = { signers: [carol.principalId], inputs: plans.flatMap(p => p.inputs!), outputs: plans.flatMap(p => p.outputs!) }
    expect(s.l.outcome({ ...both, outputs: [both.outputs![0]!, credit(carol.principalId, s.amount(30n))] })).toBe('predicate:rejected(1103)')
    s.l.apply(both)
    expect(s.balances()).toEqual([100n, 0n, 0n])
  })
  it('does not take another object for a hold', () => {
    const { l, ku } = world()
    const [coin] = l.apply(payOut({ from: alice.principalId, to: bob.principalId, resourceId: ku.resourceId, amount: 1n })) as [VersionedObject]
    expect(readHold(coin)).toBeNull()
  })
})

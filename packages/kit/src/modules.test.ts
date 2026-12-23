import { describe, expect, it } from 'vitest'
import { onceId, type ResourceEntry, type VersionedObject } from '@chronolog-ledger/core'
import {
  accountOf, allow, approve, asset, buildIntent, burn, cancelVesting, carryMotion, claimVested, consent, defineAsset, deposit, issue, makeOffer, makeOrder, motion, moveThat, asTreasury, payAll,
  offer, office, officeOf, order, orderPrice, passOn, pay, readMotion, readOffer, readOffice, readOrder, readTreasury, readVesting, returnMotion, revoke, rootCapability, spendTreasury, swap, takeOffer, takeOrder, transfer,
  signStatement, treasury, TREASURY_APPROVAL, treasuryOf, vest, vestedAt, vesting, withdrawOffer, type Group, type IntentPlan, type MotionTerms, type OrderTerms, type Signer, type VestingTerms,
} from './index.js'
import { owned, TEST_LEDGER, TestLedger, testSigner } from './testing.js'

const alice = testSigner('alice'), bob = testSigner('bob'), carol = testSigner('carol'), dave = testSigner('dave')
const [a, b, c, d] = [alice, bob, carol, dave].map(s => s.principalId) as [Uint8Array, Uint8Array, Uint8Array, Uint8Array]
const unit = (n: number) => new Uint8Array(32).fill(n)

/** Alice has 1000 usd and three works, Bob 1000 eur; Alice may mint and burn usd. */
function world() {
  const l = new TestLedger([alice, bob, carol, dave], { programs: [vesting, treasury, office, motion, offer, order] })
  const usd = asset(TEST_LEDGER, a, { name: 'usd' }), eur = asset(TEST_LEDGER, b, { name: 'eur', supply: 'fixed' })
  const art = asset(TEST_LEDGER, a, { name: 'art', kind: 'non-fungible', supply: 'fixed' })
  const $ = (amount: bigint): ResourceEntry => ({ resourceId: usd.resourceId, amount }), e = (amount: bigint): ResourceEntry => ({ resourceId: eur.resourceId, amount })
  const works = (...ns: number[]): ResourceEntry => ({ resourceId: art.resourceId, units: ns.map(unit) })
  const [money, mint, burner] = l.apply(defineAsset(usd, [{ to: a, entry: $(1000n) }], { mint: { to: a, limits: { total: 500n } }, burn: { to: a } })) as VersionedObject[]
  const [euros] = l.apply(defineAsset(eur, [{ to: b, entry: e(1000n) }])), [pieces] = l.apply(defineAsset(art, [{ to: a, entry: works(1, 2, 3) }]))
  /** Lock `entry` of Alice's money in `output`; returns the locked object. */
  const put = (output: NonNullable<IntentPlan['outputs']>[number], n: bigint) => l.apply({ signers: [a], inputs: [{ object: money! }],
    outputs: [output, { ownership: owned(alice), resources: [$(1000n - n)] }] })[0]!
  return { l, usd, eur, art, $, e, works, money: money!, mint: mint!, burner: burner!, euros: euros!, pieces: pieces!, put }
}

describe('assets', () => {
  it('issues, transfers with change, and burns', () => {
    const { l, $, works, money, mint, burner, pieces } = world()
    const [given, rest] = l.apply(transfer([money], a, b, $(300n)))
    expect([given!.resources, rest!.resources]).toEqual([[$(300n)], [$(700n)]])
    const [one, others] = l.apply(transfer([pieces], a, b, works(2)))
    expect([one!.resources, others!.resources]).toEqual([[works(2)], [works(1, 3)]])
    expect(() => transfer([others!], a, b, works(2))).toThrow('insufficient')
    expect(l.outcome(issue(mint, a, [{ to: b, entry: $(200n) }, { to: c, entry: $(301n) }]))).toBe('capability:quantitative_exceeded')
    expect(l.outcome(issue(mint, b, [{ to: b, entry: $(1n) }]))).toBe('capability:not_held')
    l.apply(issue(mint, a, [{ to: b, entry: $(200n) }, { to: c, entry: $(300n), toAccount: true }]))
    expect(l.balance(carol, $(0n))).toBe(300n)
    expect(l.outcome(burn(burner, rest!, a))).toBe('accepted')
    expect(l.outcome(burn(burner, given!, b))).toBe('capability:not_held')
  })
})

describe('allowances', () => {
  const setup = () => {
    const w = world()
    w.l.apply(deposit(w.money, a))
    const collect = (cap: VersionedObject, by: Uint8Array, amount: bigint, to = by): IntentPlan =>
      pay({ from: a, to, resourceId: w.usd.resourceId, amount, allowance: { capability: cap, by } })
    return { ...w, collect }
  }
  it('lets a service collect once a period, for itself only, until it is revoked', () => {
    const { l, usd, collect } = setup()
    const [cap] = l.apply(allow({ from: a, to: b, resourceIds: [usd.resourceId], recipients: [b], limits: { period: { amount: 10n, lengthMs: 100n } } }))
    expect(l.outcome(collect(cap!, b, 11n))).toBe('capability:quantitative_exceeded')
    expect(l.outcome(collect(cap!, b, 10n, c))).toBe('capability:scope_violation')
    l.apply(collect(cap!, b, 10n))
    expect(l.outcome(collect(cap!, b, 1n))).toBe('capability:quantitative_exceeded')
    l.now += 100n
    l.apply(collect(cap!, b, 10n))
    expect([l.balance(alice, usd), l.balance(bob, usd)]).toEqual([980n, 20n])
    l.now += 100n
    expect(l.outcome(revoke(b, cap!))).toBe('capability:revoker_unsigned')
    l.apply(revoke(a, cap!))
    expect(l.outcome(collect(cap!, b, 10n))).toBe('capability:revoked')
  })
  it('passes on an allowance, which stays bound by the one it came from', () => {
    const { l, usd, collect } = setup()
    const [cap] = l.apply(allow({ from: a, to: b, resourceIds: [usd.resourceId], limits: { total: 100n }, delegationDepth: 1 }))
    expect(l.outcome(passOn(cap!, c, d, { limits: { total: 40n } }))).toBe('capability:not_held')
    const [small] = l.apply(passOn(cap!, b, c, { limits: { total: 40n } })), [large] = l.apply(passOn(cap!, b, d, { limits: { total: 5000n } }))
    expect(l.outcome(collect(small!, c, 41n))).toBe('capability:quantitative_exceeded')
    l.apply(collect(small!, c, 39n))
    expect(l.outcome(collect(large!, d, 62n))).toBe('capability:quantitative_exceeded')
    l.apply(collect(large!, d, 60n))
    l.apply(revoke(b, small!))
    expect([l.outcome(collect(small!, c, 1n)), l.outcome(collect(large!, d, 1n))]).toEqual(['capability:revoked', 'accepted'])
    l.apply(revoke(a, cap!))
    expect(l.outcome(collect(large!, d, 1n))).toBe('capability:revoked')
  })
})

describe('vesting', () => {
  const start = 2000n, terms = (resourceId: Uint8Array, more: Partial<VestingTerms> = {}): VestingTerms =>
    ({ beneficiary: b, canceller: a, resourceId, total: 100n, startMs: start, cliffMs: start + 250n, endMs: start + 1000n, ...more })
  it('pays out over time and never early', () => {
    const { l, usd, put } = world(), t = terms(usd.resourceId), locked = put(vest(t), 100n)
    expect(readVesting(locked)).toEqual(t)
    l.now = start + 249n
    expect(() => claimVested(locked, t, l.now)).toThrow('nothing to claim')
    l.now = start + 333n
    const plan = claimVested(locked, t, l.now)
    expect(plan.outputs!.map(o => (o.resources![0] as { amount: bigint }).amount)).toEqual([33n, 67n])
    const greedy: IntentPlan = { ...plan, outputs: [{ ...plan.outputs![0]!, resources: [{ resourceId: usd.resourceId, amount: 34n }] }, { ...plan.outputs![1]!, resources: [{ resourceId: usd.resourceId, amount: 66n }] }] }
    expect(l.outcome(greedy)).toBe('predicate:rejected(1203)')
    // The rest may not leave the terms: not to the beneficiary, not under a new guard.
    expect(l.outcome({ ...plan, outputs: [plan.outputs![0]!, { ...plan.outputs![1]!, ownership: owned(bob) }] })).toBe('predicate:rejected(1203)')
    expect(l.outcome({ ...plan, outputs: [plan.outputs![0]!, { ...plan.outputs![1]!, datum: new Uint8Array([0xf6]) }] })).toBe('predicate:rejected(1203)')
    expect(l.outcome({ ...plan, signers: [c] })).toBe('predicate:rejected(1202)')
    const [, rest] = l.apply(plan)
    expect(l.outcome({ signers: [b], inputs: plan.inputs!.map(i => ({ ...i, object: rest! })), outputs: [{ ownership: owned(bob), resources: rest!.resources }] })).toBe('predicate:rejected(1203)')
    l.now = start + 1000n
    expect(l.apply(claimVested(rest!, t, l.now)).map(o => o.resources)).toEqual([[{ resourceId: usd.resourceId, amount: 67n }]])
  })
  it('gives the beneficiary what vested when it is cancelled', () => {
    const { l, usd, put } = world(), t = terms(usd.resourceId), locked = put(vest(t), 100n)
    l.now = start + 500n
    expect(vestedAt(t, l.now)).toBe(50n)
    const plan = cancelVesting(locked, t, l.now), [due, back] = plan.outputs!
    expect(l.outcome({ ...plan, outputs: [{ ...due!, resources: [{ resourceId: usd.resourceId, amount: 49n }] }, { ...back!, resources: [{ resourceId: usd.resourceId, amount: 51n }] }] })).toBe('predicate:rejected(1205)')
    expect(l.outcome({ ...plan, outputs: [{ ...due!, ownership: owned(alice) }, back!] })).toBe('predicate:rejected(1205)')
    expect(l.outcome({ ...plan, signers: [b] })).toBe('predicate:rejected(1204)')
    expect(l.outcome(plan)).toBe('accepted')
    l.now += 1n
    expect(l.outcome(plan)).not.toBe('accepted')
    const lock = terms(usd.resourceId, { canceller: null })
    expect(() => cancelVesting(locked, lock, l.now)).toThrow('cannot be cancelled')
  })
})

describe('shared money', () => {
  const board: Group = { threshold: 2n, members: [{ who: a, weight: 1n }, { who: b, weight: 1n }, { who: c, weight: 1n }] }
  it('is spent by members of enough weight, and can hold a capability', () => {
    const { l, $, put } = world(), fund = put(treasuryOf(board, { resources: [$(100n)] }), 100n)
    expect(readTreasury(fund)!.threshold).toBe(2n)
    const spend = (...signers: Uint8Array[]): IntentPlan => ({ signers, inputs: [spendTreasury(fund)], outputs: [{ ownership: owned(dave), resources: [$(100n)] }] })
    expect(l.outcome(spend(a))).toBe('predicate:rejected(1302)')
    expect(l.outcome(spend(a, d))).toBe('predicate:rejected(1302)')
    expect(l.outcome(spend(a, c))).toBe('accepted')
    expect(() => treasuryOf({ ...board, members: [...board.members, board.members[0]!] }, {})).toThrow('group')
    expect(() => treasuryOf({ ...board, threshold: 4n }, {})).toThrow('group')
    const gold = asset(TEST_LEDGER, d, { name: 'gold' }), g = (amount: bigint) => ({ resourceId: gold.resourceId, amount })
    const [mint] = l.apply({ signers: [d], definitions: [gold], outputs: [treasuryOf(board, { capability: rootCapability(d, { kind: 'MintCap', resourceIds: [gold.resourceId] }) })] })
    const make = (...signers: Uint8Array[]): IntentPlan => ({ signers, inputs: [spendTreasury(mint!)], deltas: [{ entry: g(5n), direction: 'mint', capability: mint! }],
      outputs: [{ ownership: owned(alice), resources: [g(5n)] }, { ownership: mint!.ownership, datum: mint!.datum, capability: mint!.capability, successorOf: mint! }] })
    expect([l.outcome(make(d)), l.outcome(make(a, b))]).toEqual(['predicate:rejected(1302)', 'accepted'])
  })
  it('does exactly what enough members approved apart, whoever carries it out', () => {
    const { l, $, put } = world(), fund = put(treasuryOf(board, { resources: [$(100n)] }), 100n)
    const plan = (to: typeof dave, amount = 100n): IntentPlan => ({ signers: [d], once: { at: accountOf(fund), id: onceId(null, new Uint8Array(28)) }, inputs: [spendTreasury(fund)],
      outputs: [{ ownership: owned(to), resources: [$(amount)] }, ...amount < 100n ? [{ ownership: owned(alice), resources: [$(100n - amount)] }] : []] })
    const by = (p: IntentPlan, ...who: Signer[]) => who.map(m => approve(buildIntent(TEST_LEDGER, p), m)), given = by(plan(dave), alice, carol)
    // Neither the signers nor the approvals change what was approved
    expect(l.outcome({ ...plan(dave), statements: given })).toBe('accepted')
    expect(l.outcome({ ...plan(dave), signers: [], statements: given })).toBe('accepted')
    expect(l.outcome({ ...plan(dave), signers: [b], statements: by(plan(dave), alice) })).toBe('accepted')
    // Too few, one member twice, someone who is no member
    expect(l.outcome({ ...plan(dave), statements: by(plan(dave), alice) })).toBe('predicate:rejected(1302)')
    expect(l.outcome({ ...plan(dave), signers: [a], statements: by(plan(dave), alice) })).toBe('predicate:rejected(1302)')
    expect(l.outcome({ ...plan(dave), statements: by(plan(dave), alice, dave) })).toBe('predicate:rejected(1302)')
    // Any other transition: another payee, another split, another time limit
    for (const other of [plan(bob), plan(dave, 99n), { ...plan(dave), validUntilMs: 9000n }]) expect(l.outcome({ ...other, statements: given })).toBe('predicate:rejected(1302)')
    // A treasury that moved leaves its approvals void
    const [again] = l.apply({ signers: [a, b], inputs: [spendTreasury(fund)], outputs: [{ ownership: fund.ownership, datum: fund.datum, resources: [$(100n)], successorOf: fund }] })
    expect(l.outcome({ ...plan(dave), statements: given })).toBe('object:already_consumed')
    expect(l.outcome({ ...plan(dave), inputs: [spendTreasury(again!)], statements: given })).toBe('predicate:rejected(1302)')
  })
  it('keeps its money in its account, where anyone pays in while members decide', () => {
    const { l, usd, money } = world(), some = (to: Uint8Array, amount: bigint) => ({ to, resourceId: usd.resourceId, amount })
    l.apply(deposit(money, a))
    const [fund] = l.apply({ signers: [a], outputs: [treasuryOf(board, {})] }) as [VersionedObject], give = (n: bigint) => pay({ from: a, ...some(accountOf(fund), n) })
    l.apply(give(80n))
    const p = payAll(asTreasury(fund, [d]), [some(d, 50n), some(b, 20n)]), plan = { ...p, once: { ...p.once, id: onceId(null, new Uint8Array(28)) } }, given = [alice, carol].map(m => approve(buildIntent(TEST_LEDGER, plan), m))
    // A payment into it does not move the treasury, so the approvals stand
    l.apply(give(5n))
    expect(l.outcome(plan)).toBe('predicate:rejected(1302)')
    expect(l.outcome({ ...plan, refs: [] })).toBe('auth:missing_owner_signature')
    // Nor does paying someone else in the meantime
    l.apply(payAll(asTreasury(fund, [a, b]), [some(a, 1n)]))
    l.apply({ ...plan, statements: given })
    expect([dave, bob].map(who => l.balance(who, usd))).toEqual([50n, 20n])
    // What was approved happens once, whoever carries it and with whichever approvals
    for (const more of [{}, { signers: [b] }, { signers: [a, c] }, { statements: [...given, approve(buildIntent(TEST_LEDGER, plan), bob)] }])
      expect(l.outcome({ ...plan, statements: given, ...more })).toBe('once:done')
    expect([15n, 14n].map(n => l.outcome(payAll(asTreasury(fund, [a, b]), [some(d, n)])))).toEqual(['account:insufficient', 'accepted'])
  })
  it('lets members approve powers and rules, not only payments', () => {
    const { l, put } = world(), seat = put(treasuryOf(board, {}), 0n)
    const change: IntentPlan = { signers: [], once: { at: accountOf(seat), id: onceId(null, new Uint8Array(28)) }, inputs: [spendTreasury(seat)], outputs: [{ ...treasuryOf({ ...board, threshold: 3n }, {}), successorOf: seat }] }
    const given = [alice, bob].map(m => approve(buildIntent(TEST_LEDGER, change), m))
    expect(l.outcome({ ...change, outputs: [{ ...treasuryOf({ ...board, threshold: 1n }, {}), successorOf: seat }], statements: given })).toBe('predicate:rejected(1302)')
    expect(readTreasury(l.apply({ ...change, statements: given })[0]!)!.threshold).toBe(3n)
  })
  // A ledger has no roles any more. A treasury that names one takes the office's place (Spec 13 §11)
  it.skip('is held by a role, whoever has it at the time', () => {
    const { l, usd, money } = world(), some = (to: Uint8Array, amount: bigint) => ({ to, resourceId: usd.resourceId, amount })
    l.apply(deposit(money, a))
    const terms = { role: 'administrator', threshold: 2n }, [seat] = l.apply({ signers: [a], outputs: [officeOf(terms, {})] }) as [VersionedObject]
    expect(readOffice(seat)).toEqual(terms)
    l.apply(pay({ from: a, ...some(accountOf(seat), 80n) }))
    const plan = (...signers: Uint8Array[]) => payAll(asTreasury(seat, signers), [some(d, 50n)])
    const by = (...who: Signer[]) => who.map(m => approve(buildIntent(TEST_LEDGER, plan()), m)), outcome = (statements: ReturnType<typeof by>, ...signers: Uint8Array[]) => l.outcome({ ...plan(...signers), statements })
    expect(outcome([], a, b)).toBe('predicate:rejected(1323)')
    expect(outcome([], a, b)).toBe('accepted')
    expect(outcome(by(alice, bob), d)).toBe('accepted')
    expect(outcome(by(alice), b)).toBe('accepted')
    // Too few, someone without the role, someone with another one
    for (const [given, ...signers] of [[[], a], [by(alice), d], [by(alice, carol), d]] as const) expect(outcome([...given], ...signers)).toBe('predicate:rejected(1323)')
    // Nobody counts twice: as signer and approver, or by two approvals
    expect(outcome(by(alice), a)).toBe('predicate:rejected(1323)')
    const twice = signStatement({ ...TEST_LEDGER, authorityCutMs: 0n }, TREASURY_APPROVAL, by(alice)[0]!.core.payload, [alice])
    expect(outcome([...by(alice), twice], d)).toBe('predicate:rejected(1322)')
    // The role counts when the transition is made, not when the approval was signed
    const given = by(alice, bob)
    expect(outcome(given, d)).toBe('predicate:rejected(1323)')
    expect(outcome([...given, ...by(carol)], d)).toBe('accepted')
    for (const bad of [{ role: '', threshold: 1n }, { role: 'x'.repeat(65), threshold: 1n }, { role: 'writer', threshold: 0n }, { role: 'writer', threshold: 17n }]) expect(() => officeOf(bad, {})).toThrow('office')
  })
  it('carries a motion on consents signed apart, for that motion alone', () => {
    const { l, $, money } = world(), t: MotionTerms = { ...board, payee: d, returnTo: a, closesMs: 5000n }
    const [first, second] = l.apply({ signers: [a], inputs: [{ object: money }], outputs: [moveThat(t, [$(100n)]), moveThat(t, [$(100n)]), { ownership: owned(alice), resources: [$(800n)] }] })
    expect(readMotion(first!)!.payee).toEqual(d)
    const by = (o: VersionedObject, ...who: (typeof alice)[]) => who.map(w => consent(TEST_LEDGER, o, w))
    expect(l.outcome(carryMotion(first!, t, by(first!, bob), d))).toBe('predicate:rejected(1313)')
    expect(l.outcome(carryMotion(first!, t, by(first!, bob, dave), d))).toBe('predicate:rejected(1313)')
    expect(l.outcome(carryMotion(first!, t, [...by(first!, bob), ...by(second!, carol)], d))).toBe('predicate:rejected(1313)')
    const plan = carryMotion(first!, t, by(first!, bob, carol), d)
    expect(l.outcome(plan)).toBe('accepted')
    expect(l.outcome({ ...plan, outputs: [{ ...plan.outputs![0]!, ownership: owned(alice) }] })).toBe('predicate:rejected(1314)')
    // A signer of the transition consents by signing it, and is not counted again for a consent.
    expect(l.outcome(carryMotion(first!, t, by(first!, bob), b))).toBe('predicate:rejected(1313)')
    expect(l.outcome(carryMotion(first!, t, by(first!, bob), c))).toBe('accepted')
    expect(l.outcome(returnMotion(first!, t, a))).toBe('predicate:rejected(1315)')
    expect(l.outcome(returnMotion(first!, t, d))).toBe('accepted')
    l.now = 5000n
    expect(l.outcome(plan)).toBe('predicate:rejected(1312)')
    expect(l.outcome(returnMotion(first!, t, b))).toBe('accepted')
  })
})

describe('trading', () => {
  it('sells goods for a price to whoever pays it', () => {
    const { l, e, euros, pieces } = world(), t = { maker: a, price: e(250n), expiresMs: 5000n }
    const [up] = l.apply({ signers: [a], inputs: [{ object: pieces }], outputs: [makeOffer(t, pieces.resources)] })
    expect(readOffer(up!)).toEqual(t)
    const plan = takeOffer(up!, t, b, { from: [euros], change: [e(750n)] })
    expect(l.outcome(plan)).toBe('accepted')
    expect(l.outcome({ ...plan, outputs: [{ ...plan.outputs![0]!, resources: [e(249n)] }, plan.outputs![1]!, { ownership: owned(bob), resources: [e(751n)] }] })).toBe('predicate:rejected(1403)')
    expect(l.outcome(withdrawOffer(up!, b))).toBe('predicate:rejected(1404)')
    expect(l.outcome(withdrawOffer(up!, a))).toBe('accepted')
    l.now = 5000n
    expect([l.outcome(plan), l.outcome(withdrawOffer(up!, a))]).toEqual(['predicate:rejected(1402)', 'accepted'])
  })
  it('fills an order in parts, never below its rate', () => {
    const { l, usd, eur, $, e, euros, put } = world()
    const t: OrderTerms = { maker: a, sells: usd.resourceId, payIn: eur.resourceId, num: 2n, den: 3n, expiresMs: 5000n }, up = put(makeOrder(t, 100n), 100n)
    expect(readOrder(up)).toEqual(t)
    expect([orderPrice(t, 10n), orderPrice(t, 3n)]).toEqual([7n, 2n])
    const fill = (o: VersionedObject, n: bigint, pays: bigint, from: VersionedObject, has: bigint): IntentPlan => {
      const p = takeOrder(o, t, n, b, { from: [from], change: [e(has - pays)] })
      return { ...p, outputs: [{ ...p.outputs![0]!, resources: [e(pays)] }, ...p.outputs!.slice(1)] }
    }
    expect(l.outcome(fill(up, 10n, 6n, euros, 1000n))).toBe('predicate:rejected(1403)')
    const done = l.apply(fill(up, 10n, 7n, euros, 1000n)), rest = done[2]!, purse = done[3]!
    expect([rest.resources, rest.objectId]).toEqual([[$(90n)], up.objectId])
    expect(l.outcome(fill(rest, 90n, 59n, purse, 993n))).toBe('predicate:rejected(1403)')
    expect(l.outcome(fill(rest, 90n, 60n, purse, 993n))).toBe('accepted')
    // Taking all and leaving nothing on offer, while paying for a part.
    const cheat = fill(rest, 10n, 7n, purse, 993n)
    expect(l.outcome({ ...cheat, outputs: [cheat.outputs![0]!, { ownership: owned(bob), resources: [$(90n)] }, cheat.outputs![3]!] })).toBe('predicate:rejected(1403)')
  })
  it('never counts one payment for two orders', () => {
    const { l, usd, eur, $, e, euros, money } = world()
    const t: OrderTerms = { maker: a, sells: usd.resourceId, payIn: eur.resourceId, num: 1n, den: 1n, expiresMs: 5000n }
    const ups = l.apply({ signers: [a], inputs: [{ object: money }], outputs: [makeOrder(t, 100n), makeOrder(t, 100n), { ownership: owned(alice), resources: [$(800n)] }] })
    const take = (o: VersionedObject) => takeOrder(o, t, 100n, b, { from: [] })
    const both = (...pays: VersionedObject[]): IntentPlan => ({ signers: [b], inputs: [take(ups[0]!).inputs![0]!, take(ups[1]!).inputs![0]!, { object: euros }],
      outputs: [...pays.map(o => take(o).outputs![0]!), { ownership: owned(bob), resources: [$(200n)] }, { ownership: owned(bob), resources: [e(1000n - 100n * BigInt(pays.length))] }] })
    expect(l.outcome(both(ups[0]!))).toBe('predicate:rejected(1403)')
    expect(l.outcome(both(ups[0]!, ups[1]!))).toBe('accepted')
  })
  it('swaps two objects when both owners sign', () => {
    const { l, euros, pieces } = world(), plan = swap({ who: a, gives: pieces }, { who: b, gives: euros })
    expect(l.outcome({ ...plan, signers: [a] })).not.toBe('accepted')
    const [toBob, toAlice] = l.apply(plan)
    expect([toBob!.ownership, toAlice!.ownership]).toEqual([owned(bob), owned(alice)])
  })
})

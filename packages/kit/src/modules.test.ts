import { describe, expect, it } from 'vitest'
import { freshObjectId, genesisId, onceId, toHex, type VersionedObject } from '@chronolog-ledger/core'
import {
  accountOf, approve, asset, asTreasury, buildIntent, burn, cancelVesting, changeMembers, claimVested, consent, countApprovals, carryMotion, defineAsset, genesisTreasury, issue, MAX_TRIES, motion, moveThat, passOn, pay, payAll, readMotion, readTreasury, readVesting,
  returnMotion, revoke, rootCapability, spendTreasury, treasury, treasuryOf, vest, vestedAt, vesting, type Approval, type Group, type IntentPlan, type MotionTerms, type NewOutput, type Signer, type VestingTerms,
} from './index.js'
import { wire } from './codec.js'
import { draft, TEST_LEDGER, TestLedger, testSigner } from './testing.js'

const alice = testSigner('alice'), bob = testSigner('bob'), carol = testSigner('carol'), dave = testSigner('dave')
const [a, b, c, d] = [alice, bob, carol, dave].map(s => s.principalId) as [Uint8Array, Uint8Array, Uint8Array, Uint8Array]
const unit = (n: number) => new Uint8Array(32).fill(n)

/** Alice has 1000 usd. */
function world() {
  const l = new TestLedger([alice, bob, carol, dave], { programs: [vesting, treasury, motion] }), usd = asset(TEST_LEDGER, a, { name: 'usd' })
  l.apply(defineAsset(usd, [{ to: a, amount: 1000n }]))
  const some = (to: Uint8Array, amount: bigint) => ({ to, resourceId: usd.resourceId, amount })
  /** An object, with so much of Alice's money in its account. */
  const put = (output: NewOutput, n = 0n) => l.apply({ signers: [a], outputs: [output], ...n && { takes: [{ from: { owner: a, resourceId: usd.resourceId }, amount: n, to: { output: 0 } }] } })[0]!
  return { l, usd, some, put, $: (amount: bigint) => ({ resourceId: usd.resourceId, amount }), has: (o: VersionedObject) => l.balance({ ...alice, principalId: accountOf(o) }, usd) }
}

describe('vesting', () => {
  const start = 2000n, terms = (resourceId: Uint8Array, more: Partial<VestingTerms> = {}): VestingTerms =>
    ({ beneficiary: b, canceller: a, resourceId, total: 100n, startMs: start, cliffMs: start + 250n, endMs: start + 1000n, ...more })
  const instead = (p: IntentPlan, i: number, more: object): IntentPlan => ({ ...p, takes: p.takes!.map((t, j) => j === i ? { ...t, ...more } : t) })
  it('pays out over time and never early', () => {
    const { l, usd, has, some } = world(), t = terms(usd.resourceId), [locked] = l.apply(vest(a, t)) as [VersionedObject]
    expect([readVesting(locked), has(locked)]).toEqual([t, 100n])
    l.now = start + 249n
    expect(() => claimVested(locked, t, 100n, l.now)).toThrow('nothing to claim')
    l.now = start + 333n
    const plan = claimVested(locked, t, 100n, l.now)
    expect(plan.takes![0]!.amount).toBe(33n)
    expect([instead(plan, 0, { amount: 34n }), instead(plan, 0, { to: c }), { ...plan, signers: [c] }].map(p => l.outcome(p))).toEqual([1203, 1205, 1202].map(n => `predicate:rejected(${n})`))
    // The terms may not go while something has not vested, nor anybody else take what is there
    expect(l.outcome({ ...plan, refs: [], inputs: [{ object: locked, redeemer: plan.takes![0]!.redeemer! }] })).toBe('predicate:rejected(1203)')
    l.apply(plan)
    expect([has(locked), l.balance(bob, usd), l.outcome({ ...plan, once: {} })]).toEqual([67n, 33n, 'predicate:rejected(1203)'])
    // What somebody adds waits with the rest
    l.apply(pay({ from: a, ...some(accountOf(locked), 5n) }))
    l.now = start + 1000n
    l.apply(claimVested(locked, t, 72n, l.now))
    expect([l.balance(bob, usd), l.state.objects.has(toHex(locked.objectId))]).toEqual([105n, false])
  })
  it('gives the beneficiary what vested when it is cancelled', () => {
    const { l, usd } = world(), t = terms(usd.resourceId), [locked] = l.apply(vest(a, t)) as [VersionedObject]
    l.now = start + 500n
    expect(vestedAt(t, l.now)).toBe(50n)
    const plan = cancelVesting(locked, t, 100n, l.now)
    expect(plan.takes!.map(x => x.amount)).toEqual([50n, 50n])
    expect(l.outcome(instead(instead(plan, 0, { amount: 49n }), 1, { amount: 51n }))).toBe('predicate:rejected(1205)')
    expect(l.outcome(instead(plan, 0, { to: a }))).toBe('predicate:rejected(1205)')
    expect(l.outcome({ ...plan, takes: plan.takes!.slice(0, 1) })).toBe('predicate:rejected(1206)')
    expect(l.outcome({ ...plan, inputs: [], refs: [locked] })).toBe('predicate:rejected(1206)')
    expect(l.outcome({ ...plan, signers: [b] })).toBe('predicate:rejected(1204)')
    expect(l.outcome(plan)).toBe('accepted')
    l.now += 1n
    expect(l.outcome(plan)).not.toBe('accepted')
    expect(() => cancelVesting(locked, terms(usd.resourceId, { canceller: null }), 100n, l.now)).toThrow('cannot be cancelled')
  })
})

describe('shared money', () => {
  const board: Group = { threshold: 2n, members: [{ who: a, weight: 1n }, { who: b, weight: 1n }, { who: c, weight: 1n }] }
  it('is spent by members of enough weight, and can hold a capability', () => {
    const { l, some, put } = world(), fund = put(treasuryOf(board), 100n), spend = (...signers: Uint8Array[]) => payAll(asTreasury(fund, signers), [some(d, 100n)])
    expect(readTreasury(fund)!.threshold).toBe(2n)
    expect([spend(a), spend(a, d), spend(a, c)].map(p => l.outcome(p))).toEqual(['predicate:rejected(1302)', 'predicate:rejected(1302)', 'accepted'])
    expect(() => treasuryOf({ ...board, members: [...board.members, board.members[0]!] })).toThrow('group')
    expect(() => treasuryOf({ ...board, threshold: 4n })).toThrow('group')
    const gold = asset(TEST_LEDGER, d, { name: 'gold' }), right = rootCapability(d, { kind: 'MintCap', resourceIds: [gold.resourceId] })
    const [mint] = l.apply({ signers: [d], definitions: [gold], outputs: [treasuryOf(board, { capability: right })] }) as [VersionedObject]
    const make = (...signers: Uint8Array[]): IntentPlan => ({ signers, inputs: [spendTreasury(mint)], takes: [{ from: { supply: gold.resourceId }, amount: 5n, to: a, mint }],
      outputs: [{ ownership: mint.ownership, datum: mint.datum, capability: mint.capability, successorOf: mint }] })
    expect([l.outcome(make(d)), l.outcome(make(a, b))]).toEqual(['predicate:rejected(1302)', 'accepted'])
  })
  it('is read with its members in any order, as a genesis may have to name them', () => {
    const { l, $, put } = world(), down = [...board.members].sort((x, y) => Buffer.compare(y.who, x.who)), t = { payee: d, returnTo: a, closesMs: 5000n }
    const datum = (g: Group, more = {}) => wire({ ...more, members: g.members.map(m => ({ weight: m.weight, who: m.who })), threshold: g.threshold })
    const treasuryAs = (g: Group) => ({ ...treasuryOf(board), datum: datum(g) }), motionAs = (g: Group) => ({ ...moveThat(a, { ...board, ...t }, [$(100n)]).outputs![0]!, datum: datum(g, t) })
    const unsorted = { ...board, members: down }, fund = put(treasuryAs(unsorted), 100n)
    expect(readTreasury(fund)).toEqual(unsorted)
    expect(readMotion(motionAs(unsorted) as never)).toEqual({ ...unsorted, ...t })
    const plan = changeMembers(fund, [a, c], board)
    expect([l.outcome(changeMembers(fund, [a], board)), l.outcome(plan)]).toEqual(['predicate:rejected(1302)', 'accepted'])
    const body = draft(TEST_LEDGER, { ...plan, signers: [d] })
    expect(countApprovals(body, readTreasury(fund)!, [carol, alice].map(m => ({ statement: approve(body, m), publicKey: m.publicKey }))).weight).toBe(2n)
    // What the module writes is sorted
    expect(readTreasury(l.apply(plan)[0]!)!.members).toEqual([...down].reverse())
    const [x, y] = down as [Group['members'][number], Group['members'][number]]
    for (const bad of [{ members: [x, y, x], threshold: 2n }, { members: [x, { ...y, weight: 0n }], threshold: 1n }, { members: [x, y], threshold: 3n }, { members: [x, y], threshold: 0n }, { members: [], threshold: 1n }]) {
      expect([readTreasury(treasuryAs(bad) as never), readMotion(motionAs(bad) as never)]).toEqual([null, null])
    }
  })
  it('does exactly what enough members approved apart, whoever carries it out', () => {
    const { l, some, put } = world(), fund = put(treasuryOf(board), 100n), plan = (to: Uint8Array, amount = 100n): IntentPlan => { const p = payAll(asTreasury(fund, [d]), [some(to, amount)]); return { ...p, once: { ...p.once, id: onceId(null, new Uint8Array(28)) } } }
    const by = (p: IntentPlan, ...who: Signer[]) => who.map(m => approve(buildIntent(TEST_LEDGER, p), m)), given = by(plan(d), alice, carol)
    // Neither the signers nor the approvals change what was approved
    for (const good of [{ statements: given }, { signers: [], statements: given }, { signers: [b], statements: by(plan(d), alice) }]) expect(l.outcome({ ...plan(d), ...good })).toBe('accepted')
    // Too few, one member twice, someone who is no member
    for (const bad of [{ statements: by(plan(d), alice) }, { signers: [a], statements: by(plan(d), alice) }, { statements: by(plan(d), alice, dave) }]) expect(l.outcome({ ...plan(d), ...bad })).toBe('predicate:rejected(1302)')
    // Any other transition: another payee, another sum, another time limit
    for (const other of [plan(b), plan(d, 99n), { ...plan(d), validUntilMs: 9000n }]) expect(l.outcome({ ...other, statements: given })).toBe('predicate:rejected(1302)')
    // Once the members change, what was approved under the rules before is void
    const [again] = l.apply(changeMembers(fund, [a, b], board)) as [VersionedObject]
    expect([l.outcome({ ...plan(d), statements: given }), l.outcome({ ...plan(d), refs: [again], statements: given })]).toEqual(['object:not_found', 'predicate:rejected(1302)'])
  })
  it('keeps its money in its account, where anyone pays in while members decide', () => {
    const { l, usd, some } = world(), [fund] = l.apply({ signers: [a], outputs: [treasuryOf(board)] }) as [VersionedObject], give = (n: bigint) => pay({ from: a, ...some(accountOf(fund), n) })
    l.apply(give(80n))
    const p = payAll(asTreasury(fund, [d]), [some(d, 50n), some(b, 20n)]), plan = { ...p, once: { ...p.once, id: onceId(null, new Uint8Array(28)) } }, given = [alice, carol].map(m => approve(buildIntent(TEST_LEDGER, plan), m))
    // A payment into it does not move the treasury, so the approvals stand
    l.apply(give(5n))
    expect(l.outcome(plan)).toBe('predicate:rejected(1302)')
    expect(l.outcome({ ...plan, refs: [] })).toBe('row:not_signed')
    // Nor does paying someone else in the meantime
    l.apply(payAll(asTreasury(fund, [a, b]), [some(a, 1n)]))
    l.apply({ ...plan, statements: given })
    expect([dave, bob].map(who => l.balance(who, usd))).toEqual([50n, 20n])
    // What was approved happens once, whoever carries it and with whichever approvals
    for (const more of [{}, { signers: [b] }, { signers: [a, c] }, { statements: [...given, approve(buildIntent(TEST_LEDGER, plan), bob)] }])
      expect(l.outcome({ ...plan, statements: given, ...more })).toBe('once:done')
    expect([15n, 14n].map(n => l.outcome(payAll(asTreasury(fund, [a, b]), [some(d, n)])))).toEqual(['row:too_little', 'accepted'])
  })
  it('lets members approve powers and rules, not only payments', () => {
    const { l, put } = world(), seat = put(treasuryOf(board))
    const change: IntentPlan = { signers: [], once: { at: accountOf(seat), id: onceId(null, new Uint8Array(28)) }, inputs: [spendTreasury(seat)], outputs: [{ ...treasuryOf({ ...board, threshold: 3n }), successorOf: seat }] }
    const given = [alice, bob].map(m => approve(buildIntent(TEST_LEDGER, change), m))
    expect(l.outcome({ ...change, outputs: [{ ...treasuryOf({ ...board, threshold: 1n }), successorOf: seat }], statements: given })).toBe('predicate:rejected(1302)')
    expect(readTreasury(l.apply({ ...change, statements: given })[0]!)!.threshold).toBe(3n)
  })
  it('issues an asset that no single key made, and passes on narrow rights to make more', () => {
    const makers = genesisTreasury(TEST_LEDGER, 0), strangers = genesisTreasury(TEST_LEDGER, 1), cents = asset(TEST_LEDGER, makers.account, { name: 'cents' })
    const day = 86_400_000n, root = rootCapability(makers.account, { kind: 'MintCap', resourceIds: [cents.resourceId] }, { delegationDepth: 1 })
    const l = new TestLedger([alice, bob, carol, dave], { programs: [treasury], resources: [cents], objects: [makers.found(board, root), strangers.found(board)] })
    // The genesis' only objects, by their numbers, made by what the ledger's id alone says
    const made = genesisId(TEST_LEDGER.logId, TEST_LEDGER.domainId), objects = [...l.state.objects.keys()].map(id => l.state.objects.get(id)!)
    expect(objects.map(o => toHex(o.objectId)).sort()).toEqual([0, 1].map(i => toHex(freshObjectId(made, i))).sort())
    expect(objects.map(o => toHex(o.provenance.createdTxId))).toEqual([toHex(made), toHex(made)])
    const held = (account: Uint8Array) => l.state.objects.get([...l.state.objects.keys()].find(k => toHex(accountOf(l.state.objects.get(k)!)) === toHex(account))!)!
    const limits = { perTx: 50n, period: { lengthMs: day, amount: 80n } }
    const right = (from: VersionedObject, signers: Uint8Array[], more = {}) => passOn(from, asTreasury(from, signers), d, { limits, expiresAtMs: 10n * day, ...more })
    // Too few members; enough of them, who may all have approved apart
    expect(l.outcome(right(held(makers.account), [a]))).toBe('predicate:rejected(1302)')
    const bare = right(held(makers.account), []), plan = { ...bare, once: { ...bare.once, id: onceId(null, new Uint8Array(28)) } }
    const [mint] = l.apply({ ...plan, statements: [alice, carol].map(m => approve(buildIntent(TEST_LEDGER, plan), m)) }) as [VersionedObject]
    expect(held(makers.account)).toMatchObject({ version: 1n, capability: root })
    const make = (n: bigint, cap = mint) => issue({ asset: cents }, d, [{ to: b, amount: n }], cap)
    expect(l.outcome(make(51n))).toBe('capability:quantitative_exceeded')
    l.apply(make(50n))
    expect([31n, 30n].map(n => l.outcome(make(n)))).toEqual(['capability:quantitative_exceeded', 'accepted'])
    // Whoever has the right cannot pass it on or end it, and ends with it
    expect(l.outcome(passOn(mint, d, b))).toBe('capability:not_attenuated')
    expect(l.outcome(revoke(asTreasury(held(makers.account), [a]), mint))).toBe('predicate:rejected(1302)')
    expect(l.outcome({ ...make(1n), signers: [d] })).toBe('accepted')
    // One that takes its place ends it in the same transition
    const [next] = l.apply(right(held(makers.account), [a, b], { ends: [mint] })) as [VersionedObject]
    expect([l.outcome(make(1n)), l.outcome(make(1n, next))]).toEqual(['capability:revoked', 'accepted'])
    // Other members alone leave it valid
    const others = (ends: VersionedObject[] = []) => changeMembers(held(makers.account), [b, c], { threshold: 1n, members: [{ who: a, weight: 1n }] }, ends)
    const { state } = l
    l.apply(others())
    expect(l.outcome(make(1n, next))).toBe('accepted')
    l.state = state
    l.apply(others([next]))
    expect(l.outcome(make(1n, next))).toBe('capability:revoked')
    // Whoever has some may destroy it, and nobody else, whatever rights they have
    const end = (who: Uint8Array, amount: bigint) => burn({ asset: cents }, who, { amount })
    expect(l.outcome({ ...end(b, 20n), signers: [d] })).toBe('row:not_signed')
    l.apply(pay({ from: b, to: d, resourceId: cents.resourceId, amount: 30n }))
    l.apply(end(d, 20n))
    expect(l.balance(dave, cents)).toBe(10n)
    expect(l.state.supply.get(toHex(cents.resourceId))).toMatchObject({ totalMinted: 50n, totalBurned: 20n, circulating: 30n })
    // What time is over for is over
    l.now = 11n * day
    expect(l.outcome(make(1n, next))).toBe('capability:expired')
    expect(() => passOn(held(makers.account), asTreasury(held(strangers.account), [a, b]), d)).toThrow('not the holder')
  })
  it('changes its members and keeps what it holds, and counts only good approvals', () => {
    const { l, put } = world(), seat = put(treasuryOf(board)), bare = changeMembers(seat, [], { threshold: 1n, members: [{ who: d, weight: 1n }] }), change = { ...bare, once: { ...bare.once, id: onceId(null, new Uint8Array(28)) } }, body = buildIntent(TEST_LEDGER, change)
    const by = (m: Signer, of = body) => ({ statement: approve(of, m), publicKey: m.publicKey }), other = draft(TEST_LEDGER, changeMembers(seat, [], board))
    // Twice the same, a stranger's, one for something else, one that names another member
    const bad = [by(alice), by(dave), by(bob, other), { ...by(alice), publicKey: carol.publicKey }]
    expect(countApprovals(body, board, [by(alice), ...bad])).toMatchObject({ weight: 1n, approvals: [{ publicKey: alice.publicKey }] })
    // From anyone: what is no approval at all stops none of the others
    const { statement, publicKey } = by(alice), garbage = [{}, null, 7, { statement, publicKey: new Uint8Array(10) }, { statement: {}, publicKey }, { statement: { ...statement, core: { ...statement.core, logId: new Uint8Array(5) } }, publicKey },
      { statement: { ...statement, core: { ...statement.core, logId: unit(9) } }, publicKey }, { statement: { ...statement, signatures: [] }, publicKey }, { statement: { ...statement, signatures: [new Uint8Array(3)] }, publicKey }] as unknown as Approval[]
    expect(countApprovals(body, board, garbage)).toEqual({ weight: 0n, approvals: [] })
    // Copies in a member's name that are signed wrongly cost no more than a few checks
    const forged = { statement: { ...statement, signatures: [by(carol).statement.signatures[0]!] }, publicKey }
    expect(countApprovals(body, board, [...Array<Approval>(MAX_TRIES - 1).fill(forged), by(alice)]).weight).toBe(1n)
    expect(countApprovals(body, board, [...Array<Approval>(MAX_TRIES).fill(forged), by(alice)]).weight).toBe(0n)
    const { weight, approvals } = countApprovals(body, board, [...bad, ...garbage, by(carol)])
    expect(weight).toBe(2n)
    const [now] = l.apply({ ...change, statements: approvals.map(x => x.statement) }) as [VersionedObject]
    expect([toHex(accountOf(now)), readTreasury(now)!.members.length, l.outcome(changeMembers(now, [a, b], board)), l.outcome(changeMembers(now, [d], board))])
      .toEqual([toHex(accountOf(seat)), 1, 'predicate:rejected(1302)', 'accepted'])
  })
  it('carries a motion on consents signed apart, for that motion alone', () => {
    const { l, usd, $ } = world(), t: MotionTerms = { ...board, payee: d, returnTo: a, closesMs: 5000n }, sum = [$(100n)]
    const [first, second] = [0, 1].map(() => l.apply(moveThat(a, t, sum))[0]) as [VersionedObject, VersionedObject]
    expect(readMotion(first)!.payee).toEqual(d)
    const by = (o: VersionedObject, ...who: (typeof alice)[]) => who.map(w => consent(TEST_LEDGER, o, w))
    expect(l.outcome(carryMotion(first, t, sum, by(first, bob), d))).toBe('predicate:rejected(1313)')
    expect(l.outcome(carryMotion(first, t, sum, by(first, bob, dave), d))).toBe('predicate:rejected(1313)')
    expect(l.outcome(carryMotion(first, t, sum, [...by(first, bob), ...by(second, carol)], d))).toBe('predicate:rejected(1313)')
    const plan = carryMotion(first, t, sum, by(first, bob, carol), d)
    expect(l.outcome(plan)).toBe('accepted')
    expect(l.outcome({ ...plan, takes: [{ ...plan.takes![0]!, to: b }] })).toBe('predicate:rejected(1314)')
    // More than one payment, up to what is there, and what somebody adds later
    const { state } = l
    l.apply(carryMotion(first, t, [$(60n)], by(first, bob, carol), d))
    expect([41n, 40n].map(n => l.outcome(carryMotion(first, t, [$(n)], by(first, bob, carol), d)))).toEqual(['row:too_little', 'accepted'])
    expect(l.balance(dave, usd)).toBe(60n)
    l.state = state
    // A signer of the transition consents by signing it, and is not counted again for a consent.
    expect(l.outcome(carryMotion(first, t, sum, by(first, bob), b))).toBe('predicate:rejected(1313)')
    expect(l.outcome(carryMotion(first, t, sum, by(first, bob), c))).toBe('accepted')
    expect(l.outcome(returnMotion(first, t, sum, a))).toBe('predicate:rejected(1315)')
    expect(l.outcome(returnMotion(first, t, sum, d))).toBe('accepted')
    l.now = 5000n
    expect(l.outcome(plan)).toBe('predicate:rejected(1312)')
    expect(l.outcome(returnMotion(first, t, sum, b))).toBe('accepted')
  })
})

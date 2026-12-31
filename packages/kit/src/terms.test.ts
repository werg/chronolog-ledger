import { expect, it } from 'vitest'
import { aside, asksFor, capture, form, handBack, hold, Kept, lot, paidInto, sale, said, setAside, takeAcross, takeAside, TERMS_KEY, untilMs, type Aside, type Lot, type Price, type Terms } from './terms.js'
import { program, TestLedger, testSigner } from './testing.js'
import { fresh, tell } from '../../../conformance/ledger-fixtures.js'

const [alice, bob, carol] = ['alice', 'bob', 'carol'].map(testSigner) as [ReturnType<typeof testSigner>, ReturnType<typeof testSigner>, ReturnType<typeof testSigner>]
const A = alice.principalId, B = bob.principalId, C = carol.principalId, id = program('terms').id
const NOT_SO = 'no:3', NOT_YOURS = 'no:4', NOTHING = 'no:5', MALFORMED = 'no:2'
const DAY = 86_400_000n
const signs = (who: Uint8Array) => ({ taker: who, by: { signers: [who] } })

/** Alice has dollars, apples and nothing else; Bob a watch and dollars; Carol dollars. */
function world() {
  const l0 = new TestLedger([alice, bob, carol]), usd = l0.asset(alice, 'usd'), apples = l0.asset(alice, 'apples'), watch = l0.asset(bob, 'watch')
  const l = new TestLedger([alice, bob, carol], { assets: [usd, apples, watch], accounts: [
    { owner: A, resourceId: usd.resourceId, amount: 1_000n }, { owner: A, resourceId: apples.resourceId, amount: 100n },
    { owner: B, resourceId: usd.resourceId, amount: 1_000n }, { owner: B, resourceId: watch.resourceId, amount: 1n }, { owner: C, resourceId: usd.resourceId, amount: 1_000n }] })
  const has = (who: Uint8Array | Aside, what: { resourceId: Uint8Array }) => l.balance(who instanceof Uint8Array ? who : who.at, what)
  const put = (terms: Terms): Aside => {
    const a = aside(id, terms)
    l.apply(setAside(a, terms.owner))
    return a
  }
  return { l, usd: usd.resourceId, apples: apples.resourceId, watch: watch.resourceId, assets: { usd, apples, watch }, has, put }
}
const price = (of: Uint8Array, least: bigint, per: bigint | null = null, as: Price['as'] = null): Price => ({ of, least, per, as })

it('a shelf: anybody has apples for 5 a piece, and the rest stays the seller’s', () => {
  const w = world(), { l } = w, { usd, apples } = w.assets
  const shelf = w.put(said({ owner: A, of: w.apples, amount: 20n, price: price(w.usd, 5n, 1n) }))
  l.apply(takeAside(shelf, 3n, { to: B }))
  expect([w.has(B, apples), w.has(A, usd), w.has(shelf, apples)]).toEqual([3n, 1_015n, 17n])
  // Underpaid, more than there is, and somebody else who says they are the owner
  const short = takeAside(shelf, 3n, { to: B })
  expect(l.outcome({ ...short, gives: [{ ...short.gives![0]!, amount: 14n }] })).toBe('deal:underpaid')
  expect(l.outcome(takeAside(shelf, 18n, { to: B }))).toBe(NOT_SO)
  expect(l.outcome(takeAside(shelf, 17n, { taker: A, to: B, by: { signers: [B] } }))).toBe(NOT_YOURS)
  expect(Kept.decode(l.state.said(shelf.at, TERMS_KEY)!)).toMatchObject({ used: { all: 3n } })
  // What is left is the owner's to take, and then nothing is left of the account
  l.apply(takeAside(shelf, 17n, signs(A)))
  expect([w.has(A, apples), w.has(shelf, apples), l.state.said(shelf.at, TERMS_KEY)]).toEqual([97n, 0n, null])
  expect(l.outcome(takeAside(shelf, 1n, { to: B }))).toBe('program:other')
})
it('two standing offers that name nobody: whoever fits them together keeps what is over', () => {
  const w = world(), { l } = w, { usd, apples } = w.assets
  const sells = w.put(said({ owner: A, of: w.apples, amount: 10n, price: price(w.usd, 5n, 1n) }))
  const buys = w.put(said({ owner: B, of: w.usd, amount: 60n, price: price(w.apples, 1n, 6n) }))
  // Bob's offer pays Alice's price and keeps nothing; Carol fits them and has what is over of it
  const match = (over: bigint) => ({ signers: [C], asks: [asksFor(sells, 10n, { to: B }), asksFor(buys, 60n - over, { to: A, also: over ? [{ to: C, amount: over }] : [] })] })
  expect(l.outcome(match(11n))).toBe('deal:underpaid')
  l.apply(match(10n))
  expect([w.has(B, apples), w.has(A, usd), w.has(C, usd)]).toEqual([10n, 1_050n, 1_010n])
})
it('a loan against a pledge, made while the lender sleeps', () => {
  const w = world(), { l } = w, { usd, watch } = w.assets
  const due = 90n * DAY, redeem = form({ payer: true, price: price(w.usd, 110n), until: { kind: 'for', ms: due }, bound: true })
  const loan = w.put(said({ owner: A, of: w.usd, amount: 100n, price: price(w.watch, 1n, null, redeem) }))
  const pledge = paidInto(loan, 100n, B)
  // The account that is begun has to say just what the form says, and be for this offer
  const other = aside(id, { ...pledge.terms, price: price(w.usd, 90n) })
  expect(l.outcome(takeAside(loan, 100n, { ...signs(B), into: other }))).toBe(NOT_SO)
  const unnamed = aside(id, { ...pledge.terms, reference: null })
  expect(l.outcome(takeAside(loan, 100n, { ...signs(B), into: unnamed }))).toBe(NOT_SO)
  // What leaves the offer fills no account of the lender's that the same deal begins
  expect(l.outcome(takeAside(loan, 100n, { ...signs(B), into: pledge, to: pledge }))).toBe(NOT_SO)
  l.apply(takeAside(loan, 100n, { ...signs(B), into: pledge }))
  expect([w.has(B, usd), w.has(pledge, watch), w.has(B, watch)]).toEqual([1_100n, 1n, 0n])
  // The lender waits, and nobody but the borrower redeems it
  expect(l.outcome(takeAside(pledge, 1n, signs(A)))).toBe(NOT_SO)
  expect(l.outcome(takeAside(pledge, 1n, { ...signs(C), to: C }))).toBe(NOT_SO)
  const before = l.now
  l.now = before + due - 1n
  l.apply(takeAside(pledge, 1n, signs(B)))
  expect([w.has(B, watch), w.has(B, usd), w.has(A, usd)]).toEqual([1n, 990n, 1_010n])
})
it('a pledge that isn’t redeemed is the lender’s when its time is up', () => {
  const w = world(), { l } = w, { watch } = w.assets
  const redeem = form({ payer: true, price: price(w.usd, 110n), until: { kind: 'for', ms: 90n * DAY }, bound: true })
  const loan = w.put(said({ owner: A, of: w.usd, amount: 100n, price: price(w.watch, 1n, null, redeem) })), pledge = paidInto(loan, 100n, B)
  l.apply(takeAside(loan, 100n, { ...signs(B), into: pledge }))
  l.now += 90n * DAY
  expect(l.outcome(takeAside(pledge, 1n, signs(B)))).toBe(NOT_SO)
  l.apply(takeAside(pledge, 1n, signs(A)))
  expect(w.has(A, watch)).toBe(1n)
})
it('an agent’s purse: its holder pays with it, and its owner has the rest back at any time', () => {
  const w = world(), { l } = w, { usd } = w.assets
  const purse = w.put(said({ owner: A, of: w.usd, amount: 100n, takers: [B], period: { ms: DAY, amount: 40n } }))
  expect(l.outcome(takeAside(purse, 10n, { ...signs(C), to: C }))).toBe(NOT_SO)
  l.apply(takeAside(purse, 30n, { ...signs(B), to: C }))
  // No more than so much in a day, which is the agent's limit and not the owner's
  expect(l.outcome(takeAside(purse, 11n, { ...signs(B), to: C }))).toBe(NOT_SO)
  l.now += DAY
  l.apply(takeAside(purse, 40n, { ...signs(B), to: C }))
  l.apply(takeAside(purse, 30n, signs(A)))
  expect([w.has(C, usd), w.has(A, usd), w.has(purse, usd)]).toEqual([1_070n, 930n, 0n])
})
it('a rental deposit goes to the landlord alone, on the word of who says how much', () => {
  const w = world(), { l } = w, { usd } = w.assets
  l.now = 1_000n
  const deposit = w.put(said({ owner: B, of: w.usd, amount: 300n, takers: [C], to: A, bound: true, until: { kind: 'at', ms: l.now + 60n * DAY } }))
  expect(l.outcome(takeAside(deposit, 300n, signs(B)))).toBe(NOT_SO)
  expect(l.outcome(takeAside(deposit, 50n, { ...signs(C), to: C }))).toBe(NOT_SO)
  l.apply(takeAside(deposit, 50n, signs(C)))
  l.now += 60n * DAY
  expect(l.outcome(takeAside(deposit, 1n, signs(C)))).toBe(NOT_SO)
  l.apply(takeAside(deposit, 250n, signs(B)))
  expect([w.has(A, usd), w.has(B, usd)]).toEqual([1_050n, 950n])
})
it('a fare is the driver’s already, and may only go back to the rider for three days', () => {
  const w = world(), { l } = w, { usd } = w.assets
  l.now = 1_000n
  const terms = said({ owner: B, of: w.usd, amount: 30n, takers: [C], to: A, bound: true, until: { kind: 'at', ms: l.now + 3n * DAY } })
  const fare = aside(id, terms)
  l.apply(setAside(fare, A))
  expect(w.has(A, usd)).toBe(970n)
  // Back to the rider it is no price of anything
  const back = takeAside(fare, 10n, signs(C))
  expect(l.outcome({ ...back, gives: [{ from: { owner: B, resourceId: w.watch }, amount: 1n, to: A }], wants: [{ by: A, of: w.usd, amount: 10n }] })).toBe('deal:underpaid')
  l.apply(back)
  l.now += 3n * DAY
  expect(l.outcome(takeAside(fare, 1n, signs(C)))).toBe(NOT_SO)
  l.apply(takeAside(fare, 20n, signs(B)))
  expect([w.has(A, usd), w.has(B, usd)]).toEqual([980n, 1_020n])
})
it('an auction: the house pays the painting with a bid, and the other bids are their bidders’ again', () => {
  const w = world(), { l } = w, { usd, apples: painting } = w.assets
  const painted = w.put(said({ owner: A, of: w.apples, amount: 1n, takers: [C], price: price(w.usd, 10n) }))
  const until = { kind: 'at', ms: l.now + DAY } as const
  const bid = (amount: bigint, owner: Uint8Array) => w.put(said({ owner, of: w.usd, amount, takers: [C], bound: true, until, price: price(w.apples, 1n) }))
  const won = bid(40n, B), lost = bid(25n, B)
  // Neither is had without the other
  expect(l.outcome({ signers: [C], asks: [asksFor(painted, 1n, { ...signs(C), to: B })] })).toBe('deal:underpaid')
  expect(l.outcome({ signers: [C], asks: [asksFor(won, 40n, { ...signs(C), to: A })] })).toBe('deal:underpaid')
  expect(l.outcome(takeAside(lost, 25n, signs(B)))).toBe(NOT_SO)
  l.apply({ signers: [C], asks: [asksFor(painted, 1n, { ...signs(C), to: B }), asksFor(won, 40n, { ...signs(C), to: A })] })
  expect([w.has(B, painting), w.has(A, usd)]).toEqual([1n, 1_040n])
  l.now += DAY
  l.apply(takeAside(lost, 25n, signs(B)))
  expect(w.has(B, usd)).toBe(1_000n - 40n)
})
it('what is handed back is the owner’s, and only who is named hands it back', () => {
  const w = world(), { l } = w, { usd } = w.assets
  const held = w.put(said({ owner: A, of: w.usd, amount: 80n, takers: [B], to: B, bound: true, until: { kind: 'at', ms: l.now + DAY } }))
  expect(l.outcome(handBack(held, 30n, C, { signers: [C] }))).toBe(NOT_SO)
  l.apply(handBack(held, 30n, B, { signers: [B] }))
  expect([w.has(A, usd), w.has(held, usd)]).toEqual([950n, 50n])
  // Once their time is over, anybody sends what is left to its owner, and nowhere else
  expect(l.outcome(handBack(held, 50n, null, {}))).toBe(NOT_SO)
  l.now += DAY
  l.apply(handBack(held, 50n, null, {}))
  expect([w.has(A, usd), w.has(held, usd)]).toEqual([1_000n, 0n])
})
it('begins only with words that hold together, and with all that they say set aside', () => {
  const w = world(), { l } = w
  const begin = (more: Partial<Terms>, paid = 10n) => {
    const a = aside(id, said({ owner: A, of: w.usd, amount: 10n, ...more })), plan = setAside(a, A)
    return l.outcome({ ...plan, gives: [{ ...plan.gives![0]!, amount: paid }] })
  }
  expect(begin({})).toBe('accepted')
  expect(begin({}, 9n)).toBe('deal:underpaid')
  for (const bad of [{ amount: 0n }, { bound: true }, { price: price(w.usd, 0n) }, { price: price(w.usd, 1n, 0n) }, { period: { ms: 0n, amount: 1n } },
    { period: { ms: 1n, amount: 0n } }, { takers: Array.from({ length: 17 }, (_, i) => new Uint8Array(32).fill(i)) },
    { price: price(w.usd, 1n, null, form({ payer: true, to: B })) }, { takers: [B, A], bound: true, until: { kind: 'at' as const, ms: 9n } }]) expect(begin(bad, bad.amount === 0n ? 1n : 10n)).toBe(MALFORMED)
})
it('every take of an offer with a form begins an account of its own, and none pays twice', () => {
  const w = world(), { l } = w, { watch } = w.assets
  const loan = w.put(said({ owner: A, of: w.usd, amount: 200n, price: price(w.watch, 1n, 200n, form({ payer: true })) }))
  const pledge = paidInto(loan, 100n, B)
  l.apply(takeAside(loan, 100n, { ...signs(B), into: pledge }))
  expect([w.has(pledge, watch), w.has(B, w.assets.usd)]).toEqual([1n, 1_100n])
  // The one that is there counts for nothing more: no account begins where one stands
  expect(l.outcome(takeAside(loan, 100n, { ...signs(B), into: pledge }))).toBe('program:begun')
  // Nor does one that the deal doesn't begin
  expect(l.outcome({ asks: [asksFor(loan, 100n, signs(B))], gives: [{ from: { owner: B, resourceId: w.watch }, amount: 1n, to: pledge.at }] })).toBe(NOT_SO)
})
it('captures a part of a hold for the payee and returns the rest to the payer, in one take', () => {
  const w = world(), { l } = w, { usd } = w.assets
  const held = w.put(hold({ owner: A, to: C, sum: { resourceId: w.usd, amount: 100n }, until: untilMs(l.now + DAY) }))
  const there = (): Lot => lot(id, held.at, l.state.said(held.at, TERMS_KEY)!)
  expect(() => capture(there(), 101n, C)).toThrow('amount')
  expect(() => capture(there(), -1n, C)).toThrow('amount')
  expect(l.outcome(capture(there(), 40n, B))).toBe(NOT_SO)
  const plan = capture(there(), 40n, C)
  expect([plan.asks!.length, plan.gives]).toEqual([1, undefined])
  l.apply(plan)
  expect([w.has(C, usd), w.has(A, usd), w.has(held, usd), l.state.said(held.at, TERMS_KEY)]).toEqual([1_040n, 960n, 0n, null])
  // Nothing captured is all of it handed back
  const unused = w.put(hold({ owner: A, to: C, sum: { resourceId: w.usd, amount: 10n }, until: untilMs(l.now + DAY) }))
  l.apply(capture(lot(id, unused.at, l.state.said(unused.at, TERMS_KEY)!), 0n, C))
  expect([w.has(C, usd), w.has(A, usd), w.has(unused, usd)]).toEqual([1_040n, 960n, 0n])
})

/** Alice has apples up in an account for each of `amounts`, at 5 for each begun 3, and Bob has the money for them. */
function shelf(amounts: readonly bigint[]) {
  const w = world(), { l } = w, total = amounts.reduce((n, x) => n + x, 0n)
  l.apply({ gives: [{ from: { supply: w.apples, by: A }, amount: total, to: A }] })
  const lanes = amounts.map(amount => aside(id, sale({ owner: A, sum: { resourceId: w.apples, amount }, price: { resourceId: w.usd, amount: 5n }, per: 3n })))
  // As many begin in one entry as may be asked
  for (let i = 0; i < lanes.length; i += 16) {
    const plans = lanes.slice(i, i + 16).map(a => setAside(a, A))
    l.apply({ asks: plans.flatMap(p => p.asks!), gives: plans.flatMap(p => p.gives!) })
  }
  const there = (): Lot[] => lanes.flatMap(a => { const kept = l.state.said(a.at, TERMS_KEY); return kept ? [lot(id, a.at, kept)] : [] })
  return { l, there, apples: () => w.has(B, w.assets.apples), paid: () => w.has(A, w.assets.usd) - 1_000n }
}
it('puts an offer in 64 accounts, and sells out of one of them', () => {
  const s = shelf(Array.from({ length: 64 }, (_, i) => i < 40 ? 16n : 15n)), lanes = s.there()
  expect(lanes).toHaveLength(64)
  expect(lanes.reduce((n, x) => n + x.has, 0n)).toBe(1_000n)
  // The one that the draw says, among those that have enough
  const asked: number[] = [], plan = takeAcross(lanes, 6n, signs(B), n => { asked.push(n); return 7 })
  expect(asked).toEqual([64])
  s.l.apply(plan)
  expect([s.apples(), s.paid()]).toEqual([6n, 10n])
  expect(s.there().map(x => x.has).filter((n, i) => n !== lanes[i]!.has)).toEqual([lanes[7]!.has - 6n])
})
it('goes through as few accounts as it has to, for the price of one', () => {
  const s = shelf([9n, 9n, 6n, 6n]), lanes = s.there()
  const plan = takeAcross(lanes, 20n, signs(B))
  // Two that are full and what is still wanted, each paid for in whole pieces: together what one account of all would have cost
  expect(plan.asks!.map(a => (a as Aside).terms.amount)).toEqual([9n, 9n, 6n])
  expect(plan.gives!.map(g => g.amount)).toEqual([15n, 15n, 5n])
  s.l.apply(plan)
  expect([s.apples(), s.paid(), s.there().map(x => x.has)]).toEqual([20n, 35n, [4n, 6n]])
  // All that is left, and then nothing is
  s.l.apply(takeAcross(s.there(), 10n, signs(B)))
  expect([s.apples(), s.there()]).toEqual([30n, []])
})
it('has no effect where somebody was quicker in one account, unless each is an entry of its own', () => {
  const s = shelf([9n, 9n, 6n, 6n]), seen = s.there(), late = takeAcross(seen, 20n, signs(B))
  s.l.apply(takeAside(seen[0]!.aside, 9n, signs(B)))
  const before = s.there()
  expect(() => s.l.apply(late)).toThrow('program:other')
  expect(s.there()).toEqual(before)
  const one = seen.slice(0, 2).map(x => { try { s.l.apply(takeAside(x.aside, 9n, signs(B))); return true } catch { return false } })
  expect([one, s.apples()]).toEqual([[false, true], 18n])
})
it('has one plan ask one account one thing, so that no take is paid for and dropped', () => {
  const s = shelf([9n]), [lot] = s.there(), one = takeAside(lot!.aside, 1n, signs(B)), two = takeAside(lot!.aside, 2n, signs(B))
  expect(() => s.l.apply({ asks: [...one.asks!, ...two.asks!], gives: [...one.gives!, ...two.gives!] })).toThrow('two things')
})
it('takes nothing for one offer that is several, and no more than there is', () => {
  const s = shelf([9n, 9n, 6n, 6n]), lanes = s.there(), other = { ...lanes[1]!, aside: { ...lanes[1]!.aside, terms: { ...lanes[1]!.aside.terms, owner: B } } }
  expect(() => takeAcross(lanes, 31n, signs(B))).toThrow('there is less')
  expect(() => takeAcross([lanes[0]!, other], 1n, signs(B))).toThrow('not the accounts of one offer')
  expect(() => takeAcross([], 1n, signs(B))).toThrow('not the accounts of one offer')
  for (const n of [0n, -1n]) expect(() => takeAcross(lanes, n, signs(B))).toThrow('terms: amount')
})

it('enforces bound even when takers is null and does not poison expired handBack with silent taker relies', () => {
  const w = world(), { l } = w, { usd } = w.assets
  // `bound: true, takers: null, to: B, price: null`: nobody (not even via taker: null) may route funds back to owner before `until`
  const boundGift = w.put(said({ owner: A, of: w.usd, amount: 50n, to: B, bound: true, until: { kind: 'at', ms: l.now + DAY } }))
  expect(l.outcome({ asks: [asksFor(boundGift, 50n, { to: A })], signers: [A] })).toBe(NOT_SO)
  expect(l.outcome({ asks: [asksFor(boundGift, 20n, { to: B, also: [{ to: A, amount: 30n }] })], signers: [A] })).toBe(NOT_SO)
  l.apply({ asks: [asksFor(boundGift, 20n, { to: B })], signers: [C] })
  expect([w.has(B, usd), w.has(boundGift, usd)]).toEqual([1_020n, 30n])

  // Expired `handBack` when `taker` is a silent contract asked earlier returning `Agrees::No` must NOT poison `relies`
  const silent = fresh()
  l.apply({ asks: [silent] })
  const held = w.put(said({ owner: A, of: w.usd, amount: 40n, takers: [silent.at], to: B, bound: true, until: { kind: 'at', ms: l.now + DAY } }))
  l.now += DAY
  l.apply({ asks: [tell(silent.at, {}), ...handBack(held, 40n, silent.at, {}).asks!], signers: [C] })
  expect([w.has(A, usd), w.has(held, usd)]).toEqual([950n, 0n])
})

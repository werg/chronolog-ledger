import { sha256, utf8 } from '@chronolog-ledger/core'
import { terms, type Asking, type Giving, type Signer } from '@chronolog-ledger/kit'
import { program } from '@chronolog-ledger/kit/testing'
import { world } from './ledger-scenarios.js'
import { alice, bob, carol, dave, destroy, fixed, give, has, make, random, Scenario, SIGNERS, tell, times, type Draft, type Of, type Plan, type Random } from './ledger-fixtures.js'

/**
 * Gives and wants (`crates/book/src/gives.rs`): each reason for which a deal is none, beside a deal that differs from it in one thing, what is set aside in accounts
 * under terms is used for (Spec 28 §13.8), and generated ones.
 */
const { DAY_MS } = terms
/** An account for something set aside, under an id that is the same in every run. */
const aside = (name: string, t: Pick<terms.Terms, 'owner' | 'of' | 'amount'> & Partial<terms.Terms>): terms.Aside => terms.aside(program('terms').id, terms.said(t), sha256(utf8('set aside ' + name)))
const priceOf = (of: Of, least: bigint, per: bigint | null = null, as: terms.Form | null = null): terms.Price => ({ of: of.resourceId, least, per, as })
const A = alice.principalId, B = bob.principalId, C = carol.principalId, D = dave.principalId
const signed = (who: Signer) => ({ taker: who.principalId, by: { signers: [who.principalId] } })
/** So much of it on the word of `who`, to themselves or to `to`, and nothing paid beside. */
const ask = (a: terms.Aside, n: bigint, who: Signer, to = who): Asking => terms.asksFor(a, n, { ...signed(who), to: to.principalId })
const taking = (a: terms.Aside, n: bigint, who: Signer, to = who): Plan => ({ asks: [ask(a, n, who, to)] })
/** Whoever says a give signs, but for what `signs` changes. */
const signs = (...who: Signer[]) => ({ edit: (b: Draft) => { b.signers = who.map(x => x.principalId).sort((x, y) => Buffer.compare(x, y)) } })

function shapes(): Scenario {
  const w = world(), s = new Scenario('the form of a deal', w.genesis), malformed = 'deal:malformed@1', over = 'bounds:exceeded@1'
  const send: Plan = { gives: [give(alice, w.usd, 10n, bob)] }
  const bad = (name: string, plan: Plan, code = malformed, edit?: (b: Draft) => void) => s.run(name, plan, code, edit ? { edit } : {})
  bad('an account named twice', send, malformed, b => { b.from.push(b.from[0]!) })
  bad('a give of nothing', { gives: [give(alice, w.usd, 0n, bob)] })
  bad('a give of more than there can be', { gives: [give(alice, w.usd, 1n << 128n, bob)] })
  bad('a give from nowhere', send, malformed, b => { b.gives[0]!.from = 1 })
  bad('destroyed, and said to be theirs already', { gives: [destroy(alice, w.usd, 1n)] }, malformed, b => { b.gives[0]!.owed = true })
  bad('made and destroyed at once', { gives: [make(w.usd, 1n, { supply: w.usd.resourceId })] })
  bad('a want of nothing', { ...send, wants: [{ by: A, of: w.gold.resourceId, amount: 0n }] })
  bad('33 accounts to give from', send, over, b => { b.from = times(33, i => ({ kind: 'account', owner: fixed(i), resourceId: w.usd.resourceId })) })
  bad('33 gives', send, over, b => { b.gives = times(33, () => b.gives[0]!) })
  bad('17 wants', send, over, b => { b.wants = times(17, () => ({ to: A, of: w.gold.resourceId, amount: 1n })) })
  // What an account can't begin with: its program says so
  const set = (name: string, more: Partial<terms.Terms>, amount = 10n): Plan => ({ gives: [give(alice, w.usd, amount, aside(name, { owner: A, of: w.usd.resourceId, amount, ...more }))] })
  const unfit = (name: string, more: Partial<terms.Terms>) => s.run(name, set(name, more), 'no:2@4')
  unfit('for each 0', { price: priceOf(w.gold, 1n, 0n) })
  unfit('at a price of nothing', { price: priceOf(w.gold, 0n) })
  unfit('at a price nobody can pay', { price: priceOf(w.gold, 1n << 128n) })
  unfit('with a period of no length', { period: { ms: 0n, amount: 1n } })
  unfit('bound for good', { bound: true })
  unfit('with its owner among the takers', { takers: [A] })
  unfit('with a form that takes from whoever pays and names who takes', { price: priceOf(w.gold, 1n, null, terms.form({ payer: true, takers: [B] })) })
  const early = aside('asked at once', { owner: A, of: w.usd.resourceId, amount: 10n })
  s.run('asked in the entry in which it begins', { asks: [{ ...ask(early, 1n, alice), first: early.first }], gives: [give(alice, w.usd, 10n, early)] }, 'no:2@4')
  s.run('for a hundred years', set('a hundred years', { until: terms.forDays(36_525) }, 1n))
  s.run('for ever', set('for ever', { until: terms.untilMs(2n ** 64n - 1n) }, 1n))
  s.run('at a price as high as can be', set('at the highest price', { price: priceOf(w.gold, (1n << 128n) - 1n, (1n << 128n) - 1n) }, 1n))
  s.run('with less than it says it holds', { gives: [give(alice, w.usd, 9n, aside('short', { owner: A, of: w.usd.resourceId, amount: 10n }))] }, 'deal:underpaid@5')
  s.run('a payment', send)
  return s
}

function shelf(): Scenario {
  const w = world(), s = new Scenario('a shelf', w.genesis), little = 'deal:underpaid@5', NOT_SO = 'no:3@4'
  const shelf = aside('shelf', { owner: B, of: w.gold.resourceId, amount: 5n, price: priceOf(w.usd, 5n, 1n), fromMs: 4n * DAY_MS, until: terms.forDays(30) })
  const buy = (n: bigint, price: bigint): Plan => ({ asks: [ask(shelf, n, alice)], gives: [give(alice, w.usd, price, bob)] })
  s.on(3).run('from what was never set aside', taking({ ...shelf, at: fixed(9) }, 1n, alice), 'program:other@4')
  s.run('Bob sets 5 of his 7 aside, at least 5 each', { gives: [give(bob, w.gold, 5n, shelf)] })
  s.run('before it begins', buy(2n, 10n), NOT_SO)
  s.on(4).run('for less', buy(2n, 9n), little)
  s.run('for nothing', taking(shelf, 1n, alice), little)
  s.run('paid to somebody else', { asks: [ask(shelf, 2n, alice)], gives: [give(alice, w.usd, 10n, carol)] }, little)
  s.run('paid with what is his own', { asks: [ask(shelf, 2n, alice)], gives: [give(bob, w.gold, 2n, bob)] }, little)
  s.run('more than there is', buy(6n, 30n), NOT_SO)
  s.run('more than there is, in two parts', { asks: [terms.asksFor(shelf, 3n, { ...signed(alice), also: [{ to: A, amount: 3n }] })], gives: [give(alice, w.usd, 30n, bob)] }, NOT_SO)
  s.run('on the word of somebody who does not sign', { asks: [terms.asksFor(shelf, 2n, { taker: C, to: A })], gives: [give(alice, w.usd, 10n, bob)] }, NOT_SO, signs(alice))
  s.run('with a payment whose owner does not sign', { asks: [ask(shelf, 2n, alice)], gives: [give(carol, w.usd, 10n, bob)] }, 'intent:no_say@1', signs(alice))
  s.run('more than the buyer has', buy(2n, 101n), 'deal:too_little@5')
  s.run('handed back by a stranger', terms.handBack(shelf, 2n, A, { signers: [A] }), NOT_SO)
  s.run('given out by a signer, as if it were their own', taking(shelf, 1n, bob), 'word:not_signed@3', { edit: b => { b.gives.push({ from: 0, amount: 1n, to: { kind: 'account', owner: A }, owed: false }) } })
  s.run('wanting more than she gets', { ...buy(2n, 10n), wants: [{ by: A, of: w.gold.resourceId, amount: 3n }] }, little)
  s.run('two for ten, as she wants', { ...buy(2n, 10n), wants: [{ by: A, of: w.gold.resourceId, amount: 2n }] })
  s.run('Bob takes one back', taking(shelf, 1n, bob))
  s.on(33).run('once it is over', buy(1n, 5n), NOT_SO)
  s.run('Bob takes the rest', taking(shelf, 2n, bob))
  s.run('from what is gone', taking(shelf, 1n, bob), 'program:other@4')
  return s
}

function pieces(): Scenario {
  const w = world(), s = new Scenario('pieces', w.genesis)
  const lay = (name: string, per: bigint | null) => {
    const a = aside(name, { owner: B, of: w.gold.resourceId, amount: 3n, price: priceOf(w.usd, 5n, per) })
    s.run(name, { gives: [give(bob, w.gold, 3n, a)] })
    return a
  }
  const buy = (a: terms.Aside, price: bigint, ...n: bigint[]): Plan => ({ asks: [terms.asksFor(a, n[0]!, { ...signed(alice), also: n.slice(1).map(amount => ({ to: A, amount })) })], gives: [give(alice, w.usd, price, bob)] })
  const pairs = lay('5 for each 2', 2n), whole = lay('5 for all of it', null)
  s.run('three are two pieces', buy(pairs, 9n, 3n), 'deal:underpaid@5')
  s.run('rounded once, not for each part', buy(pairs, 10n, 1n, 1n, 1n))
  s.run('one of a whole costs as much as all', buy(whole, 4n, 1n), 'deal:underpaid@5')
  s.run('the whole', buy(whole, 5n, 3n))
  return s
}

/** The watch of the examples is a piece of gold. */
function loan(): Scenario[] {
  const w = world(), s = new Scenario('a loan against a pledge', w.genesis), little = 'deal:underpaid@5', NOT_SO = 'no:3@4'
  // Only whoever pledges may have it back, for 11, within 90 days
  const back = terms.form({ payer: true, price: priceOf(w.usd, 11n), until: terms.forDays(90), bound: true })
  const offer = aside('offer', { owner: A, of: w.usd.resourceId, amount: 10n, price: priceOf(w.gold, 1n, null, back), until: terms.untilMs(50n * DAY_MS) })
  s.run('Alice offers 10 for a watch', { gives: [give(alice, w.usd, 10n, offer)] })
  const pledge = terms.paidInto(offer, 10n, B, sha256(utf8('the pledge')))
  const borrow = (into: terms.Aside | null): Plan => ({ asks: [ask(offer, 10n, bob), ...into ? [into] : []], gives: [give(bob, w.gold, 1n, into ?? alice)] })
  const otherwise = (more: Partial<terms.Terms>) => borrow(aside('otherwise', { ...pledge.terms, ...more }))
  s.on(5).run('a watch without terms', borrow(null), NOT_SO)
  s.run('on easier terms', otherwise({ price: priceOf(w.usd, 1n) }), NOT_SO)
  s.run('the same day, said otherwise', otherwise({ until: terms.untilMs(95n * DAY_MS) }), NOT_SO)
  s.run('somebody else to have it back', otherwise({ takers: [C], to: C }), NOT_SO)
  s.run('with a price in something else', otherwise({ price: priceOf(w.gold, 1n) }), NOT_SO)
  s.run('with a form of its own for the price', otherwise({ price: priceOf(w.usd, 11n, null, terms.form({ payer: true })) }), NOT_SO)
  s.run('Bob pledges his', borrow(pledge))
  const kept = terms.Kept.decode(s.said(pledge.at, terms.TERMS_KEY)!)
  if (kept.untilMs !== 95n * DAY_MS || toBytes(kept.terms.takers![0]!) !== toBytes(B)) throw new Error('not filled in')
  const get = (n: bigint, who = bob): Plan => ({ asks: [ask(pledge, 1n, who)], gives: [give(who, w.usd, n, alice)] })
  s.run('Alice wants it for herself', taking(pledge, 1n, alice), NOT_SO)
  s.run('Carol wants it', get(11n, carol), NOT_SO)
  s.run('Bob hands it to Carol', { asks: [ask(pledge, 1n, bob, carol)], gives: [give(carol, w.usd, 11n, alice)] }, NOT_SO)
  s.run('Carol gives Bob what is missing', { gives: [give(carol, w.usd, 5n, bob)] })
  const paid = s.branch('paid'), held = s.branch('kept')
  paid.on(94).run('for less', get(10n), little)
  paid.run('Bob has it back', get(11n))
  held.on(95).run('too late', get(11n), NOT_SO)
  held.run('Alice keeps it', taking(pledge, 1n, alice))
  return [s, paid, held]
}

/** Whoever may let it go may hand it back, early, and for nothing. */
function fare(): Scenario {
  const w = world(), s = new Scenario('a fare', w.genesis), NOT_SO = 'no:3@4'
  const fare = aside('fare', { owner: C, of: w.usd.resourceId, amount: 20n, takers: [D], to: A, until: terms.untilMs(3n * DAY_MS), bound: true })
  s.run('Alice pays Carol, with a way back', { gives: [give(alice, w.usd, 20n, fare)] })
  const say = (who: Signer, n: bigint, to: Signer): Plan => taking(fare, n, who, to)
  s.run('Carol has it before the day', say(carol, 20n, carol), NOT_SO)
  s.run('Dave takes it for himself', say(dave, 20n, dave), NOT_SO)
  s.run('Dave gives a part back', terms.handBack(fare, 5n, D, { signers: [D] }))
  s.run('Dave leaves some with Carol for good', say(dave, 5n, carol))
  s.on(3).run('Dave is late', say(dave, 1n, alice), NOT_SO)
  s.run('once over, anybody hands it back to the owner', { ...terms.handBack(fare, 4n, null, {}), signers: [B] })
  s.run('the rest is hers', say(carol, 6n, carol))
  return s
}
/** What is made can be set aside at once. What lies under terms is destroyed by whoever has taken it. */
function supplies(): Scenario {
  const w = world(), s = new Scenario('made, set aside and destroyed', w.genesis)
  const sale = aside('made for sale', { owner: A, of: w.usd.resourceId, amount: 20n, price: priceOf(w.gold, 1n, 10n) })
  s.run('made, and put up for sale', { gives: [make(w.usd, 5n, alice), make(w.usd, 20n, sale)] })
  s.run('had by somebody who pays nothing', taking(sale, 10n, bob), 'deal:underpaid@5')
  s.run('had by somebody who pays', { asks: [ask(sale, 10n, bob)], gives: [give(bob, w.gold, 1n, alice)] })
  s.run('and destroyed by who has it', { gives: [destroy(bob, w.usd, 10n)] })
  s.run('taken back by their owner', taking(sale, 10n, alice))
  s.run('and destroyed', { gives: [destroy(alice, w.usd, 10n)] })
  return s
}
/** `hold` and `capture` of the kit: who is paid has the money to themselves until the day, and the payer from then on. */
function holds(): Scenario {
  const w = world(), s = new Scenario('a hold', w.genesis), NOT_SO = 'no:3@4'
  const place = (name: string) => {
    const a = terms.aside(program('terms').id, terms.hold({ owner: A, to: C, sum: { resourceId: w.usd.resourceId, amount: 40n }, until: terms.untilMs(3n * DAY_MS) }), sha256(utf8(name)))
    s.run('held for Carol', terms.setAside(a, A))
    return a
  }
  const one = place('one hold'), two = place('another'), lot = (a: terms.Aside) => terms.lot(a.program, a.at, s.said(a.at, terms.TERMS_KEY)!)
  const part = (n: bigint, who: Signer, to = who): Plan => taking(one, n, who, to)
  s.run('had back early by the payer', taking(one, 40n, alice), NOT_SO)
  s.run('returned by somebody else', terms.handBack(one, 40n, D, { signers: [D] }), NOT_SO)
  s.run('for somebody else than the payee', part(5n, carol, dave), NOT_SO)
  s.run('captured in part, and the rest goes back', terms.capture(lot(one), 15n, C))
  s.run('and nothing is left', part(1n, carol), 'program:other@4')
  s.run('what went back is hers again', { gives: [give(alice, w.usd, 45n, bob)] })
  s.on(3).run('captured late', terms.capture(lot(two), 40n, C), NOT_SO)
  s.run('had back by the payer', taking(two, 40n, alice))
  return s
}
/** Terms that name an account which begins in the same deal, by the id that it has before: it lets go what lies there, by its program. */
function trust(): Scenario {
  const w = world(), s = new Scenario('in the hands of a thing', w.genesis), { usd } = w, NOT_SO = 'no:3@4'
  const young = tell(null), held = aside('in the hands of a thing', { owner: A, of: usd.resourceId, amount: 10n, takers: [young.at], bound: true, until: terms.forDays(30) })
  const [thing] = s.run('set aside', { asks: [young], gives: [give(alice, usd, 10n, held)] }).begun
  const four = (speaker: Asking | null): Plan => ({ signers: [D], asks: [terms.asksFor(held, 4n, { taker: thing!, to: B, by: speaker ? { accounts: [speaker] } : {} })], once: { at: D } })
  const agrees = (to: Uint8Array) => ({ agrees: { kind: 'to', accounts: [to] } }) as const
  s.run('somebody says so in its name', four(null), NOT_SO)
  s.run('another thing says so', { signers: [D], asks: [terms.asksFor(held, 4n, { taker: fixed(41), to: B, by: { accounts: [tell(fixed(41), agrees(held.at))] } })], once: { at: D } }, NOT_SO)
  s.run('it is asked, and says nothing of this', four(tell(thing!)), 'word:not_agreed@4')
  s.run('it lets four go', four(tell(thing!, agrees(held.at))))
  s.run('Alice wants the rest', taking(held, 6n, alice), NOT_SO)
  s.on(40).run('and has it once the time is over', taking(held, 6n, alice))
  return s
}
const toBytes = (x: Uint8Array) => x.join()
export const giveVectors = (): Scenario[] => [shapes(), shelf(), pieces(), ...loan(), fare(), supplies(), holds(), trust()]

/** A ledger and `length` deals on it that mostly make sense. A few forms come again and again, or nobody would ever pay in the right one. */
export function generatedDeals(seed: number, length: number): Scenario {
  const r = random(seed), w = world(), assets = [w.usd, w.gold], id = program('terms').id
  const s = new Scenario('deals ' + seed, { ...w.genesis, accounts: SIGNERS.flatMap(p => assets.map(a => has(p, a, 40n))) })
  const who = (p: Uint8Array) => SIGNERS.find(x => x.principalId.every((b, i) => b === p[i]))!
  const somebody = () => r.pick(SIGNERS).principalId
  const price = (as: terms.Form | null = null): terms.Price => priceOf(r.pick(assets), BigInt(1 + r.below(3)), r.chance(0.3) ? null : BigInt(1 + r.below(4)), as)
  const until = (): terms.Until | null => r.chance(0.3) ? null : r.chance(0.5) ? terms.forDays(1 + r.below(8)) : terms.untilMs(BigInt(r.below(length)) * DAY_MS)
  const fromMs = () => r.chance(0.8) ? 0n : BigInt(r.below(length)) * DAY_MS
  const someForm = (): terms.Form => {
    const payer = r.chance(0.5), end = until()
    return terms.form({ payer, takers: payer || r.chance(0.6) ? null : [somebody()], price: r.chance(0.5) ? price() : null, fromMs: fromMs(), until: end, bound: end !== null && r.chance(0.25) })
  }
  const forms = Array.from({ length: 3 }, someForm)
  const someTerms = (owner: Signer): Partial<terms.Terms> => {
    const end = until(), others = SIGNERS.filter(x => x !== owner)
    return {
      takers: r.chance(0.35) ? null : [r.pick(others).principalId], to: r.chance(0.75) ? null : somebody(), price: r.chance(0.75) ? price(r.chance(0.3) ? r.pick(forms) : null) : null,
      period: r.chance(0.15) ? { ms: DAY_MS, amount: BigInt(1 + r.below(8)) } : null, fromMs: fromMs(), until: end, bound: end !== null && r.chance(0.25),
    }
  }
  let lying: terms.Aside[] = [], made = 0
  const salt = () => sha256(utf8(`${seed} ${made++}`))
  s.on(1)
  for (let i = 0; i < length; i++) {
    const asks: Asking[] = [], gives: Giving[] = [], set: terms.Aside[] = [], signers = new Set([r.pick(SIGNERS)])
    if (r.chance(0.6) || !lying.length) {
      // Now and then more than anybody has
      const from = r.pick(SIGNERS), of = r.pick(assets), amount = BigInt(1 + r.below(8) + (r.chance(0.08) ? 200 : 0)), owner = r.chance(0.7) ? from : r.pick(SIGNERS)
      if (r.chance(0.92)) signers.add(from)
      if (r.chance(0.9)) {
        const a = terms.aside(id, terms.said({ owner: owner.principalId, of: of.resourceId, amount, ...r.chance(0.3) ? {} : someTerms(owner) }), salt())
        set.push(a)
        gives.push(give(from, of, amount, a))
      } else gives.push(give(from, of, amount, owner))
    }
    for (const a of r.some(lying, 2)) {
      const { terms: t, used } = terms.Kept.decode(s.said(a.at, terms.TERMS_KEY)!), owner = who(t.owner), has = t.amount - used.all
      const speaker = r.chance(0.2) ? owner : t.takers && r.chance(0.9) ? who(t.takers[0]!) : r.pick(SIGNERS)
      if (r.chance(0.95)) signers.add(speaker)
      const to = r.chance(0.15) ? owner : t.to && r.chance(0.9) ? who(t.to) : r.chance(0.7) ? speaker : r.pick(SIGNERS)
      const n = BigInt(1 + r.below(Number(has) + (r.chance(0.1) ? 1 : 0)))
      if (speaker !== owner && r.chance(0.06)) { asks.push(...terms.handBack(a, n, speaker.principalId, { signers: [speaker.principalId] }).asks!); continue }
      asks.push(ask(a, n, speaker, to))
      // The owner takes for nothing, and pays themselves now and then
      if (!t.price || speaker === owner && (t.price.as !== null || r.chance(0.9))) continue
      const due = terms.costOf(t, n) - (r.chance(0.08) ? 1n : 0n)
      if (due < 1n) continue
      const buyer = r.chance(0.9) ? r.pick(SIGNERS.filter(x => x !== owner)) : owner
      if (r.chance(0.85)) signers.add(buyer)
      const priced = { resourceId: t.price.of }
      if (!t.price.as) { gives.push(give(buyer, priced, due, owner)); continue }
      // In the form they wrote, but for a slip
      let into = terms.paidInto(a, n, speaker.principalId, salt())
      if (r.chance(0.08)) into = terms.aside(id, { ...into.terms, bound: false, until: terms.forDays(1) }, salt())
      set.push(into)
      asks.push(into)
      gives.push(give(buyer, priced, due, into))
    }
    const wants = r.chance(0.1) ? [{ by: somebody(), of: r.pick(assets).resourceId, amount: BigInt(1 + r.below(4)) }] : []
    s.run('deal', { asks, gives, wants, once: { at: [...signers][0]!.principalId } }, null, signs(...signers))
    lying = [...lying, ...set].filter(a => s.said(a.at, terms.TERMS_KEY))
    if (r.chance(0.4)) s.now += DAY_MS
  }
  return s
}

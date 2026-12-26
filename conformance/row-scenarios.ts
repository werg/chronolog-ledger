import { fromHex, toHex, TransitionIntent, type Named, type RowTerms } from '@chronolog-ledger/core'
import { capture, hold, handBack, untilDay, DAY_MS, type LayingInput, type RowFrom, type Signer, type Taking } from '@chronolog-ledger/kit'
import { world } from './ledger-scenarios.js'
import { alice, bob, carol, dave, destroy, encode, fixed, has, make, random, Scenario, SIGNERS, tell, times, type Draft, type Of, type Plan, type Random } from './ledger-fixtures.js'

/** Rows (Spec 17 §2): each reason for which a deal is none, beside a deal that differs from it in one thing, what rows are used for, and generated ones. */
const one = (who: Signer): Named => ({ kind: 'one', principalId: who.principalId }), layer: Named = { kind: 'layer' }
const nobody = 'row:not_allowed@5'
const days = (n: number): RowTerms['until'] => ({ kind: 'days', number: BigInt(n) }), day = (n: number): RowTerms['until'] => ({ kind: 'day', number: BigInt(n) })
/** At least `least` of `of` for each, from anybody, for 30 days. */
const terms = (of: Of, least: bigint, more: Partial<RowTerms> = {}): RowTerms => ({ by: null, of: of.resourceId, least, per: 1n, only: null, from: 0n, until: days(30), bound: false, ...more })
/** Whoever says a take signs, but for what `signs` changes. */
const signs = (...who: Signer[]) => ({ edit: (b: Draft) => { b.signers = who.map(x => x.principalId).sort((x, y) => Buffer.compare(x, y)) } })
const own = (who: Signer, of: Of): RowFrom => ({ owner: who.principalId, resourceId: of.resourceId })
const give = (from: Signer, of: Of, amount: bigint, to: Signer, laid?: LayingInput): Taking => ({ from: own(from, of), amount, to: to.principalId, by: from.principalId, ...(laid ? { laid } : {}) })
/** What lies in a row, where only a thing would have to know it. */
const UNSAID = fixed(0)
const take = (row: Uint8Array, amount: bigint, by: Signer, to = by): Taking => ({ from: { rowId: row, resourceId: UNSAID }, amount, by: by.principalId, to: to.principalId })

function shapes(): Scenario {
  const w = world(), s = new Scenario('the form of rows', w.genesis), malformed = 'row:malformed@1', unread = 'codec:invalid_cbor@0', over = 'bounds:exceeded@1'
  const send: Plan = { takes: [give(alice, w.usd, 10n, bob)] }, first = { kind: 'ask' as const, index: 0 }, asks = [tell(null)]
  const sale = (more: Partial<RowTerms>): Plan => ({ takes: [give(alice, w.usd, 10n, alice, { terms: terms(w.gold, 1n, more), form: null })] })
  const bad = (name: string, plan: Plan, code = malformed, edit?: (b: Draft) => void) => s.run(name, plan, code, edit ? { edit } : {})
  bad('a balance named twice', send, malformed, b => { b.rows.push(b.rows[0]!) })
  bad('a take of nothing', { takes: [give(alice, w.usd, 0n, bob)] })
  bad('a take of more than there can be', { takes: [give(alice, w.usd, 1n << 128n, bob)] })
  bad('a take from no row', send, malformed, b => { b.takes[0]!.row = 1 })
  bad('to a thing that does not begin here', send, malformed, b => { b.takes[0]!.to = first })
  bad('to a thing that is there, by its place', { ...send, asks: [tell(fixed(41))] }, malformed, b => { b.takes[0]!.to = first })
  bad('named in terms, and does not begin here', sale({ by: first }))
  bad('named in a form, which is written before anybody makes it', { asks, takes: [give(alice, w.usd, 10n, alice, { terms: terms(w.gold, 1n), form: terms(w.gold, 1n, { only: first }) })] })
  bad('named in a want', { ...send, asks, wants: [{ by: bob.principalId, of: w.usd.resourceId, amount: 1n, form: terms(w.gold, 1n, { by: first }) }] })
  bad('destroyed under terms', { takes: [{ ...destroy(alice, w.usd, 1n), laid: { terms: terms(w.gold, 1n), form: null } }] })
  bad('made and destroyed at once', { takes: [make(w.usd, 1n, { supply: w.usd.resourceId })] })
  s.run('for a thing that begins here to let go', { ...sale({ by: first, only: first }), asks })
  bad('a want of nothing', { ...send, wants: [{ by: alice.principalId, of: w.gold.resourceId, amount: 0n }] })
  bad('33 rows', send, over, b => { b.rows = times(33, i => ({ kind: 'row', rowId: fixed(i) })) })
  bad('33 takes', send, over, b => { b.takes = times(33, () => b.takes[0]!) })
  bad('17 wants', send, over, b => { b.wants = times(17, () => ({ to: alice.principalId, of: w.gold.resourceId, amount: 1n, form: null })) })
  // Nothing here writes these, so the bytes of a good one are changed
  const wrong = (name: string, good: Partial<RowTerms>, from: string, to: string) => {
    const parts = toHex(TransitionIntent.encode(s.signed(sale(good)))).split(from)
    if (parts.length !== 2) throw new Error(name)
    s.add(name, fromHex(parts.join(to)), unread)
  }
  const number = toHex(encode('days')) + toHex(encode('number'))
  wrong('for each 0', { per: 1n }, toHex(encode('per')) + '5820' + '01'.padStart(64, '0'), toHex(encode('per')) + '5820' + '0'.repeat(64))
  wrong('for 0 days', { until: days(1) }, number + '01', number + '00')
  wrong('for more than a hundred years', { until: days(36_525) }, number + '198ead', number + '198eae')
  s.run('for a hundred years', sale({ until: days(36_525) }))
  s.run('for ever', sale({ until: { kind: 'day', number: 2n ** 64n - 1n } }))
  s.run('at a price nobody can pay', sale({ least: 2n ** 256n - 1n, per: 2n ** 256n - 1n }))
  s.run('a payment', send)
  return s
}
function shelf(): Scenario {
  const w = world(), s = new Scenario('a shelf', w.genesis), little = 'row:underpaid@5'
  const buy = (row: Uint8Array, n: bigint, price: bigint, more: readonly Taking[] = []): Plan => ({ takes: [take(row, n, alice), give(alice, w.usd, price, bob), ...more] })
  s.on(3).run('from a row that is none', buy(fixed(9), 1n, 5n), 'row:absent@3')
  const [row] = s.run('Bob lays 5 of his 7, at least 5 each', { takes: [give(bob, w.gold, 5n, bob, { terms: terms(w.usd, 5n, { from: 4n }), form: null })] }).rows as [Uint8Array]
  s.run('before it begins', buy(row, 2n, 10n), nobody)
  s.on(4).run('for less', buy(row, 2n, 9n), little)
  s.run('for nothing', { takes: [take(row, 1n, alice)] }, little)
  s.run('paid to somebody else', { takes: [take(row, 2n, alice), give(alice, w.usd, 10n, carol)] }, little)
  s.run('paid with what is his own', { takes: [take(row, 2n, alice), give(bob, w.gold, 2n, bob)] }, little)
  s.run('more than there is', buy(row, 6n, 30n), 'row:too_little@5')
  s.run('more than there is, in two takes', buy(row, 3n, 30n, [take(row, 3n, alice)]), 'row:too_little@5')
  s.run('on the word of somebody who does not sign', { takes: [take(row, 2n, carol, alice), give(alice, w.usd, 10n, bob)], once: { at: alice.principalId } }, 'row:not_signed@3', signs(alice))
  s.run('with a payment that somebody else owns', { takes: [take(row, 2n, alice), { ...give(carol, w.usd, 10n, bob), by: alice.principalId }] }, 'intent:no_say@1')
  s.run('more than the buyer has', buy(row, 2n, 101n), 'row:too_little@5')
  s.run('with terms put on what is not hers', { takes: [{ ...take(row, 2n, alice), laid: { terms: terms(w.usd, 0n), form: null } }, give(alice, w.usd, 10n, bob)] }, nobody)
  s.run('handed back by a stranger', { takes: [take(row, 2n, alice, bob)] }, nobody)
  s.run('wanting more than she gets', { ...buy(row, 2n, 10n), wants: [{ by: alice.principalId, of: w.gold.resourceId, amount: 3n, form: null }] }, little)
  s.run('two for ten, as she wants', { ...buy(row, 2n, 10n), wants: [{ by: alice.principalId, of: w.gold.resourceId, amount: 2n, form: null }] })
  s.run('Bob takes one back', { takes: [take(row, 1n, bob)] })
  s.on(33).run('once it is over', buy(row, 1n, 5n), nobody)
  s.run('Bob takes the rest', { takes: [take(row, 2n, bob)] })
  s.run('from what is gone', { takes: [take(row, 1n, bob)] }, 'row:absent@3')
  return s
}

function pieces(): Scenario {
  const w = world(), s = new Scenario('pieces', w.genesis)
  const lay = (name: string, more: Partial<RowTerms>) => s.run(name, { takes: [give(bob, w.gold, 3n, bob, { terms: terms(w.usd, 5n, more), form: null })] }).rows[0]!
  const buy = (row: Uint8Array, prices: bigint, ...n: bigint[]): Plan => ({ takes: [...n.map(n => take(row, n, alice)), give(alice, w.usd, prices, bob)] })
  const pairs = lay('5 for each 2', { per: 2n }), whole = lay('5 for all of it', { per: null })
  s.run('three are two pieces', buy(pairs, 9n, 3n), 'row:underpaid@5')
  s.run('rounded once, not for each take', buy(pairs, 10n, 1n, 1n, 1n))
  s.run('one of a whole costs as much as all', buy(whole, 4n, 1n), 'row:underpaid@5')
  s.run('the whole', buy(whole, 5n, 3n))
  return s
}

/** The watch of the examples is a piece of gold. */
function loan(): Scenario[] {
  const w = world(), s = new Scenario('a loan against a pledge', w.genesis), little = 'row:underpaid@5'
  // Only whoever lays the pledge may have it back, for 11, within 90 days
  const back = (more: Partial<RowTerms> = {}): RowTerms => terms(w.usd, 11n, { by: layer, only: layer, until: days(90), bound: true, ...more })
  const [offer] = s.run('Alice offers 10 for a watch', { takes: [give(alice, w.usd, 10n, alice, { terms: terms(w.gold, 1n, { per: null, until: day(50) }), form: back() })] }).rows as [Uint8Array]
  const pledge = (laid: LayingInput | null, more: Partial<Taking> = {}): Plan => ({ takes: [take(offer, 10n, bob), { ...give(bob, w.gold, 1n, alice), laid, ...more }] })
  s.on(5).run('a watch without terms', pledge(null), little)
  s.run('on easier terms', pledge({ terms: back({ least: 1n }), form: null }), little)
  s.run('the same day, said otherwise', pledge({ terms: back({ until: day(95) }), form: null }), little)
  s.run('himself by name', pledge({ terms: back({ by: one(bob) }), form: null }), little)
  s.run('with terms that take something else back', pledge({ terms: back(), form: terms(w.usd, 1n) }), little)
  const [, watch] = s.run('Bob pledges his', pledge({ terms: back(), form: null })).rows as [Uint8Array, Uint8Array]
  const row = s.lying(watch)!
  if (row.laid.terms.until.number !== 95n || row.laid.terms.by?.kind !== 'one') throw new Error('not filled in')
  const get = (n: bigint, who = bob): Plan => ({ takes: [take(watch, 1n, who), give(who, w.usd, n, alice)] })
  s.run('Alice wants it for herself', { takes: [take(watch, 1n, alice)] }, nobody)
  s.run('Carol wants it', get(11n, carol), nobody)
  s.run('Bob hands it to Carol', { takes: [take(watch, 1n, bob, carol), give(carol, w.usd, 11n, alice)] }, nobody)
  s.run('Carol gives Bob what is missing', { takes: [give(carol, w.usd, 5n, bob)] })
  const paid = s.branch('paid'), kept = s.branch('kept')
  paid.on(94).run('for less', get(10n), little)
  paid.run('Bob has it back', get(11n))
  kept.on(95).run('too late', get(11n), nobody)
  kept.run('Alice keeps it', { takes: [take(watch, 1n, alice)] })
  return [s, paid, kept]
}

/** A row named by whoever may let it go may be handed back by them, early, and for nothing. */
function fare(): Scenario {
  const w = world(), s = new Scenario('a fare', w.genesis), free = terms(w.usd, 0n, { by: one(dave), only: one(alice), until: days(3), bound: true })
  const [row] = s.run('Alice pays Carol, with a way back', { takes: [give(alice, w.usd, 20n, carol, { terms: free, form: null })] }).rows as [Uint8Array]
  const say = (who: Signer, n: bigint, to: Signer): Plan => ({ takes: [take(row, n, who, to)] })
  s.run('Carol has it before the day', say(carol, 20n, carol), 'row:not_allowed@5')
  s.run('Dave takes it for himself', say(dave, 20n, dave), 'row:not_allowed@5')
  s.run('Dave gives a part back', say(dave, 5n, alice))
  s.run('Dave leaves some with Carol for good', say(dave, 5n, carol))
  s.on(3).run('Dave is late', say(dave, 1n, alice), 'row:not_allowed@5')
  s.run('the rest is hers', say(carol, 10n, carol))
  return s
}
/** What is made can be laid at once, and what lies under terms destroyed by whoever may have it. */
function supplies(): Scenario {
  const w = world(), s = new Scenario('made and destroyed in rows', w.genesis)
  const [, row] = s.run('made, and put up for sale', { takes: [make(w.usd, 5n, alice), make(w.usd, 20n, alice, { laid: { terms: terms(w.gold, 1n, { per: 10n }), form: null } })] }).rows as [Uint8Array, Uint8Array]
  const gone = (n: bigint, ...more: Taking[]): Plan => ({ takes: [{ ...take(row, n, bob), to: { supply: w.usd.resourceId } }, ...more] })
  s.run('destroyed by somebody who pays nothing', gone(10n), 'row:underpaid@5')
  s.run('destroyed by somebody who pays', gone(10n, give(bob, w.gold, 1n, alice)))
  s.run('destroyed by their owner', { takes: [{ ...take(row, 10n, alice), to: { supply: w.usd.resourceId } }] })
  return s
}
/** `hold` and `capture` of the kit: who is paid has the money to themselves until the day, and the payer from then on. */
function holds(): Scenario {
  const w = world(), s = new Scenario('a hold', w.genesis)
  const place = () => { const [rowId] = s.run('held for Carol', hold({ from: alice.principalId, to: carol.principalId, sum: { resourceId: w.usd.resourceId, amount: 40n }, until: untilDay(3n * DAY_MS) })).rows as [Uint8Array]; return { rowId, row: s.lying(rowId)! } }
  const one = place(), two = place(), part = (n: bigint, who: Signer, to = who): Plan => ({ takes: [take(one.rowId, n, who, to)] })
  s.run('had back early by the payer', handBack(one, alice.principalId), nobody)
  s.run('returned by somebody else', handBack(one, dave.principalId), nobody)
  s.run('for somebody else than the payee', part(5n, carol, dave), nobody)
  s.run('captured in part, and the rest goes back', capture(one, carol.principalId, 15n))
  s.run('and nothing is left', part(1n, carol), 'row:absent@3')
  s.run('what went back is hers again', { takes: [give(alice, w.usd, 45n, bob)] })
  s.on(3).run('captured late', capture(two, carol.principalId, 40n), nobody)
  s.run('had back by the payer', handBack(two, alice.principalId))
  return s
}
/** Terms that name a thing which begins in the same deal: it lets go what lies there, by its program. */
function trust(): Scenario {
  const w = world(), s = new Scenario('in the hands of a thing', w.genesis), { usd, gold } = w
  const { things: [thing], rows: [row] } = s.run('laid', { asks: [tell(null)], takes: [give(alice, usd, 10n, alice, { terms: terms(gold, 0n, { by: { kind: 'ask', index: 0 }, bound: true }), form: null })] })
  const by = s.lying(row!)!.laid.terms.by
  if (by?.kind !== 'one' || toHex(by.principalId) !== toHex(thing!)) throw new Error('not filled in')
  const four = (speaker: Taking['by']): Plan => ({ signers: [dave.principalId], takes: [{ from: { rowId: row!, resourceId: usd.resourceId }, amount: 4n, by: speaker, to: bob.principalId }], once: { at: dave.principalId } })
  s.run('somebody says so in its name', four(thing!), 'row:not_signed@3', { edit: b => { b.signers = [dave.principalId] } })
  s.run('another thing says so', four(tell(fixed(41))), nobody)
  s.run('it lets four go', four(tell(thing!)))
  s.run('Alice wants the rest', { takes: [take(row!, 6n, alice)] }, nobody)
  s.on(40).run('and has it once the time is over', { takes: [take(row!, 6n, alice)] })
  return s
}
export const rowVectors = (): Scenario[] => [shapes(), shelf(), pieces(), ...loan(), fare(), supplies(), holds(), trust()]

/** A ledger and `length` deals on it that mostly make sense. A few forms come again and again, or nobody would ever pay in the right one. */
export function generatedDeals(seed: number, length: number): Scenario {
  const r = random(seed), w = world(), assets = [w.usd, w.gold]
  const s = new Scenario('deals ' + seed, { ...w.genesis, accounts: SIGNERS.flatMap(p => assets.map(a => has(p, a, 40n))) })
  const named = (filled = false): Named | null => r.chance(0.35) ? null : r.chance(0.3) && !filled ? layer : one(r.pick(SIGNERS))
  const someTerms = (): RowTerms => ({ by: named(), of: r.pick(assets).resourceId, least: BigInt(r.below(4)), per: r.chance(0.3) ? null : BigInt(1 + r.below(4)), only: r.chance(0.7) ? null : named(),
    from: BigInt(r.chance(0.8) ? 0 : r.below(length)), until: r.chance(0.5) ? days(1 + r.below(8)) : day(r.below(length)), bound: r.chance(0.25) })
  const forms = Array.from({ length: 3 }, someTerms), pay = (r: Random) => r.chance(0.3) ? r.pick(forms) : null
  let lying: Uint8Array[] = []
  s.on(1)
  for (let i = 0; i < length; i++) {
    const takes: Taking[] = [], signers = new Set([r.pick(SIGNERS)]), who = (p: Uint8Array) => SIGNERS.find(x => x.principalId.every((b, i) => b === p[i]))!
    if (r.chance(0.6) || !lying.length) {
      const from = r.pick(SIGNERS)
      signers.add(from)
      takes.push({ ...give(from, r.pick(assets), BigInt(1 + r.below(8)), r.chance(0.7) ? from : r.pick(SIGNERS)), ...(r.chance(0.9) ? { laid: { terms: r.chance(0.3) ? r.pick(forms) : someTerms(), form: pay(r) } } : {}) })
    }
    for (const id of r.some(lying, 2)) {
      const { owner, amount, laid: { terms: t, form } } = s.lying(id)!, seller = who(owner)
      const speaker = r.chance(0.2) ? seller : t.by?.kind === 'one' && r.chance(0.9) ? who(t.by.principalId) : r.pick(SIGNERS)
      if (r.chance(0.95)) signers.add(speaker)
      const to = r.chance(0.15) ? seller : t.only?.kind === 'one' && r.chance(0.9) ? who(t.only.principalId) : r.pick(SIGNERS)
      const n = BigInt(1 + r.below(Number(amount) + (r.chance(0.1) ? 1 : 0)))
      takes.push({ ...take(id, n, speaker, to), ...(r.chance(0.06) || speaker === seller && r.chance(0.3) ? { laid: { terms: r.pick(forms), form: null } } : {}) })
      const due = (n + t.per! - 1n) / t.per! * t.least - (r.chance(0.1) ? 1n : 0n)
      if (due < 1n || (speaker === seller || to === seller) && r.chance(0.7)) continue
      const buyer = r.chance(0.9) ? r.pick(SIGNERS.filter(x => x !== seller)) : seller
      signers.add(buyer)
      // In the form they wrote, but for a slip; one that itself takes back something unfree is no form at all
      const laid = form && r.chance(0.92) ? { terms: form, form: r.chance(0.1) ? r.pick(forms) : null } : null
      takes.push({ from: { owner: buyer.principalId, resourceId: t.of }, amount: due, to: seller.principalId, by: buyer.principalId, laid })
    }
    const wants = r.chance(0.1) ? [{ by: r.pick(SIGNERS).principalId, of: r.pick(assets).resourceId, amount: BigInt(1 + r.below(4)), form: pay(r) }] : []
    const laid = s.run('deal', { takes, wants, once: { at: [...signers][0]!.principalId } }, null, signs(...signers)).rows
    lying = [...lying, ...laid].filter(id => s.lying(id))
    if (r.chance(0.4)) s.now += DAY_MS
  }
  return s
}

import { type Laying, type Named, type RowTerms } from '@chronolog-ledger/core'
import { accountOf, capture, hold, handBack, untilDay, DAY_MS, type IntentPlan, type RowFrom, type Signer, type Taking } from '@chronolog-ledger/kit'
import { counting, world } from './ledger-scenarios.js'
import { alice, bob, by, carol, dave, destroy, encode, fixed, has, make, random, Scenario, SIGNERS, type Asset, type Random } from './ledger-fixtures.js'

/** Rows (Spec 17 §2): each reason for which a deal is none, beside a deal that differs from it in one thing, what rows are used for, and generated ones. */
const one = (who: Signer): Named => ({ kind: 'one', principalId: who.principalId }), layer: Named = { kind: 'layer' }
const days = (n: number): RowTerms['until'] => ({ kind: 'days', number: BigInt(n) }), day = (n: number): RowTerms['until'] => ({ kind: 'day', number: BigInt(n) })
/** At least `least` of `of` for each, from anybody, for 30 days. */
const terms = (of: Asset, least: bigint, more: Partial<RowTerms> = {}): RowTerms => ({ by: null, of: of.resourceId, least, per: 1n, only: null, from: 0n, until: days(30), bound: false, ...more })
const own = (who: Signer, of: Asset): RowFrom => ({ owner: who.principalId, resourceId: of.resourceId })
const give = (from: Signer, of: Asset, amount: bigint, to: Signer, laid?: Laying): Taking => ({ from: own(from, of), amount, to: to.principalId, ...(laid ? { laid } : {}) })
const take = (row: Uint8Array, amount: bigint, by: Signer, to = by): Taking => ({ from: { rowId: row }, amount, by: by.principalId, to: to.principalId })

function shapes(): Scenario {
  const w = world(), s = new Scenario('the form of rows', w.genesis), malformed = 'row:malformed@1', unread = 'codec:invalid_cbor@0'
  const send: IntentPlan = { ...by(alice), takes: [give(alice, w.usd, 10n, bob)] }
  const sale = (more: Partial<RowTerms>): IntentPlan => ({ ...by(alice), takes: [give(alice, w.usd, 10n, alice, { terms: terms(w.gold, 1n, more), form: null })] })
  const many = <T>(n: number, f: (i: number) => T) => Array.from({ length: n }, (_, i) => f(i))
  s.lay('a balance named twice', send, malformed, b => { b.rows.push(b.rows[0]!) })
  s.lay('a take of nothing', { ...send, takes: [give(alice, w.usd, 0n, bob)] }, malformed)
  s.lay('a take of more than there can be', { ...send, takes: [give(alice, w.usd, 1n << 128n, bob)] }, malformed)
  s.lay('a take from no row', send, malformed, b => { b.takes[0]!.row = 1 })
  const guard = { kind: 'ownedByPredicate' as const, predicateRef: counting.ref, paramsDigest: fixed(8), checkOnInit: false }, contract = [{ ownership: guard }], output = { kind: 'output' as const, index: 0 }
  s.lay('to a contract that is not made here', { ...send, takes: [{ ...give(alice, w.usd, 10n, bob), to: { output: 0 } }] }, malformed)
  s.lay('to an output that somebody owns', { ...send, takes: [{ ...give(alice, w.usd, 10n, bob), to: { output: 0 } }], outputs: [{ ownership: { kind: 'ownedByPrincipal', principalId: bob.principalId } }] }, malformed)
  s.lay('named in terms, and not made here', sale({ by: output }), malformed)
  s.lay('named in a form, which is written before anybody makes it', { ...sale({}), outputs: contract, takes: [give(alice, w.usd, 10n, alice, { terms: terms(w.gold, 1n), form: terms(w.gold, 1n, { only: output }) })] }, malformed)
  s.lay('named in a want', { ...send, outputs: contract, wants: [{ to: bob.principalId, of: w.usd.resourceId, amount: 1n, form: terms(w.gold, 1n, { by: output }) }] }, malformed)
  s.lay('destroyed under terms', { ...send, takes: [{ ...destroy(alice, w.usd, 1n), laid: { terms: terms(w.gold, 1n), form: null } }] }, malformed)
  s.lay('made and destroyed at once', { ...send, takes: [make(w.usd, 1n, { supply: w.usd.resourceId })] }, malformed)
  s.lay('for a contract that is made here to let go', { ...sale({ by: output, only: output }), outputs: contract })
  s.lay('a want of nothing', { ...send, wants: [{ to: alice.principalId, of: w.gold.resourceId, amount: 0n, form: null }] }, malformed)
  s.lay('33 rows', send, 'bounds:exceeded@1', b => { b.rows = many(33, i => ({ kind: 'row', rowId: fixed(i) })) })
  s.lay('33 takes', send, 'bounds:exceeded@1', b => { b.takes = many(33, () => b.takes[0]!) })
  s.lay('17 wants', send, 'bounds:exceeded@1', b => { b.wants = many(17, () => ({ to: alice.principalId, of: w.gold.resourceId, amount: 1n, form: null })) })
  s.lay('for each 0', sale({ per: 0n }), unread)
  s.lay('for 0 days', sale({ until: days(0) }), unread)
  s.lay('for more than a hundred years', sale({ until: days(36_526) }), unread)
  s.lay('for a hundred years', sale({ until: days(36_525) }))
  s.lay('for ever', sale({ until: { kind: 'day', number: 2n ** 64n - 1n } }))
  s.lay('at a price nobody can pay', sale({ least: 2n ** 256n - 1n, per: 2n ** 256n - 1n }))
  s.lay('a payment', send)
  return s
}

function shelf(): Scenario {
  const w = world(), s = new Scenario('a shelf', w.genesis), nobody = 'row:not_allowed@4', little = 'row:underpaid@4'
  const buy = (row: Uint8Array, n: bigint, price: bigint, more: readonly Taking[] = []): IntentPlan => ({ ...by(alice), takes: [take(row, n, alice), give(alice, w.usd, price, bob), ...more] })
  s.on(3).lay('from a row that is none', buy(fixed(9), 1n, 5n), 'row:absent@3')
  const [row] = s.lay('Bob lays 5 of his 7, at least 5 each', { ...by(bob), takes: [give(bob, w.gold, 5n, bob, { terms: terms(w.usd, 5n, { from: 4n }), form: null })] }) as [Uint8Array]
  s.lay('before it begins', buy(row, 2n, 10n), nobody)
  s.on(4).lay('for less', buy(row, 2n, 9n), little)
  s.lay('for nothing', { ...by(alice), takes: [take(row, 1n, alice)] }, little)
  s.lay('paid to somebody else', { ...by(alice), takes: [take(row, 2n, alice), give(alice, w.usd, 10n, carol)] }, little)
  s.lay('paid with what is his own', { ...by(alice, bob), takes: [take(row, 2n, alice), give(bob, w.gold, 2n, bob)] }, little)
  s.lay('more than there is', buy(row, 6n, 30n), 'row:too_little@4')
  s.lay('more than there is, in two takes', buy(row, 3n, 30n, [take(row, 3n, alice)]), 'row:too_little@4')
  s.lay('on the word of somebody who does not sign', { ...by(alice), takes: [take(row, 2n, carol, alice), give(alice, w.usd, 10n, bob)] }, 'row:not_signed@3')
  s.lay('with a payment that somebody else owns', { ...by(alice), takes: [take(row, 2n, alice), { ...give(carol, w.usd, 10n, bob), by: alice.principalId }] }, nobody)
  s.lay('more than the buyer has', buy(row, 2n, 101n), 'row:too_little@4')
  s.lay('with terms put on what is not hers', { ...by(alice), takes: [{ ...take(row, 2n, alice), laid: { terms: terms(w.usd, 0n), form: null } }, give(alice, w.usd, 10n, bob)] }, nobody)
  s.lay('handed back by a stranger', { ...by(alice), takes: [take(row, 2n, alice, bob)] }, nobody)
  s.lay('wanting more than she gets', { ...buy(row, 2n, 10n), wants: [{ to: alice.principalId, of: w.gold.resourceId, amount: 3n, form: null }] }, little)
  s.lay('two for ten, as she wants', { ...buy(row, 2n, 10n), wants: [{ to: alice.principalId, of: w.gold.resourceId, amount: 2n, form: null }] })
  s.lay('Bob takes one back', { ...by(bob), takes: [take(row, 1n, bob)] })
  s.on(33).lay('once it is over', buy(row, 1n, 5n), nobody)
  s.lay('Bob takes the rest', { ...by(bob), takes: [take(row, 2n, bob)] })
  s.lay('from what is gone', { ...by(bob), takes: [take(row, 1n, bob)] }, 'row:absent@3')
  return s
}

function pieces(): Scenario {
  const w = world(), s = new Scenario('pieces', w.genesis)
  const lay = (name: string, more: Partial<RowTerms>) => s.lay(name, { ...by(bob), takes: [give(bob, w.gold, 3n, bob, { terms: terms(w.usd, 5n, more), form: null })] })[0]!
  const buy = (row: Uint8Array, prices: bigint, ...n: bigint[]): IntentPlan => ({ ...by(alice), takes: [...n.map(n => take(row, n, alice)), give(alice, w.usd, prices, bob)] })
  const pairs = lay('5 for each 2', { per: 2n }), whole = lay('5 for all of it', { per: null })
  s.lay('three are two pieces', buy(pairs, 9n, 3n), 'row:underpaid@4')
  s.lay('rounded once, not for each take', buy(pairs, 10n, 1n, 1n, 1n))
  s.lay('one of a whole costs as much as all', buy(whole, 4n, 1n), 'row:underpaid@4')
  s.lay('the whole', buy(whole, 5n, 3n))
  return s
}

/** The watch of the examples is a piece of gold. */
function loan(): Scenario[] {
  const w = world(), s = new Scenario('a loan against a pledge', w.genesis), little = 'row:underpaid@4', nobody = 'row:not_allowed@4'
  // Only whoever lays the pledge may have it back, for 11, within 90 days
  const back = (more: Partial<RowTerms> = {}): RowTerms => terms(w.usd, 11n, { by: layer, only: layer, until: days(90), bound: true, ...more })
  const [offer] = s.lay('Alice offers 10 for a watch', { ...by(alice), takes: [give(alice, w.usd, 10n, alice, { terms: terms(w.gold, 1n, { per: null, until: day(50) }), form: back() })] }) as [Uint8Array]
  const pledge = (laid: Laying | null, more: Partial<Taking> = {}): IntentPlan => ({ ...by(bob), takes: [take(offer, 10n, bob), { ...give(bob, w.gold, 1n, alice), laid, ...more }] })
  s.on(5).lay('a watch without terms', pledge(null), little)
  s.lay('on easier terms', pledge({ terms: back({ least: 1n }), form: null }), little)
  s.lay('the same day, said otherwise', pledge({ terms: back({ until: day(95) }), form: null }), little)
  s.lay('himself by name', pledge({ terms: back({ by: one(bob) }), form: null }), little)
  s.lay('with terms that take something else back', pledge({ terms: back(), form: terms(w.usd, 1n) }), little)
  const [, watch] = s.lay('Bob pledges his', pledge({ terms: back(), form: null })) as [Uint8Array, Uint8Array]
  const row = s.lying(watch)!
  if (row.laid.terms.until.number !== 95n || row.laid.terms.by?.kind !== 'one') throw new Error('not filled in')
  const get = (n: bigint, who = bob): IntentPlan => ({ ...by(who), takes: [take(watch, 1n, who), give(who, w.usd, n, alice)] })
  s.lay('Alice wants it for herself', { ...by(alice), takes: [take(watch, 1n, alice)] }, nobody)
  s.lay('Carol wants it', get(11n, carol), nobody)
  s.lay('Bob hands it to Carol', { ...by(bob, carol), takes: [take(watch, 1n, bob, carol), give(carol, w.usd, 11n, alice)] }, nobody)
  s.lay('Carol gives Bob what is missing', { ...by(carol), takes: [give(carol, w.usd, 5n, bob)] })
  const paid = s.branch('paid'), kept = s.branch('kept')
  paid.on(94).lay('for less', get(10n), little)
  paid.lay('Bob has it back', get(11n))
  kept.on(95).lay('too late', get(11n), nobody)
  kept.lay('Alice keeps it', { ...by(alice), takes: [take(watch, 1n, alice)] })
  return [s, paid, kept]
}

/** A row named by whoever may let it go may be handed back by them, early, and for nothing. */
function fare(): Scenario {
  const w = world(), s = new Scenario('a fare', w.genesis), free = terms(w.usd, 0n, { by: one(dave), only: one(alice), until: days(3), bound: true })
  const [row] = s.lay('Alice pays Carol, with a way back', { ...by(alice), takes: [give(alice, w.usd, 20n, carol, { terms: free, form: null })] }) as [Uint8Array]
  const say = (who: Signer, n: bigint, to: Signer): IntentPlan => ({ ...by(who), takes: [take(row, n, who, to)] })
  s.lay('Carol has it before the day', say(carol, 20n, carol), 'row:not_allowed@4')
  s.lay('Dave takes it for himself', say(dave, 20n, dave), 'row:not_allowed@4')
  s.lay('Dave gives a part back', say(dave, 5n, alice))
  s.lay('Dave leaves some with Carol for good', say(dave, 5n, carol))
  s.on(3).lay('Dave is late', say(dave, 1n, alice), 'row:not_allowed@4')
  s.lay('the rest is hers', say(carol, 10n, carol))
  return s
}
/** What is made can be laid at once, and what lies under terms destroyed by whoever may have it. */
function supplies(): Scenario {
  const w = world(), s = new Scenario('made and destroyed in rows', w.genesis), mint = { mint: w.mint }
  const [, row] = s.lay('made, and put up for sale', { ...by(alice), refs: [w.mint], takes: [make(w.usd, 5n, alice, mint), make(w.usd, 20n, alice, { ...mint, laid: { terms: terms(w.gold, 1n, { per: 10n }), form: null } })] }) as [Uint8Array, Uint8Array]
  const gone = (n: bigint, ...more: Taking[]): IntentPlan => ({ ...by(bob), takes: [{ ...take(row, n, bob), to: { supply: w.usd.resourceId } }, ...more] })
  s.lay('destroyed by somebody who pays nothing', gone(10n), 'row:underpaid@4')
  s.lay('destroyed by somebody who pays', gone(10n, give(bob, w.gold, 1n, alice)))
  s.lay('destroyed by their owner', { ...by(alice), takes: [{ ...take(row, 10n, alice), to: { supply: w.usd.resourceId } }] })
  return s
}
/** `hold` and `capture` of the kit: who is paid has the money to themselves until the day, and the payer from then on. */
function holds(): Scenario {
  const w = world(), s = new Scenario('a hold', w.genesis), nobody = 'row:not_allowed@4'
  const place = () => { const [rowId] = s.lay('held for Carol', hold({ from: alice.principalId, to: carol.principalId, sum: { resourceId: w.usd.resourceId, amount: 40n }, until: untilDay(3n * DAY_MS) })) as [Uint8Array]; return { rowId, row: s.lying(rowId)! } }
  const one = place(), two = place(), part = (n: bigint, who: Signer, to = who): IntentPlan => ({ ...by(who), takes: [take(one.rowId, n, who, to)] })
  s.lay('had back early by the payer', handBack(one, alice.principalId), nobody)
  s.lay('returned by somebody else', handBack(one, dave.principalId), nobody)
  s.lay('for somebody else than the payee', part(5n, carol, dave), nobody)
  s.lay('captured in part, and the rest goes back', capture(one, carol.principalId, 15n))
  s.lay('and nothing is left', part(1n, carol), 'row:absent@3')
  s.lay('what went back is hers again', { ...by(alice), takes: [give(alice, w.usd, 45n, bob)] })
  s.on(3).lay('captured late', capture(two, carol.principalId, 40n), nobody)
  s.lay('had back by the payer', handBack(two, alice.principalId))
  return s
}
/** Terms that name a contract made in the same deal: it lets go what lies there, by its program. */
function trust(): Scenario {
  const w = world(), s = new Scenario('in the hands of a contract', w.genesis), { usd, gold } = w
  const guard = { kind: 'ownedByPredicate' as const, predicateRef: counting.ref, paramsDigest: fixed(8), checkOnInit: false }
  const [row] = s.lay('laid', { ...by(alice), outputs: [{ ownership: guard, datum: encode({ _unit: true }) }], takes: [give(alice, usd, 10n, alice, { terms: terms(gold, 0n, { by: { kind: 'output', index: 0 }, bound: true }), form: null })] }) as [Uint8Array]
  const { terms: t } = s.lying(row)!.laid
  if (t.by?.kind !== 'one') throw new Error('not filled in')
  const named = t.by.principalId, object = s.outputs[0]!
  const ask = (count: bigint | null, more: Partial<IntentPlan> = {}): IntentPlan => ({ ...by(dave), refs: [object], takes: [{ from: { rowId: row }, amount: 4n, by: named, to: bob.principalId, ...(count === null ? {} : { redeemer: encode(count) }) }], ...more })
  if (Buffer.compare(accountOf(object), named)) throw new Error('somebody else')
  s.lay('nobody asks it', ask(null, { refs: [] }), 'row:not_signed@3')
  s.lay('it refuses', ask(1n), 'predicate:rejected(7)@5')
  s.lay('it lets four go', ask(0n))
  s.lay('Alice wants the rest', { ...by(alice), takes: [take(row, 6n, alice)] }, 'row:not_allowed@4')
  s.on(40).lay('and has it once the time is over', { ...by(alice), takes: [take(row, 6n, alice)] })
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
    const takes: Taking[] = [], signers = new Set(r.some(SIGNERS, 1)), who = (p: Uint8Array) => SIGNERS.find(x => x.principalId.every((b, i) => b === p[i]))!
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
      takes.push({ from: { owner: buyer.principalId, resourceId: t.of }, amount: due, to: seller.principalId, laid })
    }
    const wants = r.chance(0.1) ? [{ to: r.pick(SIGNERS).principalId, of: r.pick(assets).resourceId, amount: BigInt(1 + r.below(4)), form: pay(r) }] : []
    const laid = s.lay('deal', { ...by(...signers), takes, wants }, null)
    lying = [...lying, ...laid].filter(id => s.lying(id))
    if (r.chance(0.4)) s.now += DAY_MS
  }
  return s
}

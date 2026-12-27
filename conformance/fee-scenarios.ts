import type { EntryPays, Fees } from '@chronolog-ledger/core'
import { seatOf, type Person } from '@chronolog-ledger/ledger-program/world'
import { world } from './ledger-scenarios.js'
import { alice, answer, bob, carol, dave, encode, fixed, give, has, random, Scenario, tell, type Plan, type Right, type StepOptions } from './ledger-fixtures.js'

/** Who pays for the work of an entry (Spec 20 §2.5): each way to be refused, what a member has for nothing, and what stays of a refused entry. */
const DAY = 86_400_000n, WEEK = 7n * DAY, SEAT = 7, COHORT = 4, NO_END = 0xffffffff
const TILL = fixed(43)

/** The log's list of members with one person in it, as an entry shows it to the ledger. */
function member(who: Person, throughMs: bigint, more: { readonly audience?: string; readonly ends?: number; readonly number?: number; readonly cohort?: string } = {}): { readonly right: Right; readonly opens: { slots: Uint8Array; until: number; cohort: number } } {
  const { record, slots } = seatOf(who), path = (...steps: (string | number)[]) => steps.map(s => typeof s === 'string' ? { kind: 'text' as const, value: s } : { kind: 'index' as const, value: BigInt(s) })
  return { opens: { slots, until: who.until, cohort: who.cohort }, right: [throughMs, [
    { path: path('seats', more.number ?? who.seat), taken: null, value: record },
    { path: path('audience', more.audience ?? 'writer', 'cohorts', more.cohort ?? String(who.cohort)), taken: null, value: encode(more.ends ?? NO_END) }]] }
}
export function fees(): Scenario[] {
  const w = world(), price = 3n
  const genesis = { ...w.genesis, accounts: [...w.genesis.accounts ?? [], has(dave, w.usd, 1_000_000_000n)] }
  const rule = (units: bigint | null): Fees => ({ to: TILL, asset: w.usd.resourceId, price, share: units === null ? null : { units, lastsMs: WEEK, audience: 'writer', windowMs: DAY } })
  const free = 'accepted', plan: Plan = { takes: [give(alice, w.usd, 1n, bob)] }, much = 10n ** 12n
  const pays = (most: bigint, seat: EntryPays['seat'] = null, by = dave): EntryPays => ({ by: by.principalId, most, seat })
  /** Dave enters what others signed, and pays. */
  const entered = (p: EntryPays | undefined, more: StepOptions = {}): StepOptions => ({ author: dave.principalId, ...(p ? { pays: p } : {}), ...more })
  const start = (name: string, f: Fees | null) => { const s = new Scenario('fees, ' + name, genesis, { fees: f }); s.now = 100n * DAY; return s }

  const none = start('of a ledger that takes none', null)
  none.run('a payment', plan, free, entered(undefined))
  none.run('that offers one all the same', plan, 'fee:not_taken@1', entered(pays(much)))
  none.run('that shows who is a member', plan, 'fee:not_taken@1', entered(undefined, { right: [none.now, []] }))

  const s = start('of whoever writes the entry', rule(null))
  s.run('that offers none', plan, 'fee:not_offered@1', entered(undefined))
  s.run('out of the money of somebody else', plan, 'fee:not_by_author@1', entered(pays(much, null, alice)))
  s.run('of nobody', plan, 'fee:not_by_author@1', { pays: pays(much) })
  s.run('a shop pays for its customer', plan, free, entered(pays(much)))
  const { fuel } = s.last!
  s.run('for a little less than it costs', plan, 'fee:above_most@1', entered(pays(fuel * price - 1n)))
  s.run('for just what it costs', plan, free, entered(pays(fuel * price)))
  s.run('more than there is', plan, 'fee:not_covered@1', { author: carol.principalId, pays: pays(much, null, carol) })
  s.run('a seat, where nobody has a share', plan, free, entered(pays(much, { opens: null, number: SEAT })))
  s.run('it is not signed, which costs', plan, 'auth:invalid_signature@2', entered(pays(much), { tamper: i => ({ ...i, signatures: i.signatures.map(() => new Uint8Array(3309)) }) }))
  s.run('there is too little, which costs', { takes: [give(alice, w.usd, 1n << 100n, bob)] }, 'row:too_little@5', entered(pays(much)))
  s.run('a program says no, which costs', { signers: [alice.principalId], asks: [tell(null, {}, { input: () => answer({ no: 3 }) })] }, 'ask:no(3)@4', entered(pays(much)))
  s.run('too late, which costs nothing', plan, 'bounds:over@1', entered(pays(much), { edit: b => { b.validUntilMs = 1n } }))
  const again = { ...plan, once: { id: s.body(plan).once.id } }
  s.run('once', again, free, entered(pays(much)))
  s.run('and again, which costs nothing', again, 'once:done@1', entered(pays(much)))
  s.run('it pays itself for its own payment', { takes: [give(dave, w.usd, 5n, alice)] }, free, entered(pays(much)))
  s.run('more than anybody can have', plan, 'codec:invalid_cbor@0', entered(pays(1n << 128n)))

  const self = start('to whoever pays them', { ...rule(null), to: dave.principalId })
  self.run('it comes back', plan, free, entered(pays(much)))
  self.run('and has to be there', plan, 'fee:not_covered@1', { author: dave.principalId, pays: pays(10n ** 30n), binding: { fees: { ...rule(null), to: dave.principalId, price: 10n ** 9n } } })
  const taking = start('into an account that the entry looks at', { ...rule(null), to: alice.principalId })
  taking.run('who gives some gets some', plan, free, entered(pays(much)))
  taking.run('and gets it, too, where that fails', { takes: [give(alice, w.usd, 1n << 100n, bob)] }, 'row:too_little@5', entered(pays(much)))

  const m = start('with a share for members', rule(80_000n)), person: Person = { seat: SEAT, devices: [dave.principalId], cohort: COHORT, until: NO_END, device: dave.principalId }
  const it = member(person, m.now), seat = (opens: typeof it.opens | null = null, number = SEAT) => ({ opens, number }), nothingToPay = 'fee:above_most@1', unshown = 'fee:right_not_shown@1'
  m.run('that the ledger does not know yet', plan, nothingToPay, entered(pays(0n, seat())))
  m.run('who shows it', plan, free, entered(pays(0n, seat(it.opens)), { right: it.right }))
  m.run('and need not again', plan, free, entered(pays(0n, seat())))
  m.run('also for what is refused', { takes: [give(alice, w.usd, 1n << 100n, bob)] }, 'row:too_little@5', entered(pays(0n, seat())))
  m.run('of another person', plan, nothingToPay, entered(pays(0n, seat(null, 8))))
  m.run('until it is used up', { ...plan, asks: [tell(null, {}, { units: 20_000 })] }, nothingToPay, entered(pays(0n, seat())))
  m.run('and pays for the rest', { ...plan, asks: [tell(null, {}, { units: 20_000 })] }, free, entered(pays(much, seat())))
  m.run('or for all of it, without a share', plan, free, entered(pays(much)))
  m.now += DAY
  m.run('on the next day again', plan, free, entered(pays(0n, seat())))
  m.now = 107n * DAY
  m.run('at the last moment', plan, free, { ...entered(pays(0n, seat())), time: 107n * DAY })
  m.run('and no longer', plan, nothingToPay, entered(pays(0n, seat())))
  m.run('nor by the old word', plan, nothingToPay, entered(pays(0n, seat(it.opens)), { right: it.right }))
  m.run('and pays from then on', plan, free, entered(pays(much, seat())))
  const anew = member(person, m.now)
  m.run('until it is shown anew', plan, free, entered(pays(0n, seat(anew.opens)), { right: anew.right }))

  const x = start('and what shows no member', rule(80_000n)), at = x.now, right = member(person, at)
  const wrong = (name: string, p: EntryPays, shows: Right | undefined, code = unshown) => { x.run(name, plan, code, entered(p, shows ? { right: shows } : {})) }
  const opened = (of: typeof it, number = SEAT) => pays(much, seat(of.opens, number))
  wrong('slots without rows', opened(right), undefined)
  wrong('rows without slots', pays(much, seat()), right.right)
  wrong('no rows', opened(right), [at, []])
  wrong('one row', opened(right), [at, right.right[1].slice(0, 1)])
  wrong('another audience', opened(right), member(person, at, { audience: 'reader' }).right)
  wrong('another cohort', opened(right), member(person, at, { cohort: '5' }).right)
  wrong('a cohort written in another way', opened(right), member(person, at, { cohort: '04' }).right)
  wrong('another seat than it says', opened(right, 8), right.right)
  wrong('a seat that stands elsewhere', opened(right), member(person, at, { number: 8 }).right)
  wrong('no seat there', opened(right), [at, [{ ...right.right[1][0]!, value: null }, right.right[1][1]!]])
  const others = member({ ...person, devices: [bob.principalId], device: bob.principalId }, at)
  wrong('the seat of somebody else', opened(others), others.right)
  wrong('their own slots in the seat of somebody else', opened(right), others.right)
  wrong('slots that are none', pays(much, seat({ ...right.opens, slots: new Uint8Array(200) })), right.right)
  wrong('one slot', pays(much, seat({ ...right.opens, slots: right.opens.slots.slice(0, 101) })), right.right)
  wrong('more bytes than two slots can have', pays(much, seat({ ...right.opens, slots: new Uint8Array(714) })), right.right, 'codec:invalid_cbor@0')
  wrong('a longer time than the slot says', pays(much, seat({ ...right.opens, until: 5 })), right.right)
  const over = Number(at / 60_000n) - 1, ended = member({ ...person, until: over }, at)
  const unpaid = (name: string, of: typeof it) => { x.run(name, plan, nothingToPay, entered(pays(0n, seat(of.opens)), { right: of.right })) }
  unpaid('somebody whose time is over', ended)
  unpaid('in a cohort whose time is over', member(person, at, { ends: over }))
  unpaid('by what was known a week ago', member(person, at - WEEK - 1n))
  x.run('who pays for that', plan, free, entered(pays(much, seat(ended.opens)), { right: ended.right }))
  // One of several devices, further down in a larger tree
  const devices = [alice, bob, carol, dave].map(d => d.principalId).concat([fixed(90)]).sort(Buffer.compare), several = member({ ...person, devices }, at)
  x.run('one of five devices', plan, free, entered(pays(0n, seat(several.opens)), { right: several.right }))

  return [none, s, self, taking, m, x]
}

/** Entries of several people over some days, at a price or out of a share, of which some can't pay, say too little or were never shown. */
export function generatedFees(seed: number, length: number): Scenario {
  const r = random(seed), w = world(), people = [alice, bob, carol, dave], units = r.pick([null, 30_000n, 100_000n])
  const fees: Fees = { to: r.pick([TILL, alice.principalId, dave.principalId]), asset: w.usd.resourceId, price: r.pick([1n, 7n]), share: units === null ? null : { units, lastsMs: 2n * DAY, audience: 'writer', windowMs: DAY } }
  const s = new Scenario('generated fees ' + seed, { ...w.genesis, accounts: [...w.genesis.accounts ?? [], ...[bob, dave].map(p => has(p, w.usd, BigInt(r.below(400_000))))] }, { fees })
  s.now = 50n * DAY
  for (let i = 0; i < length; i++) {
    if (r.chance(0.2)) s.now += BigInt(r.below(Number(DAY)))
    const who = r.pick(people), from = r.pick(people), number = r.below(2), seated = r.chance(0.7), shows = seated && r.chance(0.4)
    const device = r.chance(0.8) ? who.principalId : from.principalId, until = r.chance(0.8) ? NO_END : Number(s.now / 60_000n) + r.below(3) - 1
    const person = member({ seat: number, devices: [device], cohort: COHORT, until, device }, s.now - BigInt(r.below(3)) * DAY)
    const pays: EntryPays = { by: r.chance(0.95) ? who.principalId : from.principalId, most: r.pick([0n, 5_000n, 10n ** 6n, 10n ** 6n, 10n ** 6n]), seat: seated ? { number, opens: shows ? person.opens : null } : null }
    s.run('entry ' + i, { takes: [give(from, w.usd, BigInt(1 + r.below(60)), r.pick(people))] }, null, { author: who.principalId, ...(r.chance(0.97) ? { pays } : {}), ...(shows ? { right: person.right } : {}) })
  }
  return s
}

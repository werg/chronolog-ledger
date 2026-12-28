import { codec, Codec, equalBytes, utf8, type Of } from '@chronolog-ledger/core'
import type { Speaking } from './account.js'
import { accountOf, type Sum } from './accounts.js'
import { newContract, type Asking, type Giving, type IntentPlan, type Party } from './intent.js'
import { fromLane, piecesCost } from './sums.js'

/**
 * Something set aside (`crates/contracts/terms`, Spec 17 §2): an account for itself, which takes all of it in when it begins and lets it go only as its first
 * words say. A purse, a hold, a deposit, an offer, an order, a loan against a pledge: they differ only in those words. Its id is known beforehand, so it can be
 * named before it holds anything.
 */
const { amount, choice, flag, id, list, nullable, oneOf, record, u64 } = codec

/** At least `least` of `of` for each begun `per` of what is taken, or for the whole. `as`: paid into an account of this kind that begins so. */
export interface Price { readonly of: Uint8Array; readonly least: bigint; readonly per: bigint | null; readonly as: Form | null }
/** Until when others have it: a time, or so long from when it begins. */
export interface Until { readonly kind: 'at' | 'for'; readonly ms: bigint }
/** No more than `amount` in each `ms`. */
export interface Period { readonly ms: bigint; readonly amount: bigint }
interface Rest {
  /** On whose word besides the owner's, who isn't among them. At most 16. Null: anybody's. */
  readonly takers: readonly Uint8Array[] | null
  /** Where alone it goes, besides back. */
  readonly to: Uint8Array | null
  readonly price: Price | null
  readonly period: Period | null
  /** The first moment at which others may take. */
  readonly fromMs: bigint
  readonly until: Until | null
  /** Whether its owner waits for `until`. */
  readonly bound: boolean
}
/** The first words of the account that a price is paid into. `payer`: its taker, and where alone it goes, is whoever pays. */
export interface Form extends Rest { readonly payer: boolean }
export interface Terms extends Rest {
  /** Whose it is: who is paid for it, and whom what goes back reaches. */
  readonly owner: Uint8Array
  readonly of: Uint8Array
  readonly amount: bigint
  /** What it is for: an order, a booking, the offer that it pays for. */
  readonly reference: Uint8Array | null
}

/** A form holds a price that holds a form. */
const later = <T>(of: () => Codec<T>): Codec<T> => new Codec<T>(x => of().write(x), v => of().read(v))
const UntilAt = record({ kind: oneOf('at', 'for'), ms: u64 })
const PerPeriod = record({ ms: u64, amount })
const PriceOf: Codec<Price> = record({ of: id, least: amount, per: nullable(amount), as: nullable(later(() => FormOf)) })
const rest = { takers: nullable(list(id)), to: nullable(id), price: nullable(PriceOf), period: nullable(PerPeriod), fromMs: u64, until: nullable(UntilAt), bound: flag }
const FormOf: Codec<Form> = record({ ...rest, payer: flag })
export const Terms: Codec<Terms> = record({ ...rest, owner: id, of: id, amount, reference: nullable(id) })
/** What its program is asked. A take goes out in `parts`, on the word of the owner or a taker; `back` returns so much to the owner, on that of a taker. */
export const TermsAsk = choice({ take: { parts: list(record({ to: id, amount })), taker: nullable(id) }, back: { taker: nullable(id), amount } })
export type TermsAsk = Of<typeof TermsAsk>
/** What the program keeps under `TERMS_KEY` while something is left. */
export const Kept = record({ used: record({ all: amount, latest: amount, period: u64 }), terms: Terms, untilMs: nullable(u64) })
export type Kept = Of<typeof Kept>
export const TERMS_KEY = utf8('terms')

const open = { takers: null, to: null, price: null, period: null, fromMs: 0n, until: null, bound: false } as const
/** The terms with what isn't said left open: anybody's, to anybody, for nothing, at once, for good. */
export const said = (t: Pick<Terms, 'owner' | 'of' | 'amount'> & Partial<Terms>): Terms => ({ ...open, reference: null, ...t })
export const form = (f: Partial<Form>): Form => ({ ...open, payer: false, ...f })

export const DAY_MS = 86_400_000n
/** So many days from when it begins. */
export const forDays = (n: number | bigint): Until => ({ kind: 'for', ms: BigInt(n) * DAY_MS })
export const untilMs = (ms: bigint): Until => ({ kind: 'at', ms })

interface Laid { readonly owner: Uint8Array; readonly sum: Sum; readonly reference?: Uint8Array | null }
const laid = ({ owner, sum, reference = null }: Laid, rest: Partial<Terms>): Terms => said({ owner, of: sum.resourceId, amount: sum.amount, reference, ...rest })
/**
 * `to` may spend it until its owner takes it back, with `period` no more than so much in each stretch of that length, counted from 1970. With `only`, to them alone.
 * The money is put away for that. An allowance that leaves it where it is, is a right in an `account` (`account.ts`).
 */
export const purse = (t: Laid & { readonly to: Uint8Array; readonly until?: Until; readonly only?: Uint8Array; readonly period?: Period; readonly fromMs?: bigint }): Terms =>
  laid(t, { takers: [t.to], until: t.until ?? null, to: t.only ?? null, period: t.period ?? null, fromMs: t.fromMs ?? 0n })
/** Only `to` can have it, all or part, and it is its owner's again when the time is up. */
export const hold = (t: Laid & { readonly to: Uint8Array; readonly until: Until }): Terms => laid(t, { takers: [t.to], to: t.to, until: t.until, bound: true })
/**
 * Put up for whoever pays the price, whole or in pieces of `per`. What is not sold stays the seller's. `as`: the price is paid into an account that begins so,
 * such as a pledge that only its owner may redeem.
 */
export const sale = (t: Laid & { readonly price: Sum; readonly per?: bigint; readonly only?: Uint8Array; readonly until?: Until; readonly fromMs?: bigint; readonly as?: Form; readonly period?: Period }): Terms =>
  laid(t, { price: { of: t.price.resourceId, least: t.price.amount, per: t.per ?? null, as: t.as ?? null }, to: t.only ?? null, until: t.until ?? null, fromMs: t.fromMs ?? 0n, period: t.period ?? null })

/** An account for something set aside: where it lies and on which terms. */
export interface Aside extends Asking { readonly terms: Terms }
export const aside = (program: Uint8Array, terms: Terms, salt?: Uint8Array): Aside => ({ ...newContract(program, Terms.encode(terms), salt), terms })

/** Set it aside: `from` pays all of it in. It takes it in as a price that others pay it, also where `from` speaks by a right whose gives are owed. */
export const setAside = (a: Aside, from: Party): IntentPlan => ({ asks: [a], gives: [{ from: { owner: from, resourceId: a.terms.of }, amount: a.terms.amount, to: a, owed: false }] })

/** An account that stands, and what lies there now. */
export interface Lot { readonly aside: Aside; readonly has: bigint; /** When others' time is up (`Terms.until`, counted out). */ readonly untilMs: bigint | null }
/** `kept`: what the program at `at` keeps under `TERMS_KEY` (`LedgerSession.stateOf`). */
export function lot(program: Uint8Array, at: Uint8Array, kept: Uint8Array): Lot {
  const { terms, used, untilMs } = Kept.decode(kept)
  return { aside: { at, program, input: null, terms }, has: terms.amount - used.all, untilMs }
}
/** Somebody's word: their own signature, or what their account says. */
export const speaking = (p: Party): Speaking => p instanceof Uint8Array ? { signers: [p] } : { accounts: [p] }

/** What taking `n` costs: nothing for the owner, and else each begun piece in full. */
export const costOf = ({ price, amount: all }: Terms, n: bigint): bigint => price ? piecesCost(n, price.per ?? all, price.least) : 0n

/** The account that a price in a form is paid into, for `taker` to take `n`. */
export function paidInto(a: Aside, n: bigint, taker: Uint8Array | null, salt?: Uint8Array): Aside {
  const { price, owner } = a.terms, f = price?.as
  if (!price || !f) throw new TypeError('terms: its price is paid to the owner')
  if (f.payer && !taker) throw new TypeError('terms: say who pays')
  const { payer, takers, to, ...others } = f
  return aside(a.program, { ...others, takers: payer ? [taker!] : takers, to: payer ? taker : to, owner, of: price.of, amount: costOf(a.terms, n), reference: a.at }, salt)
}

export interface Take {
  /** Whose word takes it: one of the takers, or the owner. Null: nobody's, where anybody may. */
  readonly taker?: Uint8Array | null
  /** Where it goes. By default to the owner where they are the taker, else where the terms say, or else to the taker. */
  readonly to?: Uint8Array | Asking
  /** How the taker speaks: who signs, and which accounts agree. */
  readonly by?: Speaking
  /** Who pays the price. By default the taker. */
  readonly payer?: Party
  /** The account that the price is paid into, where the terms give a form (`paidInto`). */
  readonly into?: Aside
  /** Parts of the same take that go elsewhere, beside the `n` that go to `to`: what is over, for whoever fitted two offers together. One price for all. */
  readonly also?: readonly { readonly to: Uint8Array | Asking; readonly amount: bigint }[]
}
const asked = (a: Aside, ask: TermsAsk, to: readonly Uint8Array[], by: Speaking): Asking =>
  ({ ...a, first: null, input: TermsAsk.encode(ask), from: [{ owner: a.at, resourceId: a.terms.of }], pays: to.map(to => ({ of: a.terms.of, to })), signers: by.signers ?? [], after: by.accounts ?? [] })

const partsOf = (a: Aside, n: bigint, how: Take): { readonly to: Uint8Array | Asking; readonly amount: bigint }[] => {
  if (n <= 0n) throw new TypeError('terms: amount')
  // The owner takes to themselves unless they say otherwise; where the terms name a place, others go there
  const to = how.to ?? (how.taker && equalBytes(how.taker, a.terms.owner) ? how.taker : a.terms.to ?? how.taker)
  if (!to) throw new TypeError('terms: say where it goes')
  return [{ to, amount: n }, ...how.also ?? []]
}
/** The take alone, without what pays for it: for whoever pays it otherwise, such as with what they take from another one in the same plan. */
export function asksFor(a: Aside, n: bigint, how: Take = {}): Asking {
  const parts = partsOf(a, n, how).map(p => ({ to: accountOf(p.to), amount: p.amount }))
  return asked(a, { kind: 'take', taker: how.taker ?? null, parts }, parts.map(p => p.to), how.by ?? {})
}
/** Take `n` of it, and pay for it in the same plan what its terms ask. */
export function takeAside(a: Aside, n: bigint, how: Take = {}): IntentPlan {
  const { terms: t } = a, taker = how.taker ?? null, parts = partsOf(a, n, how)
  const there = [asksFor(a, n, how), ...parts.flatMap(p => p.to instanceof Uint8Array ? [] : [p.to])]
  if (!t.price || taker !== null && equalBytes(taker, t.owner)) return { asks: there }
  const all = parts.reduce((sum, p) => sum + p.amount, 0n), payer = how.payer ?? taker ?? accountOf(parts[0]!.to)
  const into = t.price.as ? how.into ?? paidInto(a, all, taker) : null
  const pays: Giving = { from: { owner: payer, resourceId: t.price.of }, amount: costOf(t, all), to: into ?? t.owner }
  return { asks: into ? [...there, into] : there, gives: [pays] }
}
/** Send `n` of it back to the owner: on the word of one of the takers, or once others' time is up on nobody's (`taker` null). */
export const handBack = (a: Aside, n: bigint, taker: Uint8Array | null, by: Speaking): IntentPlan => ({ asks: [asked(a, { kind: 'back', taker, amount: n }, [a.terms.owner], by)] })
/** What is held for `payee`, who signs or whose account agrees: they keep `amount`, and the rest is its owner's again at once. */
export function capture({ aside: a, has }: Lot, amount: bigint, payee: Party): IntentPlan {
  const who = accountOf(payee), rest = has - amount
  if (amount < 0n || rest < 0n) throw new TypeError('terms: amount')
  return amount === 0n
    ? handBack(a, has, who, speaking(payee))
    : takeAside(a, amount, { taker: who, to: who, by: speaking(payee), also: rest ? [{ to: a.terms.owner, amount: rest }] : [] })
}

/** A number below `n`, each as likely as any other as far as anybody can tell. */
const anyOf = (n: number): number => Math.floor(crypto.getRandomValues(new Uint32Array(1))[0]! / 2 ** 32 * n)
/** What one entry can ask. */
const MOST_LOTS = 16
/** Under the same terms, whatever was put into each. */
const alike = (a: Terms, b: Terms) => equalBytes(Terms.encode({ ...a, amount: 1n }), Terms.encode({ ...b, amount: 1n }))
/**
 * Take `n` of an offer that lies in several accounts under the same terms, all of it or nothing, so that a crowd does not meet in one. Where one of them has
 * enough it is one of those, at random. Otherwise it goes through the fewest that have it, the fullest first, and may be too late in any of them. Whoever would
 * rather have what is left sends one `takeAside` for each, which go through or fail apart from each other.
 */
export function takeAcross(lots: readonly Lot[], n: bigint, how: Omit<Take, 'into' | 'also'> = {}, random: (n: number) => number = anyOf): IntentPlan {
  const [first] = lots
  if (!first || !lots.every(l => alike(l.aside.terms, first.aside.terms))) throw new TypeError('terms: these are not the accounts of one offer')
  const enough = lots.filter(l => l.has >= n)
  if (enough.length > 0) return takeAside(enough[random(enough.length)]!.aside, n, how)
  const plans: IntentPlan[] = []
  let wanted = n
  for (const l of [...lots].sort((a, b) => a.has > b.has ? -1 : a.has < b.has ? 1 : 0)) {
    const part = fromLane(l.has, wanted)
    if (part > 0n) plans.push(takeAside(l.aside, part, how))
    wanted -= part
  }
  if (wanted > 0n) throw new TypeError('terms: there is less than that')
  if (plans.length > MOST_LOTS) throw new RangeError(`terms: more than ${MOST_LOTS} accounts`)
  return { asks: plans.flatMap(p => p.asks ?? []), gives: plans.flatMap(p => p.gives ?? []) }
}

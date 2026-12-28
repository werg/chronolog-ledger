import { codec, Codec, equalBytes, utf8, type Of } from '@chronolog-ledger/core'
import type { Speaking } from './account.js'
import { accountOf } from './accounts.js'
import { newContract, type Asking, type IntentPlan, type Party, type Taking } from './intent.js'
import { piecesCost } from './sums.js'

/**
 * Something set aside (`crates/contracts/terms`, Spec 28 §13.8): an account for itself, which takes all of it in when it begins and lets it go only as its
 * first words say. A purse, a hold, a deposit, an offer, an order, a loan against a pledge: they differ only in those words. Its id is known beforehand, so
 * it can be named before it holds anything.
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
const Ask = choice({ take: { parts: list(record({ to: id, amount })), taker: nullable(id) }, back: { taker: id, amount } })
/** What the program keeps under `TERMS_KEY` while something is left. */
export const Kept = record({ used: record({ all: amount, latest: amount, period: u64 }), terms: Terms, untilMs: nullable(u64) })
export type Kept = Of<typeof Kept>
export const TERMS_KEY = utf8('terms')

const open = { takers: null, to: null, price: null, period: null, fromMs: 0n, until: null, bound: false } as const
/** The terms with what isn't said left open: anybody's, to anybody, for nothing, at once, for good. */
export const said = (t: Pick<Terms, 'owner' | 'of' | 'amount'> & Partial<Terms>): Terms => ({ ...open, reference: null, ...t })
export const form = (f: Partial<Form>): Form => ({ ...open, payer: false, ...f })

/** An account for something set aside: where it lies and on which terms. */
export interface Aside extends Asking { readonly terms: Terms }
export const aside = (program: Uint8Array, terms: Terms, salt?: Uint8Array): Aside => ({ ...newContract(program, Terms.encode(terms), salt), terms })

/** Set it aside: `from` pays all of it in. */
export const setAside = (a: Aside, from: Party): IntentPlan => ({ asks: [a], takes: [{ from: { owner: accountOf(from), resourceId: a.terms.of }, amount: a.terms.amount, to: a, by: from }] })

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
const asked = (a: Aside, ask: Of<typeof Ask>, to: readonly Uint8Array[], by: Speaking): Asking =>
  ({ ...a, first: null, input: Ask.encode(ask), rows: [{ owner: a.at, resourceId: a.terms.of }], pays: to.map(to => ({ of: a.terms.of, to })), signers: by.signers ?? [], after: by.accounts ?? [] })

const partsOf = (a: Aside, n: bigint, how: Take): { readonly to: Uint8Array | Asking; readonly amount: bigint }[] => {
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
  const pays: Taking = { from: { owner: accountOf(payer), resourceId: t.price.of }, amount: costOf(t, all), to: into ?? t.owner, by: payer }
  return { asks: into ? [...there, into] : there, takes: [pays] }
}
/** Give `n` of it back to the owner, on the word of one of the takers. */
export const handBack = (a: Aside, n: bigint, taker: Uint8Array, by: Speaking): IntentPlan => ({ asks: [asked(a, { kind: 'back', taker, amount: n }, [a.terms.owner], by)] })

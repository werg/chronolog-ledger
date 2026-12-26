import { onceId, sha256, unitAsset, type LaidRow, type Named, type RowTerms, type StandingSpec } from '@chronolog-ledger/core'
import { accountOf, type Sum } from './accounts.js'
import type { Asking, IntentPlan, Party, Taking } from './intent.js'

/**
 * What somebody sets aside or offers (Spec 17 §2): a row of theirs that says itself how it may leave. It stays theirs, the kernel looks after its terms, and no
 * contract is asked. An allowance, a hold, a deposit, an offer, an order, a standing offer to lend: they differ only in the terms.
 */
type Until = RowTerms['until']
/** Days from the one on which a row is laid, or a day. */
export const forDays = (n: number | bigint): Until => ({ kind: 'days', number: BigInt(n) })
export const DAY_MS = 86_400_000n
/** Valid multi-lane split count range for a laid row (`lanes`). */
export const MIN_LANES = 2
export const MAX_LANES = 16
/** Minimum period length (in milliseconds) for a standing-order row (`standing`). */
export const MIN_STANDING_PERIOD_MS = 60_000n

/**
 * What lies in each lane of `total` with pieces of `per` (null: the whole of it is one), as `lane_amounts` of `crates/ledger/src/rows.rs` has it: whole pieces, the
 * first lanes one more, a begun piece only in the last. A lane without a piece isn't laid.
 */
export function laneAmounts(total: bigint, per: bigint | null, lanes: number): readonly { readonly lane: number; readonly amount: bigint }[] {
  if (!Number.isInteger(lanes) || lanes < 1) throw new RangeError('row: invalid lane count')
  const k = BigInt(lanes), size = per ?? (total || 1n), pieces = (total + size - 1n) / size
  const end = (j: bigint) => {
    const n = size * (j * (pieces / k) + (j < pieces % k ? j : pieces % k))
    return n < total ? n : total
  }
  return Array.from({ length: lanes }, (_, lane) => ({ lane, amount: end(BigInt(lane) + 1n) - end(BigInt(lane)) })).filter(x => x.amount > 0n)
}
/** The day a time falls on, counted from 1970. A row that ends with it can be taken on that day no more. */
export const dayOf = (ms: bigint): bigint => ms / DAY_MS
export const untilDay = (ms: bigint): Until => ({ kind: 'day', number: dayOf(ms) })
export const FOR_GOOD: Until = { kind: 'day', number: (1n << 64n) - 1n }
/** Somebody by name. `me`: whoever lays the row. A number: the thing that begins with that one of the plan's `asks`. */
export const named = (who: Uint8Array | 'me' | number): Named => who === 'me' ? { kind: 'layer' } : typeof who === 'number' ? { kind: 'ask', index: who } : { kind: 'one', principalId: who }
type Who = Parameters<typeof named>[0]

export interface SetAside {
  from: Party
  sum: Sum
  /** Who decides: a person or a thing. */
  by: Who
  /** Where alone it may go, besides back. */
  only?: Who
  until: Until
  /** The first day, counted from 1970. */
  fromDay?: bigint
  /** Whether its owner can't have it back before `until`. */
  bound?: boolean
  /** Whose the row is. Yours, unless you give it away under terms: a fare that is the driver's already and may only go back. */
  owner?: Uint8Array | Asking
  /** In how many lanes (`2..=16`), so that several can take from it at once. Not with `standing`. */
  lanes?: number | null
  /** How much others may draw in each period. */
  standing?: StandingSpec | null
}
const lay = (
  from: Party,
  sum: Sum,
  terms: RowTerms,
  owner: Uint8Array | Asking | undefined,
  form: RowTerms | null = null,
  lanes: number | null = null,
  standing: StandingSpec | null = null,
): IntentPlan => {
  if (lanes !== null && standing) throw new TypeError('row: each lane would have the whole limit of a standing order')
  const who = accountOf(from)
  // What costs nothing can be split anywhere. A price for the whole makes it one piece, which no two lanes can share
  if (lanes !== null && terms.per === null) {
    if (terms.least > 0n) throw new TypeError('row: lanes need a price per piece')
    terms = { ...terms, per: 1n }
  }
  return { takes: [{ from: { owner: who, resourceId: sum.resourceId }, amount: sum.amount, to: owner ?? who, by: from, laid: { terms, form, lanes, standing } }] }
}
/** The terms of `setAside`, for whoever reads a row or lays several. It costs whoever takes it nothing. */
export const asideTerms = (t: Omit<SetAside, 'from' | 'owner'>): RowTerms => ({ by: named(t.by), of: t.sum.resourceId, least: 0n, per: null, only: t.only ? named(t.only) : null,
  from: t.fromDay ?? 0n, until: t.until, bound: t.bound ?? false })
export const setAside = (t: SetAside): IntentPlan => lay(t.from, t.sum, asideTerms(t), t.owner, null, t.lanes ?? null, t.standing ?? null)
/**
 * An allowance out of an account that is a key's: so much for `to`, until its owner takes it back. For an amount per period, a list of limits or leave to pass
 * part of it on, the account is one of the account program, and what it gives is a right (`grant`).
 */
export const purse = (t: { from: Party; to: Uint8Array; sum: Sum; until: Until; only?: Uint8Array; lanes?: number | null; standing?: StandingSpec | null }): IntentPlan =>
  setAside({ ...t, by: t.to })
/**
 * A purse with a limit (Spec 17 §2, `CORE.md`): `to` may draw once in each `periodMs` from `nextMs` on, up to `perPeriod`. A period in which they don't draw is
 * gone. `from` can have back what is left at any time.
 */
export const standingPurse = (t: {
  from: Party
  to: Uint8Array
  sum: Sum
  periodMs: bigint
  perPeriod: bigint
  nextMs: bigint
  until: Until
  only?: Uint8Array
}): IntentPlan =>
  setAside({
    from: t.from,
    sum: t.sum,
    by: t.to,
    only: t.only ?? t.to,
    until: t.until,
    standing: { periodMs: t.periodMs, perPeriod: t.perPeriod, nextMs: t.nextMs },
  })
/** An amount that only `to` can have, all or part, and that is `from`'s again on the day it ends. What it is for is said by its `once` (`onceFor`). */
export const hold = (t: { from: Party; to: Uint8Array; sum: Sum; until: Until }): IntentPlan => setAside({ ...t, by: t.to, only: t.to, bound: true })
/**
 * The `once` of something that is done for one order, invoice or claim: nobody can pay it twice, and whoever is paid finds by it what a payment or a hold is for.
 */
export const onceFor = (reference: Uint8Array, untilMinute: number | null = null): Uint8Array => onceId(untilMinute, sha256(reference).slice(4))

export interface Sale {
  from: Party
  sum: Sum
  /** What it costs: the whole of it, or each begun `per` of it. */
  price: Sum
  per?: bigint
  /** To whom alone. */
  only?: Who
  until: Until
  fromDay?: bigint
  /** Under which terms you take what you are paid, as whoever pays has to write them: a pledge that only its owner may have back. Free by default. */
  form?: RowTerms | null
  /** In how many lanes (`2..=16`), with `per`: each has whole pieces. Not with `standing`. */
  lanes?: number | null
  /** How much others may draw in each period. */
  standing?: StandingSpec | null
}
export const saleTerms = (t: Omit<Sale, 'from'>): RowTerms => ({ by: null, of: t.price.resourceId, least: t.price.amount, per: t.per ?? null, only: t.only ? named(t.only) : null, from: t.fromDay ?? 0n, until: t.until, bound: false })
/** Put something up for whoever pays the price, whole or in parts. What is not sold stays yours. */
export const sell = (t: Sale): IntentPlan => lay(t.from, t.sum, saleTerms(t), undefined, t.form ?? null, t.lanes ?? null, t.standing ?? null)
/** What `amount` of a row costs. */
export const priceOf = ({ laid: { terms: { least, per } } }: LaidRow, amount: bigint): bigint => per === null ? least : (amount + per - 1n) / per * least

export interface LyingRow { rowId: Uint8Array; row: LaidRow }
const out = ({ rowId, row }: LyingRow, amount: bigint, to: Uint8Array | Asking, by: Party): Taking => {
  if (amount <= 0n || amount > row.amount) throw new TypeError('row: amount')
  return { from: { rowId, resourceId: row.resourceId }, amount, to, by }
}
/** Take `amount` out of a row for `by`, and pay its owner what that costs. With `to`, somebody else gets it. */
export function takeFrom(lying: LyingRow, amount: bigint, by: Party, to?: Uint8Array | Asking): IntentPlan {
  const who = accountOf(by), { owner, laid: { terms, form } } = lying.row, price = priceOf(lying.row, amount)
  return { takes: [out(lying, amount, to ?? who, by), ...price ? [{ from: { owner: who, resourceId: terms.of }, amount: price, to: owner, by, laid: form && { terms: form, form: null, lanes: null, standing: null } }] : []] }
}
/** Give `amount` of a row back to its owner, as whoever may let it go or as the owner, for whom it is free again. */
export const handBack = (lying: LyingRow, by: Party, amount = lying.row.amount): IntentPlan => ({ takes: [out(lying, amount, lying.row.owner, by)] })
/** What is held for `payee`: they keep `amount`, and the rest goes back at once. */
export function capture(held: LyingRow, payee: Party, amount: bigint): IntentPlan {
  const rest = held.row.amount - amount
  if (amount < 0n || rest < 0n) throw new TypeError('row: amount')
  return { takes: [...amount ? [out(held, amount, accountOf(payee), payee)] : [], ...rest ? [out(held, rest, held.row.owner, payee)] : []] }
}

export interface SwapSide { who: Party; gives: readonly Sum[] }
/** Two exchange what they have. Both agree; neither can get only half. */
export const swap = (a: SwapSide, b: SwapSide): IntentPlan =>
  ({ takes: ([[a, b], [b, a]] as const).flatMap(([x, y]) => x.gives.map(({ resourceId, amount }) => ({ from: { owner: accountOf(x.who), resourceId }, amount, to: accountOf(y.who), by: x.who }))) })
/** One unit of a collection, as it lies in accounts and rows. */
export const unitOf = (collection: Uint8Array, unit: Uint8Array): Sum => ({ resourceId: unitAsset(collection, unit), amount: 1n })

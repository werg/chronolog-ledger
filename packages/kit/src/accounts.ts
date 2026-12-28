import { onceId, sha256 } from '@chronolog-ledger/core'
import type { Asking, IntentPlan, Party } from './intent.js'

/** Whose account it is, on whose word something is. */
export function accountOf(p: Party): Uint8Array {
  return p instanceof Uint8Array ? p : p.at
}
/** So much of one asset. A unit of a collection is an asset by itself, of which there is 1 (`unitOf`). */
export interface Sum { readonly resourceId: Uint8Array; readonly amount: bigint }
/**
 * Money in accounts: balances by principal and asset, kept by the kernel. Payments from one account do not conflict with each other, and nobody picks coins or
 * makes change. Two equal payments are two payments, since the wallet gives each its own `once`; a retry has the `once` of the first try.
 */
export interface Payment extends Sum {
  /** A key's account, or a contract's, such as one several decide about (`acting`) or one where you have a right (`byRight`). */
  readonly from: Party
  /** Somebody, or a contract that the plan asks. */
  readonly to: Uint8Array | Asking
  readonly once?: IntentPlan['once']
}
/** How long something can be tried that nobody gave a time: a device that was offline for a few days still gets it through. */
export const ONCE_DAYS = 7
/** An id for something new: nobody can guess it, and nobody can try it any more after so many days (32 at most). */
export const newOnce = (days = ONCE_DAYS, nowMs = Date.now()): Uint8Array =>
  onceId(Math.floor(nowMs / 60_000) + days * 24 * 60, globalThis.crypto.getRandomValues(new Uint8Array(28)))

/**
 * The `once` of something that is done for one order, invoice or claim: nobody can pay it twice, and whoever is paid finds by it what a payment is for.
 */
export const onceFor = (reference: Uint8Array, untilMinute: number | null = null): Uint8Array => onceId(untilMinute, sha256(reference).slice(4))

/** From one account to another. */
export const pay = (p: Payment): IntentPlan => ({ ...payAll(p.from, [p]), ...p.once && { once: p.once } })
/** Several payments out of one account, all or none. */
export const payAll = (from: Party, payments: readonly (Sum & { readonly to: Payment['to'] })[]): IntentPlan =>
  ({ gives: payments.map(({ to, resourceId, amount }) => ({ from: { owner: from, resourceId }, amount, to })) })
export interface SwapSide { who: Party; gives: readonly Sum[] }
/** Two exchange what they have. Both agree; neither can get only half. */
export const swap = (a: SwapSide, b: SwapSide): IntentPlan =>
  ({ gives: ([[a, b], [b, a]] as const).flatMap(([x, y]) => x.gives.map(({ resourceId, amount }) => ({ from: { owner: x.who, resourceId }, amount, to: accountOf(y.who) }))) })

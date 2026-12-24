import { onceId } from '@chronolog-ledger/core'
import type { Asking, IntentPlan, Party } from './intent.js'

/** Whose account it is, on whose word something is. */
export function accountOf(p: Party): Uint8Array {
  const who = p instanceof Uint8Array ? p : p.thing
  if (!who) throw new TypeError('account: it begins only here, and has nothing yet')
  return who
}
/** So much of one asset. A unit of a collection is an asset by itself, of which there is 1 (`unitOf`). */
export interface Sum { readonly resourceId: Uint8Array; readonly amount: bigint }
/**
 * Money in accounts: balances by principal and asset, kept by the kernel. Payments from one account do not conflict with each other, and nobody picks coins or
 * makes change. Two equal payments are two payments, since the wallet gives each its own `once`; a retry has the `once` of the first try.
 */
export interface Payment extends Sum {
  /** A key's account, or a thing's, such as one several decide about (`acting`) or one where you have a right (`byRight`). */
  readonly from: Party
  /** Somebody, or a thing that begins in the plan. */
  readonly to: Uint8Array | Asking
  readonly once?: IntentPlan['once']
}
/** How long something can be tried that nobody gave a time: a device that was offline for a few days still gets it through. */
export const ONCE_DAYS = 7
/** An id for something new: nobody can guess it, and nobody can try it any more after so many days (32 at most). */
export const newOnce = (days = ONCE_DAYS, nowMs = Date.now()): Uint8Array =>
  onceId(Math.floor(nowMs / 60_000) + days * 24 * 60, globalThis.crypto.getRandomValues(new Uint8Array(28)))

/** From one account to another. */
export const pay = (p: Payment): IntentPlan => ({ ...payAll(p.from, [p]), ...p.once && { once: p.once } })
/** Several payments out of one account, all or none. */
export const payAll = (from: Party, payments: readonly (Sum & { readonly to: Payment['to'] })[]): IntentPlan =>
  ({ takes: payments.map(({ to, resourceId, amount }) => ({ from: { owner: accountOf(from), resourceId }, amount, to, by: from })) })

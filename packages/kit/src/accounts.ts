import { objectPrincipal, onceId, type ObjectRef } from '@chronolog-ledger/core'
import type { Cap, Held, IntentPlan, RowTo } from './intent.js'

/**
 * A guarded object that something is done in the name of: its accounts pay, or it grants or revokes.
 * It is only read; its predicate judges by `redeemer`. The module that guards it makes this:
 * `asPerson`, `asTreasury`.
 */
export interface OnBehalf { object: Held; redeemer: Uint8Array; signers: readonly Uint8Array[] }
/** Whose accounts pay and who grants: a principal, who signs, or a guarded object. */
export type Party = Uint8Array | OnBehalf
/** What a plan needs to act for `p`: the principal, who signs, what is read, and what its predicate is given. */
export const actFor = (p: Party) => 'object' in p ? { who: accountOf(p.object), signers: p.signers, refs: [p.object], judged: { redeemer: p.redeemer }, once: { at: accountOf(p.object) } }
  : { who: p, signers: [p], refs: [], judged: {} }

/** So much of one asset. A unit of a collection is an asset by itself, of which there is 1 (`unitOf`). */
export interface Sum { resourceId: Uint8Array; amount: bigint }
/**
 * Money in accounts: balances by principal and asset, kept by the kernel. Payments from one
 * account do not conflict with each other, and nobody picks coins or makes change. Two equal payments are two payments, since the wallet
 * gives each its own `once`; a retry has the `once` of the first try.
 */
export interface Payment extends Sum {
  from: Party
  /** Somebody, or the contract that an output of the plan makes. */
  to: Exclude<RowTo, { supply: Uint8Array }>
  /** Pay by a right to spend that `from` gave (`allow`), and which `by` holds. */
  allowance?: { capability: Held & Cap; by: Uint8Array }
  once?: IntentPlan['once']
}
/** How long something can be tried that nobody gave a time: a device that was offline for a few days still gets it through. */
export const ONCE_DAYS = 7
/** An id for something new: nobody can guess it, and nobody can try it any more after so many days (32 at most). */
export const newOnce = (days = ONCE_DAYS, nowMs = Date.now()): Uint8Array =>
  onceId(Math.floor(nowMs / 60_000) + days * 24 * 60, globalThis.crypto.getRandomValues(new Uint8Array(28)))

/**
 * Whose accounts those of a guarded object are: pay it by `{ to: accountOf(object) }`, without
 * touching the object. Taking money out needs its predicate to accept the take; the object is
 * only read for that (`Party`). A successor keeps the accounts. When the object ends without one, what is left
 * stays there for good.
 */
export const accountOf = (object: Pick<ObjectRef, 'objectId'>) => objectPrincipal(object.objectId)

/** From one account to another. */
export function pay(p: Payment): IntentPlan {
  const plan = payAll(p.from, [p]), a = p.allowance
  if (a && !plan.refs!.length) throw new TypeError('pay: a key gives no right to spend')
  return a ? { ...p.once && { once: p.once }, signers: [a.by], refs: [...plan.refs!, a.capability], takes: plan.takes!, uses: [{ capability: a.capability, act: { take: 0 }, amount: p.amount }] }
    : { ...plan, ...(p.once || plan.once) && { once: { ...plan.once, ...p.once } } }
}
/** Several payments out of one account, all or none. */
export function payAll(from: Party, payments: readonly (Sum & { to: Payment['to'] })[]): IntentPlan {
  const { who, signers, refs, judged, once } = actFor(from)
  return { ...once && { once }, signers, refs, takes: payments.map(({ to, resourceId, amount }) => ({ from: { owner: who, resourceId }, amount, to, ...judged })) }
}

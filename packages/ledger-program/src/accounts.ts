import {
  compareBytes, encodeLedgerCbor, isUnits, objectPrincipal, toHex, type AccountRecord, type IntentBody, type ProposedObject, type VersionedObject
} from '@chronolog-ledger/core'
import { requireRule, sum } from './rules.js'
import type { LedgerState } from './state.js'

/** The key of a principal's account of a resource. All accounts of one principal share its first half. */
export const accountKey = (principal: Uint8Array, resource: Uint8Array) => toHex(principal) + toHex(resource)
export const isPayment = (o: ProposedObject) => o.identity.kind === 'account'
/** Whether a predicate decides about an object: when it is consumed, and what leaves its accounts. */
export const isGuarded = (o: Pick<VersionedObject, 'ownership'>) => o.ownership.kind === 'ownedByPredicate' || o.ownership.kind === 'sharedByPredicate'
/**
 * An account the transition touches: its balance before, what leaves and enters, and the guarded
 * object it belongs to if the transition reads or consumes that.
 */
export interface Touched { owner: Uint8Array; resourceId: Uint8Array; object: VersionedObject | null; balance: bigint; takenOut: bigint; paidIn: bigint }
/** The guarded object that has accounts under a principal, among those the transition reads or consumes. Its predicate answers for that principal. */
export type ObjectOf = (principal: Uint8Array) => VersionedObject | null
export function objectsByPrincipal(loaded: readonly VersionedObject[]): ObjectOf {
  let objects: Map<string, VersionedObject> | undefined
  return principal => (objects ??= new Map(loaded.filter(isGuarded).map(o => [toHex(objectPrincipal(o.objectId)), o]))).get(toHex(principal)) ?? null
}
/** Every account the transition touches: first each withdrawal's, in order, then the others in the order outputs first pay into them. */
export function touchedAccounts(state: LedgerState, b: IntentBody, objectOf: ObjectOf): Touched[] {
  const rows = new Map<string, Touched>()
  const touch = (owner: Uint8Array, resourceId: Uint8Array, takenOut: bigint, paidIn: bigint) => {
    const key = accountKey(owner, resourceId), row = rows.get(key)
    if (row) row.paidIn += paidIn
    else rows.set(key, { owner, resourceId, object: objectOf(owner), balance: state.accounts.get(key)?.balance ?? 0n, takenOut, paidIn })
  }
  for (const w of b.withdrawals) touch(w.principalId, w.resourceId, w.amount, 0n)
  for (const o of b.proposedOutputs) if (isPayment(o) && o.ownership.kind === 'ownedByPrincipal')
    for (const r of o.resources) if (!isUnits(r)) touch(o.ownership.principalId, r.resourceId, 0n, r.amount)
  return [...rows.values()]
}
const NOTHING = encodeLedgerCbor({ tag: 'null' })

/** Stage 1: payments carry amounts to a principal and nothing else; withdrawals are sorted, one for each account. */
export function checkAccountShapes(b: IntentBody): void {
  const ok = 'account:malformed'
  requireRule(b.withdrawals.every((w, i, all) => {
    const p = all[i - 1]
    return w.amount > 0n && (!p || (compareBytes(p.principalId, w.principalId) || compareBytes(p.resourceId, w.resourceId)) < 0)
  }), ok)
  requireRule(b.proposedOutputs.every(o => !isPayment(o) || (o.ownership.kind === 'ownedByPrincipal' && !o.capability &&
    compareBytes(o.datum, NOTHING) === 0 && o.resources.length > 0 && !o.resources.some(isUnits))), ok)
}

/**
 * Stage 4: the balances the transition leaves, by account key. Withdrawals come first, from what the
 * accounts held before: a transition cannot spend what it pays in.
 */
export function settleAccounts(accounts: readonly Touched[]): Map<string, AccountRecord> {
  requireRule(accounts.every(a => a.balance >= a.takenOut), 'account:insufficient')
  return new Map(accounts.map(a => [accountKey(a.owner, a.resourceId), { balance: sum(a.balance - a.takenOut, a.paidIn) }]))
}

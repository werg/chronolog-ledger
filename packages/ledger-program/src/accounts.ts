import {
  compareBytes, encodeLedgerCbor, isUnits, objectPrincipal, toHex, type AccountRecord, type IntentBody, type ProposedObject, type VersionedObject, type Withdrawal,
} from '@chronolog-ledger/core'
import { requireRule, sum } from './rules.js'
import type { LedgerState } from './state.js'

/** The key of a principal's account of a resource. All accounts of one principal share its first half. */
export const accountKey = (principal: Uint8Array, resource: Uint8Array) => toHex(principal) + toHex(resource)
export const isPayment = (o: ProposedObject) => o.identity.kind === 'account'
/** Whether a predicate decides how an object is spent. It then runs in stage 5 of every transition that consumes it. */
export const isGuarded = (o: Pick<VersionedObject, 'ownership'>) => o.ownership.kind === 'ownedByPredicate' || o.ownership.kind === 'sharedByPredicate'
/** An account as a withdrawal finds it: the consumed guarded object it belongs to, or null for a principal's, and its balance before the transition. */
export interface Drawn { withdrawal: Withdrawal; input: number | null; balance: bigint }
export function drawnAccounts(state: LedgerState, b: IntentBody, inputs: readonly VersionedObject[]): Drawn[] {
  const objects = new Map(b.withdrawals.length ? inputs.flatMap((o, i) => isGuarded(o) ? [[toHex(objectPrincipal(o.objectId)), i] as const] : []) : [])
  return b.withdrawals.map(withdrawal => ({ withdrawal, input: objects.get(toHex(withdrawal.principalId)) ?? null,
    balance: state.accounts.get(accountKey(withdrawal.principalId, withdrawal.resourceId))?.balance ?? 0n }))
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
export function settleAccounts(state: LedgerState, b: IntentBody, drawn: readonly Drawn[]): Map<string, AccountRecord> {
  const changed = new Map<string, AccountRecord>()
  for (const { withdrawal: w, balance } of drawn) {
    requireRule(balance >= w.amount, 'account:insufficient')
    changed.set(accountKey(w.principalId, w.resourceId), { balance: balance - w.amount })
  }
  for (const o of b.proposedOutputs) {
    if (!isPayment(o) || o.ownership.kind !== 'ownedByPrincipal') continue
    for (const r of o.resources) if (!isUnits(r)) {
      const key = accountKey(o.ownership.principalId, r.resourceId)
      changed.set(key, { balance: sum((changed.get(key) ?? state.accounts.get(key))?.balance ?? 0n, r.amount) })
    }
  }
  return changed
}

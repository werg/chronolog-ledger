import { compareBytes, encodeLedgerCbor, isUnits, toHex, type AccountRecord, type IntentBody, type ProposedObject } from '@chronolog-ledger/core'
import { requireRule, sum } from './rules.js'
import type { LedgerState } from './state.js'

export const MAX_TX_WITHDRAWALS = 32
/** The key of a principal's account of a resource. All accounts of one principal share its first half. */
export const accountKey = (principal: Uint8Array, resource: Uint8Array) => toHex(principal) + toHex(resource)
export const isPayment = (o: ProposedObject) => o.identity.kind === 'account'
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
export function settleAccounts(state: LedgerState, b: IntentBody): Map<string, AccountRecord> {
  const changed = new Map<string, AccountRecord>()
  for (const { principalId, resourceId, amount } of b.withdrawals) {
    const key = accountKey(principalId, resourceId), held = state.accounts.get(key)?.balance ?? 0n
    requireRule(held >= amount, 'account:insufficient')
    changed.set(key, { balance: held - amount })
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

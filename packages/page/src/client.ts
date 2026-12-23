/**
 * What a page's own code needs of the ledger in its Worker: the calls, and the kit to draw up plans
 * and read objects with. Types only come from the Worker's side, never its code.
 */
import type { IntentPlan, IntentReview } from '@chronolog-ledger/kit'
import type { SubmitResult } from '@chronolog-ledger/runtime/page'
export type { LaidRow } from '@chronolog-ledger/core'
export type { Allowance, Asset, ObjectFilter, RowFilter } from '@chronolog-ledger/runtime/page'
import type { LedgerCalls, Proposal } from './worker.js'

export * from '@chronolog-ledger/kit'
export { fromHex, principalId, toHex } from '@chronolog-ledger/core'
export { LEDGER_DOMAIN, LEDGER_FACT_FUEL, ledgerPageTopics } from '@chronolog-ledger/runtime/topics'
export type { LedgerCalls, LedgerStatus, Proposal, Signature } from './worker.js'

/** The session of a page (`openBrowserOwner(…).session`), as far as this needs it. */
export interface PageSession {
  readonly extensions: { call(name: string, args: readonly unknown[]): Promise<unknown> }
}
export interface LedgerClient extends LedgerCalls {
  /** Propose a plan, show its review with `ask`, and submit it if the person agrees; null when they do not. */
  send(plan: IntentPlan, ask: (review: IntentReview, proposal: Proposal) => boolean | Promise<boolean>): Promise<SubmitResult | null>
}
const CALLS = ['status', 'setUp', 'assets', 'balances', 'objects', 'allowances', 'object', 'rows', 'row', 'propose', 'approve', 'consider', 'sign', 'decline', 'fact', 'dispute'] as const satisfies readonly (keyof LedgerCalls)[]

export function ledgerClient(session: PageSession): LedgerClient {
  const calls = Object.fromEntries(CALLS.map(name => [name, (...args: unknown[]) => session.extensions.call('ledger.' + name, args)])) as unknown as LedgerCalls
  return { ...calls, async send(plan, ask) {
    const proposal = await calls.propose(plan)
    let agreed = false
    // A dialog that fails is not consent
    try { agreed = await ask(proposal.review, proposal) } finally { if (!agreed) await calls.decline(proposal.id) }
    return agreed ? await calls.approve(proposal.id) : null
  } }
}

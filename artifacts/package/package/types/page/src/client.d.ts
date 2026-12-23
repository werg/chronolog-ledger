/**
 * What a page's own code needs of the ledger in its Worker: the calls, and the kit to draw up plans
 * and read objects with. Types only come from the Worker's side, never its code.
 */
import type { IntentPlan, IntentReview } from '../../kit/src/index.js';
import type { SubmitResult } from '../../runtime/src/ledger-session.js';
export type { Allowance, Asset, ObjectFilter } from '../../runtime/src/ledger-session.js';
import type { LedgerCalls, Proposal } from './worker.js';
export * from '../../kit/src/index.js';
export { fromHex, principalId, toHex } from '../../core/src/index.js';
export { LEDGER_DOMAIN, ledgerPageTopics } from '../../runtime/src/topics.js';
export type { LedgerCalls, LedgerStatus, Proposal, Signature } from './worker.js';
/** The session of a page (`openBrowserOwner(…).session`), as far as this needs it. */
export interface PageSession {
    readonly extensions: {
        call(name: string, args: readonly unknown[]): Promise<unknown>;
    };
}
export interface LedgerClient extends LedgerCalls {
    /** Propose a plan, show its review with `ask`, and submit it if the person agrees; null when they do not. */
    send(plan: IntentPlan, ask: (review: IntentReview, proposal: Proposal) => boolean | Promise<boolean>): Promise<SubmitResult | null>;
}
export declare function ledgerClient(session: PageSession): LedgerClient;

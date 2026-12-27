/**
 * What a page's own code needs of the ledger in its Worker: the calls, and the kit to draw up plans
 * and read what things say with. Types only come from the Worker's side, never its code.
 */
import { askedPayment, drawUp, newOnce, type IntentPlan, type IntentReview, type LedgerTerms, type PaymentRequest } from '@chronolog-ledger/kit'
import { toHex } from '@chronolog-ledger/core'
import type { SubmitResult } from '@chronolog-ledger/runtime/page'
export type { LaidRow } from '@chronolog-ledger/core'
export type { Asset, RowFilter, ThingFilter } from '@chronolog-ledger/runtime/page'
import { TRANSACTION } from './asked.js'
import type { Approved, AskingMore, LedgerCalls, Proposal } from './worker.js'

export * from '@chronolog-ledger/kit'
export { fromHex, principalId, toHex } from '@chronolog-ledger/core'
export { LEDGER_DOMAIN, LEDGER_FACT_FUEL, ledgerSettings, ledgerTopics } from '@chronolog-ledger/runtime/topics'
export type { Approved, AskingMore, LedgerCalls, LedgerStatus, Proposal, Signature } from './worker.js'

/** The session of a page (`openBrowserOwner(…).session`), as far as this needs it. */
export interface PageSession {
  readonly extensions: { call(name: string, args: readonly unknown[]): Promise<unknown> }
}
export interface LedgerClient extends Omit<LedgerCalls, 'propose'> {
  /** Draw up a plan as an intent and review it. `accounts` are other principals that are this person, such as the account their devices share. */
  propose(plan: IntentPlan, accounts?: readonly Uint8Array[]): Promise<Proposal>
  /** Propose a plan, show its review with `ask`, and submit it if the person agrees; null when they do not. */
  send(plan: IntentPlan, ask: (review: IntentReview, proposal: Proposal) => boolean | Promise<boolean>): Promise<SubmitResult | null>
  /**
   * Have the person's own key sign a proposal in the approval window, and submit it. What entering it costs is that key's to pay, too (not `Proposal.cost`). That is the way for whatever is above what the page may spend: the window is on another
   * origin, shows the transaction from its bytes and takes a passkey, so nothing in this page can do it by itself. Open it in the click, before the proposal is made
   * (`openApproval`). It rejects if they decline.
   */
  approveIn(window: ApprovalAsker, id: string, who: Uint8Array, more?: AskingMore): Promise<SubmitResult>
}
/** An open approval window (`openApproval` of `@chronolog/peer-session/approval`). */
export interface ApprovalAsker { request(kind: string, of: unknown): Promise<unknown> }
const CALLS = ['status', 'setUp', 'assets', 'balances', 'things', 'state', 'rows', 'row', 'propose', 'approve', 'consider', 'sign', 'asking', 'decline', 'fact', 'dispute', 'rules'] as const satisfies readonly (keyof LedgerCalls)[]

export function ledgerClient(session: PageSession): LedgerClient {
  const calls = Object.fromEntries(CALLS.map(name => [name, (...args: unknown[]) => session.extensions.call('ledger.' + name, args)])) as unknown as LedgerCalls
  // Which ledger it is and whose device this is never changes
  let terms: LedgerTerms | null = null
  const propose: LedgerClient['propose'] = async (plan, accounts) => {
    terms ??= (await calls.status()).ref
    if (!terms) throw Object.assign(new Error('This page has no ledger yet'), { code: 'LEDGER_UNBOUND' })
    // Here and not in the Worker: what a plan asks of an account is made of the rest of it, by code that can't be sent there
    return calls.propose(drawUp(terms, { ...plan, once: { id: newOnce(), ...plan.once } }), accounts)
  }
  return { ...calls, propose, async send(plan, ask) {
    const proposal = await propose(plan)
    let agreed = false
    // A dialog that fails is not consent
    try { agreed = await ask(proposal.review, proposal) } finally { if (!agreed) await calls.decline(proposal.id) }
    return agreed ? await calls.approve(proposal.id) : null
  }, async approveIn(window, id, who, more) {
    let approved: Approved
    try { approved = await window.request(TRANSACTION, await calls.asking(id, who, more)) as Approved } catch (error) { await calls.decline(id); throw error }
    return calls.approve(id, [approved])
  } }
}

/** What came of a payment that a program asked for (`payAsked`). */
export interface AskedPaid {
  /** Whether the ledger has it, under the request's id. False: it refused it, as `outcome` says, and the person can try again until the request's time is over. */
  readonly sent: boolean
  readonly outcome: string
  /** What the program needs to find it (`paidPath`, `paidBy`): the note for `answerRequest` of a Chronolog OS. */
  readonly note: { readonly from: string; readonly txId: string; readonly factId: string }
}
/**
 * Pay what a program asks for, out of the account of the person's key `who`: the approval window shows the ledger's review of it, and nothing the program says about it. It rejects if they decline or
 * close the window, and then the request is still open: only the page's own button for that says no to the program. However often it is done and on however many devices, it is paid once.
 */
export async function payAsked(ledger: LedgerClient, window: ApprovalAsker, request: PaymentRequest, who: Uint8Array, more?: AskingMore): Promise<AskedPaid> {
  const { id } = await ledger.propose(askedPayment(request, who)), { factId, outcome } = await ledger.approveIn(window, id, who, more)
  return { sent: ['accepted', 'pending', 'once:done'].includes(outcome), outcome, note: { from: toHex(who), txId: id, factId } }
}

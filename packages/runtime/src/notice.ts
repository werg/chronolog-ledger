import type { AuthorityAssertion, AuthorityRegisters } from '@chronolog/peer-session'

/**
 * How a ledger's rules change, and since when everybody could know (Spec 12 §4). The waiting is Chronolog's (its docs/AUTHORITY_MODEL.md §2.9): a change
 * that the voters decided stands in the log's authority, and holds only once somebody carries it out after the notice. Here is what a person is told of it.
 */

/** How long a change of the rules waits where voters govern a ledger, unless it was set up otherwise: 14 days. */
export const NOTICE_MS = 14 * 86_400_000

/** A change that is decided and does not hold yet. */
export interface WaitingChange {
  readonly id: string
  readonly assertions: readonly AuthorityAssertion[]
  /** When enough had agreed, by the log's time. */
  readonly decidedMs: number
  /** From when on anybody may carry it out. */
  readonly dueMs: number
  /** The notice after it, if it gives another one. */
  readonly noticeMs?: number
}
/** Who can change the rules of a ledger, and how long everybody sees it before. */
export interface RulesStand {
  /** `owner`: whoever owns the log, alone. */
  readonly decides: 'owner' | 'voters'
  /** 0: from one moment to the next. */
  readonly noticeMs: number
  /** The soonest first. */
  readonly waiting: readonly WaitingChange[]
}

export function rulesStand({ quorum, proposals }: Pick<AuthorityRegisters, 'quorum' | 'proposals'>): RulesStand {
  const waiting = [...proposals].flatMap(([id, { assertions, passed }]): WaitingChange[] => {
    if (!passed) return []
    const rule = assertions.find(a => a.relation === 'quorum')
    return [{ id, assertions, decidedMs: passed.atMs, dueMs: passed.dueMs, ...(rule && { noticeMs: rule.quorum?.noticeMs ?? 0 }) }]
  }).sort((a, b) => a.dueMs - b.dueMs || (a.id < b.id ? -1 : 1))
  return { decides: quorum === null ? 'owner' : 'voters', noticeMs: quorum?.noticeMs ?? 0, waiting }
}

/** How far a device's clock may be off before it blames anybody. */
const CLOCK_MS = 60_000
/** New rules that hold though this device had seen them wait for a shorter time than was promised. */
export interface ShortNotice {
  readonly promisedMs: number
  readonly seenMs: number
  /** Whether this device was open for all of the time that was promised. If not, it may simply have been away. */
  readonly open: boolean
}
interface Looked { readonly rules: string; readonly noticeMs: number; readonly seen: ReadonlyMap<string, { readonly change: WaitingChange; readonly atMs: number }> }

/**
 * Watches by this device's own clock what the log can't show: those who close its authority together could date a decision back, or keep it to themselves until it holds.
 * `rules` is whatever names the rules in force (`LedgerSession.rulesStand`), so that a change that was withdrawn is not taken for one that holds.
 */
export class NoticeWatch {
  #last: Looked | null = null
  constructor(private readonly openSinceMs: number) {}
  look(rules: string, { waiting, noticeMs }: RulesStand, nowMs: number): ShortNotice | null {
    const last = this.#last
    this.#last = { rules, noticeMs, seen: new Map(waiting.map(change => [change.id, last?.seen.get(change.id) ?? { change, atMs: nowMs }])) }
    if (last === null || last.rules === rules || last.noticeMs === 0) return null
    // Of those that are gone, the one that was seen longest speaks for the rules best
    const gone = [...last.seen].filter(([id]) => !this.#last!.seen.has(id)).map(([, seen]) => seen).sort((a, b) => a.atMs - b.atMs)[0]
    const promisedMs = gone ? gone.change.dueMs - gone.change.decidedMs : last.noticeMs, seenMs = gone ? nowMs - gone.atMs : 0
    return seenMs + CLOCK_MS >= promisedMs ? null : { promisedMs, seenMs, open: this.openSinceMs <= (gone ? gone.change.decidedMs : nowMs - promisedMs) }
  }
}

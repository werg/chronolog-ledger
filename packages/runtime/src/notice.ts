import type { AuthorityAssertion, AuthorityRegisters } from '@chronolog/peer-session'

/**
 * How a ledger's rules change, and since when everybody could know (Spec 12 §4). The waiting is Chronolog's (its docs/AUTHORITY_MODEL.md §2.9): a change
 * that the voters decided stands in the log's authority, and holds only once somebody carries it out after the notice. Here is what a person is told of it.
 */

/** How long a change of the rules waits where voters govern a ledger, unless it was set up otherwise: 14 days. */
export const NOTICE_MS = 14 * 86_400_000
/** Whoever has one of these words can change what holds: the programs, the rules of the log, or that one of them can never change again. */
export const RULE_WORDS = ['bind', 'govern', 'seal'] as const

type Rules = Pick<AuthorityRegisters, 'rules'>
type Rule = AuthorityRegisters['rules'] extends ReadonlyMap<string, infer R> ? R : never
/** Whether what is said at `at` counts at `place` too. */
const reaches = (at: string, place: string): boolean => at === '/' || at === place || (at === '*' ? place !== '/' : place.startsWith(at.endsWith('/*') ? at.slice(0, -1) : `${at}/`))
/** The rules of the log that count where the ledger is. */
export const rulesAbove = ({ rules }: Rules, place: string): readonly Rule[] => [...rules.values()].filter(rule => reaches(rule.at, place))
/** Whether a rule holds back a word from whoever has it, and not only the giving of it. */
const about = (rule: Pick<Rule, 'may' | 'to'>, word: string): boolean => rule.to === undefined && (rule.may.includes(word) || rule.may.includes('*'))
/**
 * How long everybody sees it at least before the rules at `place` can change, whoever does it: 0 is at once, and `Infinity` never. All rules about a word have to be met, each by one of
 * its ways, and a place that governs itself asks those above only of people from above.
 */
function noticeAt(rules: readonly Rule[], place: string): number {
  const waits = (of: readonly Rule[], word: string) => Math.max(0, ...of.filter(rule => about(rule, word)).map(rule => Math.min(Infinity, ...rule.ways.map(way => (typeof way === 'object' ? way.agree.waitMs ?? 0 : 0)))))
  const from = ['/', ...rules.filter(rule => rule.at !== '/' && about(rule, 'govern')).map(rule => rule.at)]
  return Math.min(...from.filter(at => reaches(at, place)).flatMap(at => RULE_WORDS.map(word => waits(rules.filter(rule => reaches(at, rule.at)), word))))
}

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
  /** 0: from one moment to the next. `Infinity`: never. */
  readonly noticeMs: number
  /** The soonest first. */
  readonly waiting: readonly WaitingChange[]
}

/** `place`: where the ledger is, its domain. */
export function rulesStand(regs: Pick<AuthorityRegisters, 'rules' | 'proposals'>, place = '/'): RulesStand {
  const rules = rulesAbove(regs, place), noticeMs = noticeAt(rules, place)
  /** The notice once this is carried out. */
  const after = (acts: readonly AuthorityAssertion[]): number => {
    const gone = new Set(acts.flatMap(a => (a.relation === 'end' ? [a.id] : a.relation === 'rule' && a.instead !== undefined ? [a.instead] : [])))
    const made = acts.flatMap((a): Rule[] => (a.relation === 'rule' && reaches(a.at, place) ? [{ ...a, id: '', by: null, author: '', madeMs: 0 }] : []))
    return noticeAt([...rules.filter(rule => !gone.has(rule.id)), ...made], place)
  }
  const waiting = [...regs.proposals].flatMap(([id, { assertions, ballots, passed }]): WaitingChange[] => {
    if (!passed) return []
    const then = after(assertions)
    return [{ id, assertions, decidedMs: Math.max(...ballots.map(ballot => ballot.passed?.atMs ?? 0)), dueMs: passed.dueMs, ...(then !== noticeMs && { noticeMs: then }) }]
  }).sort((a, b) => a.dueMs - b.dueMs || (a.id < b.id ? -1 : 1))
  return { decides: rules.some(rule => about(rule, 'govern') && rule.ways.some(way => typeof way === 'object')) ? 'voters' : 'owner', noticeMs, waiting }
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

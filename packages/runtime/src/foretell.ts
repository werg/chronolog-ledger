import type { AuthorityAssertion, DomainCandidate, LogSession } from '@chronolog/peer-session'
import { assetId, BOOK_QUESTIONS, bookTopicsAsked, decodeBookAnswers, encodeBookQuestions, equalBytes, fromHex, rulesHash, toHex, topic, topicIn, type BookQuestion, type LedgerRules } from '@chronolog-ledger/core'
import { type SignedEntry } from '@chronolog-ledger/kit'
import type { LedgerEntry } from './ledger-session.js'
import type { WaitingChange } from './notice.js'
import { bookOf } from './topics.js'

/** The one command of a ledger's rules. */
export const TRANSITION = 'entry'

/**
 * What a change of the rules that is decided and waits (Spec 12 §4) makes of a deal that is still open, as this device finds by trying it under both (§6):
 * - `same`: both carry it out, and it comes to the same.
 * - `refused`: it can be carried out now, and then no more. `code`: what the new rules say.
 * - `other`: both carry it out, and somebody gets or keeps something else.
 * - `over`: it ends by itself before those rules can hold.
 * - `untried`: it can't be carried out now either, such as while somebody has yet to agree, so a trial says nothing. `code`: why not.
 */
export type Foretold = { readonly kind: 'same' | 'other' | 'over' } | { readonly kind: 'refused' | 'untried'; readonly code: string }

interface Place { readonly session: LogSession; readonly domain: string; readonly any: string }

const ACCEPTED = 'accepted', OTHER_RULES = 'intent:other_rules'
type Rebind = Extract<AuthorityAssertion, { relation: 'bind' | 'rebind' }>
/** What a ledger is under an act, and the entry that a deal comes in: the same under both, since another money book stands only later. */
interface Under { rulesOf(act: Rebind): LedgerRules; entry(it: SignedEntry): Promise<LedgerEntry> }
/** `now`: an act that leaves the rules as they are (`LedgerSession.change({})`). */
export async function foretell({ session, domain, any }: Place, now: Rebind, change: WaitingChange, open: readonly SignedEntry[], { rulesOf, entry }: Under): Promise<Foretold[]> {
  const isOurs = (a: AuthorityAssertion): a is Rebind => (a.relation === 'bind' || a.relation === 'rebind') && a.topics.includes(any)
  const next = change.assertions.filter(isOurs).at(-1)
  const ends = ({ deal }: SignedEntry) => deal.validUntilMs !== null && deal.validUntilMs < BigInt(change.dueMs)
  if (!next) return open.map(it => ({ kind: ends(it) ? 'over' : 'same' }))
  const hash = rulesHash(rulesOf(next))
  // Both at the first moment at which the new rules can hold, so that nothing but the rules is different
  const authorTimeMs = Math.max(change.dueMs, session.nowMs()), before = await session.openCandidate(domain, { after: [now] })
  const after = await session.openCandidate(domain, { after: change.assertions }).catch((error: unknown) => { if ((error as { code?: unknown }).code !== 'CANDIDATE_BIND_REFUSED') throw error; return null })
  // Its program can't take the ledger over, and in the log the one before it goes on
  if (after === null) return open.map(it => ({ kind: ends(it) ? 'over' : 'same' }))
  const out: Foretold[] = []
  for (const it of open) {
    const { rules } = it.own
    if (ends(it)) out.push({ kind: 'over' })
    else if (rules !== null) out.push(equalBytes(rules, hash) ? { kind: 'same' } : { kind: 'refused', code: OTHER_RULES })
    else {
      const made = await entry(it)
      out.push(await compare(await tried(session, domain, before, it, made, authorTimeMs), () => tried(session, domain, after, it, made, authorTimeMs)))
    }
  }
  return out
}

/** What a trial came to. */
export interface Tried { readonly code: string; readonly found: readonly string[] }
export async function compare(was: Tried, then: () => Promise<Tried>): Promise<Foretold> {
  if (was.code !== ACCEPTED) return { kind: 'untried', code: was.code }
  const is = await then()
  if (is.code !== ACCEPTED) return { kind: 'refused', code: is.code }
  return { kind: was.found.length === is.found.length && was.found.every((x, i) => x === is.found[i]) ? 'same' : 'other' }
}

/** What it comes to there: the balances of everybody whose account it uses in every asset it speaks of, the rows it lays or takes from, and the state of the accounts it asks. */
async function tried(session: LogSession, domain: string, at: DomainCandidate, { deal }: SignedEntry, { payload, content }: LedgerEntry, authorTimeMs: number): Promise<Tried> {
  const book = bookOf(domain), done = await at.simulate([{ topic: book, command: TRANSITION, input: payload }], { authorTimeMs, content }), [outcome] = done.outcomes
  if (outcome?.status !== 'accepted') return { code: outcome?.reason ?? 'refused', found: [] }
  const uses = (await session.boundOf(book, payload))?.topics ?? []
  const ids = (kind: 'account' | 'row' | 'state') => uses.flatMap(({ name }) => { const [is, id, ...more] = name.slice(book.length + 1).split('/'); return is === kind && id && !more.length ? [fromHex(id)] : [] })
  const laid = await askAt(at, book, ids('row').map(rowId => ({ kind: 'row' as const, rowId })))
  const assets = new Map([
    ...deal.rows.flatMap(r => (r.kind === 'row' ? [] : [r.resourceId])), ...laid.flatMap(row => (row ? [row.resourceId] : [])), ...deal.wants.map(w => w.of), ...deal.definitions.map(assetId),
  ].map(id => [toHex(id), id]))
  const questions: BookQuestion[] = [
    ...ids('account').flatMap(owner => [...assets.values()].map(resourceId => ({ kind: 'balance' as const, owner, resourceId }))), ...ids('row').map(rowId => ({ kind: 'row' as const, rowId })),
  ]
  // Only an account's own program can read its state, so that is compared by its root
  return { code: ACCEPTED, found: [...(await askAt(done, book, questions)).map(said), ...ids('state').map(id => said(done.topicState(topicIn(book, topic('state', id)))))] }
}
const said = (value: unknown): string => JSON.stringify(value, (_, x: unknown) => (typeof x === 'bigint' ? `${x}n` : x instanceof Uint8Array ? toHex(x) : x)) ?? ''
const askAt = async <const Q extends readonly BookQuestion[]>(at: Pick<DomainCandidate, 'query'>, book: string, questions: Q) =>
  decodeBookAnswers(questions, await at.query(book, { name: BOOK_QUESTIONS, ask: encodeBookQuestions(questions), topics: bookTopicsAsked(questions).map(own => topicIn(book, own)) }) as Uint8Array)

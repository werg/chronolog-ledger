import type { AuthorityAssertion, DomainCandidate, LogSession } from '@chronolog/peer-session'
import {
  assetId, decodeAnswers, encodeQuestions, equalBytes, fromHex, LEDGER_QUESTIONS, modulesAsked, nameBelow, rulesHash, toHex, topicIn, topicsAsked, topic,
  type IntentBody, type LedgerRules, type Question,
} from '@chronolog-ledger/core'
import type { WaitingChange } from './notice.js'

/** The one command of a ledger's program. */
export const TRANSITION = 'transition'

/**
 * What a change of the rules that is decided and waits (Spec 12 §4) makes of a transaction that is still open, as this device finds by trying it under both (§6):
 * - `same`: both carry it out, and it comes to the same.
 * - `refused`: it can be carried out now, and then no more. `code`: what the new rules say.
 * - `other`: both carry it out, and somebody gets or keeps something else.
 * - `over`: it ends by itself before those rules can hold.
 * - `untried`: it can't be carried out now either, such as while somebody has yet to agree, so a trial says nothing. `code`: why not.
 */
export type Foretold = { readonly kind: 'same' | 'other' | 'over' } | { readonly kind: 'refused' | 'untried'; readonly code: string }

/** What is asked about, with the entry it would come in. */
export interface Open { readonly body: IntentBody; readonly payload: Uint8Array }
interface Place { readonly session: LogSession; readonly domain: string; readonly any: string }

const ACCEPTED = 'accepted', OTHER_RULES = 'intent:other_rules'
type Rebind = Extract<AuthorityAssertion, { relation: 'bind' | 'rebind' }>
/** `now`: an act that leaves the rules as they are (`LedgerSession.change({})`). `rulesOf`: the ledger's rules under an act. */
export async function foretell({ session, domain, any }: Place, now: Rebind, change: WaitingChange, open: readonly Open[], rulesOf: (act: Rebind) => LedgerRules): Promise<Foretold[]> {
  const isOurs = (a: AuthorityAssertion): a is Rebind => (a.relation === 'bind' || a.relation === 'rebind') && a.topics.includes(any)
  const next = change.assertions.filter(isOurs).at(-1)
  const ends = ({ body }: Open) => body.validUntilMs !== null && body.validUntilMs < BigInt(change.dueMs)
  if (!next) return open.map(it => ({ kind: ends(it) ? 'over' : 'same' }))
  const hash = rulesHash(rulesOf(next))
  // Both at the first moment at which the new rules can hold, so that nothing but the rules is different
  const authorTimeMs = Math.max(change.dueMs, session.nowMs()), before = await session.openCandidate(domain, { after: [now] })
  const after = await session.openCandidate(domain, { after: change.assertions }).catch((error: unknown) => { if ((error as { code?: unknown }).code !== 'CANDIDATE_BIND_REFUSED') throw error; return null })
  // Its program can't take the ledger over, and in the log the one before it goes on
  if (after === null) return open.map(it => ({ kind: ends(it) ? 'over' : 'same' }))
  const out: Foretold[] = []
  for (const it of open) {
    const { rules } = it.body
    if (ends(it)) out.push({ kind: 'over' })
    else if (rules !== null) out.push(equalBytes(rules, hash) ? { kind: 'same' } : { kind: 'refused', code: OTHER_RULES })
    else out.push(await compare(await tried(session, domain, any, before, it, authorTimeMs), () => tried(session, domain, any, after, it, authorTimeMs)))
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

/** What it comes to there: the balances of everybody whose account it uses in every asset it speaks of, the rows it lays or takes from, and the state of the things it asks. */
async function tried(session: LogSession, domain: string, any: string, at: DomainCandidate, { body, payload }: Open, authorTimeMs: number): Promise<Tried> {
  const done = await at.simulate([{ topic: topicIn(domain, topic('account', body.once.at)), command: TRANSITION, input: payload }], { authorTimeMs, content: modulesAsked(payload) }), [outcome] = done.outcomes
  if (outcome?.status !== 'accepted') return { code: outcome?.reason ?? 'refused', found: [] }
  const uses = (await session.boundOf(any, payload))?.topics ?? []
  const ids = (kind: string) => uses.flatMap(({ name }) => { const own = nameBelow(domain, name); return own?.startsWith(kind + '/') ? [fromHex(own.slice(kind.length + 1))] : [] })
  const laid = await askAt(at, domain, any, ids('row').map(rowId => ({ kind: 'row' as const, rowId })))
  const assets = new Map([
    ...body.rows.flatMap(r => (r.kind === 'row' ? [] : [r.resourceId])), ...laid.flatMap(row => (row ? [row.resourceId] : [])), ...body.wants.map(w => w.of), ...body.definitions.map(assetId),
  ].map(id => [toHex(id), id]))
  const questions: Question[] = [
    ...ids('account').flatMap(owner => [...assets.values()].map(resourceId => ({ kind: 'balance' as const, owner, resourceId }))), ...ids('row').map(rowId => ({ kind: 'row' as const, rowId })),
    ...body.asks.flatMap(x => x.reads.flatMap(({ at: whose, key: rowKey }) => { const thing = whose ?? x.thing; return thing ? [{ kind: 'state' as const, thing, rowKey }] : [] })),
  ]
  return { code: ACCEPTED, found: (await askAt(done, domain, any, questions)).map(said) }
}
const said = (value: unknown): string => JSON.stringify(value, (_, x: unknown) => (typeof x === 'bigint' ? `${x}n` : x instanceof Uint8Array ? toHex(x) : x)) ?? ''
const askAt = async <const Q extends readonly Question[]>(at: Pick<DomainCandidate, 'query'>, domain: string, any: string, questions: Q) =>
  decodeAnswers(questions, await at.query(any, { name: LEDGER_QUESTIONS, ask: encodeQuestions(questions), topics: topicsAsked(questions).map(own => topicIn(domain, own)) }) as Uint8Array)

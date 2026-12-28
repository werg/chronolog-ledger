import { amount, type Path } from '@chronolog/peer-session/canonical'
import { toHex } from './ids.js'
import type { BookQuestion, RulesQuestion } from './questions.js'
import { frozenId, markPlace, type Mark } from './transition.js'
import type { Bytes32 } from './types.js'

/** Where a row lies in a ledger's state: its topic (relative to `book` or `rules`), the table there, and its key (Spec 05 §1). */
export type RowKey = readonly [topic: string, table: string, key: Uint8Array]

export const topic = (kind: 'account' | 'asset' | 'frozen' | 'row' | 'state' | 'supply', id: Bytes32): string =>
  `${kind}/${toHex(id)}`

/** Topic name below the bound domain: `frozen/<id>` at layer 1, `book/<kind>/<id>` at layers 2 & 3. */
export const ledgerTopic = (kind: 'account' | 'asset' | 'frozen' | 'row' | 'state' | 'supply', id: Bytes32): string =>
  kind === 'frozen' ? `frozen/${toHex(id)}` : `book/${kind}/${toHex(id)}`

/** The whole name, from the root of its log on, of what the program at `domain` calls `own`. */
export const topicIn = (domain: string, own: string): string =>
  domain === '/' ? own : own === '' ? domain : `${domain}/${own}`

/** What the program at `domain` calls the log topic `name`, or null if it isn't below there. */
export const nameBelow = (domain: string, name: string): string | null =>
  domain === '/' ? name : name === domain ? '' : name.startsWith(domain + '/') ? name.slice(domain.length + 1) : null

/** The place of a mark (within `book`). */
export function markKey(topicName: string, mark: Mark): RowKey {
  const { table, key } = markPlace(mark)
  return [topicName, table, key]
}
/** The place of a laid row (within `book`). */
export const rowKey = (id: Bytes32): RowKey => [topic('row', id), 'rows', new Uint8Array()]
/** The place of a row that an account's program keeps (within `book/state/<id>`). */
export const stateKey = (at: Bytes32, key: Uint8Array): RowKey => [topic('state', at), 'state', key]
/** The place of a free balance (within `book/account/<who>`). */
export const balanceKey = (who: Bytes32, asset: Bytes32): RowKey => [topic('account', who), 'balances', asset]
/** The place of a freeze row (within `frozen/<id>`). */
export const frozenKey = (owner: Bytes32, asset: Bytes32): RowKey => [topic('frozen', frozenId(owner, asset)), 'frozen', new Uint8Array()]

/** Tables of which a topic has one row, with an empty key. */
const ONE_ROW: ReadonlySet<string> = new Set(['definitions', 'rows', 'supply', 'frozen'])

/** Segments for a full topic name (`domain` + `own`), terminated by `''`. */
export function topicSegments(domain: string, own: string): string[] {
  const full = topicIn(domain, own)
  const segs = full.split('/').filter(s => s.length > 0)
  segs.push('')
  return segs
}

/**
 * Where a row stands in Chronolog's domain state tree (`docs/STATE_TREE.md`, Spec 05 §1):
 * `[...topicSegments(domain, fullOwn), ...tablePath]` where `book/*` prefixes book-owned topics.
 */
export function statePath(domain: string, [own, table, key]: RowKey): Path {
  const fullOwn = own.startsWith('frozen/') || own.startsWith('book/') || own === 'book' || own === '' ? own : `book/${own}`
  const prefix = topicSegments(domain, fullOwn)
  if (table === 'balances') return [...prefix, ...amount(table, key)]
  if (table === 'state') return [...prefix, key]
  return ONE_ROW.has(table) ? [...prefix, table] : [...prefix, table, key]
}

/** Topics below `book` needed to answer `BookQuestion[]`. */
export function bookTopicsAsked(questions: readonly BookQuestion[]): string[] {
  const of = (q: BookQuestion): string[] => {
    switch (q.kind) {
      case 'balance': return [topic('account', q.owner)]
      case 'resource': return [topic('asset', q.resourceId), topic('supply', q.resourceId)]
      case 'mark': return [q.topic]
      case 'state': return [topic('state', q.account)]
      case 'row': return [topic('row', q.rowId)]
      case 'limits': return []
    }
  }
  return [...new Set(questions.flatMap(of))]
}

/** Layer-1 `rules` topics needed to answer `RulesQuestion[]`. */
export function rulesTopicsAsked(questions: readonly RulesQuestion[]): string[] {
  const of = (q: RulesQuestion): string[] => {
    switch (q.kind) {
      case 'frozen': return [topic('frozen', frozenId(q.owner, q.resourceId))]
      case 'limits': return []
    }
  }
  return [...new Set(questions.flatMap(of))]
}

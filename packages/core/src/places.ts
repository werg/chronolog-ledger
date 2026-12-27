import { amount, type Path } from '@chronolog/peer-session/canonical'
import { admittedId, toHex } from './ids.js'
import type { Question } from './questions.js'
import { frozenId, markPlace, type Mark } from './transition.js'
import type { Bytes32 } from './types.js'

/** Where a row lies in a ledger's state: its topic, the table there and its key in that (Spec 05 §1). */
export type RowKey = readonly [topic: string, table: string, key: Uint8Array]
export const topic = (kind: 'account' | 'admitted' | 'asset' | 'frozen' | 'program' | 'row' | 'supply', id: Bytes32): string => kind + '/' + toHex(id)
/** The whole name, from the root of its log on, of what the program of the ledger at `domain` calls `own`. The program knows nothing of where its ledger stands. */
export const topicIn = (domain: string, own: string): string => domain === '/' ? own : `${domain}/${own}`
/** What that program calls the topic `name` of its log, or null if it isn't below there. */
export const nameBelow = (domain: string, name: string): string | null => domain === '/' ? name : name.startsWith(domain + '/') ? name.slice(domain.length + 1) : null
/** The place of a mark. */
export function markKey(topic: string, mark: Mark): RowKey {
  const { table, key } = markPlace(mark)
  return [topic, table, key]
}
/** The place of a row that was laid. */
export const rowKey = (id: Bytes32): RowKey => [topic('row', id), 'rows', new Uint8Array()]
/** The place of a row of a thing's state. Under an empty key stands which program it has. */
export const stateKey = (thing: Bytes32, key: Uint8Array): RowKey => [topic('account', thing), 'state', key]
export const balanceKey = (who: Bytes32, asset: Bytes32): RowKey => [topic('account', who), 'balances', asset]

/** Tables of which a topic has one row, with an empty key. */
const ONE_ROW: ReadonlySet<string> = new Set(['definitions', 'programs', 'rows', 'supply', 'frozen'])
/** Where a row stands in the tree of all topics (`crates/ledger/src/paths.rs`): below its topic, by its table's name and its key there. `domain`: where the ledger stands in the tree of its log. */
export const statePath = (domain: string, [own, table, key]: RowKey): Path =>
  [topicIn(domain, own), ...(table === 'balances' ? amount(table, key) : ONE_ROW.has(table) ? [table] : [table, key])]

/** The topics that questions are about. The program names each one it lacks; whoever brings them at once is asked once. */
export function topicsAsked(questions: readonly Question[]): string[] {
  const of = (q: Question): string[] => {
    switch (q.kind) {
      case 'balance': return [topic('account', q.owner)]
      case 'resource': return [topic('asset', q.resourceId), topic('supply', q.resourceId)]
      case 'mark': return [q.topic]
      case 'program': return [topic('program', q.program)]
      case 'state': return [topic('account', q.thing)]
      case 'frozen': return [topic('frozen', frozenId(q.owner, q.resourceId))]
      case 'row': return [topic('row', q.rowId)]
      case 'admitted': return [topic('admitted', admittedId(q.laws, q.module))]
      case 'limits': return []
    }
  }
  return [...new Set(questions.flatMap(of))]
}

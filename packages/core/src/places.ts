import { admittedId, concatBytes, memberId, toHex } from './ids.js'
import type { Question } from './questions.js'
import { frozenId, markPlace, type Mark } from './transition.js'
import type { Bytes32 } from './types.js'

/** Where a row lies in a ledger's state: its topic, the table there and its key in that (Spec 05 §1). */
export type RowKey = readonly [topic: string, table: string, key: Uint8Array]
export const topic = (kind: 'account' | 'admitted' | 'asset' | 'frozen' | 'member' | 'program' | 'row' | 'supply', id: Bytes32): string => kind + '/' + toHex(id)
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

/** Where a row stands in the tree of all topics: below its topic, by its table's number and its key there (`crates/ledger/src/state.rs`). Only for tables whose rows somebody is shown without the ledger. */
export const statePath = ([topic, table, key]: RowKey): [topic: string, ...steps: Uint8Array[]] => {
  const tag = Uint8Array.of(TABLES[table as keyof typeof TABLES])
  // The marks that go after their time are a map of their own, so that one write empties it
  return table === 'marks/even' || table === 'marks/odd' ? [topic, tag, key] : [topic, concatBytes(tag, key)]
}
const TABLES = { balances: 1, marks: 4, 'marks/even': 5, 'marks/odd': 6, rows: 8, state: 9, admitted: 11 } as const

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
      case 'share': return [topic('account', q.device), topic('member', memberId(q.seat))]
      case 'agreed': return [topic('account', q.owner)]
      case 'limits': return []
    }
  }
  return [...new Set(questions.flatMap(of))]
}

import { admittedId, concatBytes, toHex } from './ids.js'
import type { Question } from './questions.js'
import { markPlace, type Mark } from './transition.js'
import type { Bytes32 } from './types.js'

/** Where a row lies in a ledger's state: its topic, the table there and its key in that (Spec 05 §1). */
export type RowKey = readonly [topic: string, table: string, key: Uint8Array]
export const topic = (kind: 'account' | 'admitted' | 'asset' | 'program' | 'row' | 'supply', id: Bytes32): string => kind + '/' + toHex(id)
/** The place of an admitted `(laws, module)` record. */
export const admittedKey = (laws: Bytes32, module: Bytes32): RowKey => [topic('admitted', admittedId(laws, module)), 'admitted', new Uint8Array()]
/** The place of a checker's phase-1 anti-copying commitment. */
export const admitCommitKey = (laws: Bytes32, module: Bytes32, checker: Bytes32): RowKey => [topic('admitted', admittedId(laws, module)), 'admitted', concatBytes(Uint8Array.of(1), checker)]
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
/** The place of an account's 16-byte LE period work usage counter (`Table::Work`). */
export const workKey = (who: Bytes32): RowKey => [topic('account', who), 'work', new Uint8Array()]

/** Where a row stands in the tree of all topics: below its topic, by its table's number and its key there (`crates/ledger/src/state.rs`). Only for tables whose rows somebody is shown without the ledger. */
export const statePath = ([topic, table, key]: RowKey): [string, Uint8Array] => [topic, concatBytes(Uint8Array.of(TABLES[table as keyof typeof TABLES]), key)]
const TABLES = { balances: 1, marks: 4, rows: 8, state: 9, admitted: 11, work: 12 } as const

/** The topics that questions are about. The program names each one it lacks; whoever brings them at once is asked once. */
export function topicsAsked(questions: readonly Question[]): string[] {
  const of = (q: Question): string[] => {
    switch (q.kind) {
      case 'balance': return [topic('account', q.owner)]
      case 'resource': return [topic('asset', q.resourceId), topic('supply', q.resourceId)]
      case 'mark': return [q.topic]
      case 'program': return [topic('program', q.program)]
      case 'state': return [topic('account', q.thing)]
      case 'row': return [topic('row', q.rowId)]
      case 'admitted': return [topic('admitted', admittedId(q.laws, q.module))]
      case 'review': return q.intent.rows.flatMap(r => r.kind === 'row' ? [topic('row', r.rowId)] : [])
      case 'limits': return []
    }
  }
  return [...new Set(questions.flatMap(of))]
}

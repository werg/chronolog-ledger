import { encodeLedgerCbor, toCbor } from './cbor.js'
import { concatBytes, encodeUtf8LenPrefixed, sha256, toHex } from './ids.js'
import type { ImportedRow } from './imports.js'
import type { Question } from './questions.js'
import { heldRef, markPlace, type HeldRef, type Mark, type ObjectRef } from './transition.js'
import type { Bytes32 } from './types.js'

/** Where a row lies in a ledger's state: its topic, the table there and its key in that (Spec 05 §1). */
export type RowKey = readonly [topic: string, table: string, key: Uint8Array]
export const topic = (kind: 'account' | 'asset' | 'object' | 'program' | 'row' | 'supply', id: Bytes32): string => kind + '/' + toHex(id)
const topicHeld = (r: Pick<HeldRef, 'holder' | 'objectId'>) => r.holder ? topic('account', r.holder) : topic('object', r.objectId)

export const objectKey = (r: HeldRef): RowKey => [topicHeld(r), 'objects', r.objectId]
/** Where a topic keeps that something has happened. */
export function markKey(topic: string, mark: Mark): RowKey {
  const { table, key } = markPlace(mark)
  return [topic, table, key]
}
/** The mark that says an object was used up. */
export const usedKey = (r: HeldRef): RowKey => markKey(topicHeld(r), { kind: 'used', objectId: r.objectId, version: r.version })
/** A row that was laid. */
export const rowKey = (id: Bytes32): RowKey => [topic('row', id), 'rows', new Uint8Array()]
export const balanceKey = (who: Bytes32, asset: Bytes32): RowKey => [topic('account', who), 'balances', asset]
/** What an import shows, in the state of the ledger it is from. */
export const importedKey = (row: ImportedRow): RowKey => row.kind === 'object' ? objectKey(heldRef(row.object))
  : row.kind === 'account' ? balanceKey(row.principalId, row.resourceId) : markKey(topic('supply', row.actor), { kind: 'import', actor: row.actor, importId: row.importId })

/** Where a row stands in the tree of all topics: below its topic, by its table's number and its key there (`crates/ledger/src/state.rs`). Only for tables whose rows somebody is shown without the ledger. */
export const statePath = ([topic, table, key]: RowKey): [string, Uint8Array] => [topic, concatBytes(Uint8Array.of(TABLES[table as keyof typeof TABLES]), key)]
const TABLES = { balances: 1, intentions: 5, marks: 6, objects: 9 } as const

/** Chronolog's id of the effect that using up a contract's object writes, made from the entry's request (`commandRequestKey`): the key of its intention, and what a service knows it by. */
export const effectId = (request: Bytes32, used: ObjectRef): Bytes32 => sha256(concatBytes(encodeUtf8LenPrefixed('chronolog/interpretation/v1'), new Uint8Array(1),
  encodeLedgerCbor(toCbor({ kind: 'effect', value: { request: toHex(request), slot: `${toHex(used.objectId)}:${used.version}`, generation: 0n } }))))

/** The topics that questions are about. The program names each one it lacks; whoever brings them at once is asked once. */
export function topicsAsked(questions: readonly Question[]): string[] {
  const of = (q: Question): string[] => {
    switch (q.kind) {
      case 'object': return [topicHeld(q)]
      case 'balance': return [topic('account', q.owner)]
      case 'resource': return [topic('asset', q.resourceId), topic('supply', q.resourceId)]
      case 'grant': return [topic('account', q.giver)]
      case 'mark': return [q.topic]
      case 'program': return [topic('program', q.program)]
      case 'intention': return [topic('account', q.holder)]
      case 'row': return [topic('row', q.rowId)]
      case 'limits': return []
    }
  }
  return [...new Set(questions.flatMap(of))]
}

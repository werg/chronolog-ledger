import { asRecord, decodeLedgerCbor, encodeLedgerCbor, expectTag, MAX_CBOR_BYTES, toCbor, type CborVal } from './cbor.js'
import { amount, digest, domainId, fields, flag, list, nullable, raw, str, u64, type Reader } from './reader.js'
import {
  decodeConsumedMarker, decodeGrantRecord, decodeLaidRow, decodeResourceDescriptor, decodeSupplyRecord, decodeUnitMarker, decodeVersionedObject,
  type ConsumedMarker, type GrantRecord, type HeldRef, type LaidRow, type Once, type ResourceDescriptor, type SupplyRecord, type UnitMarker, type VersionedObject,
} from './transition.js'
import type { Bytes32, U64 } from './types.js'
import type { U256 } from './u256.js'

/** What a ledger's program answers about a state, whichever replica holds it (`crates/ledger/src/query.rs`). Whoever asks brings the topics it is about; the program says which one is lacking. */
export const LEDGER_QUESTIONS = 'ledger/read/1'

/** When something of another ledger was used up here, by the transaction's time. */
export interface ImportMarker { readonly atMs: U64; readonly txId: Bytes32; readonly sourceLogId: Bytes32; readonly sourceDomainId: string }
/** What a ledger allows, by its config and by its program. */
export interface LedgerLimits { readonly maxFuel: U64; readonly open: boolean; readonly checkable: boolean; readonly bounds: Readonly<Record<string, bigint>> }

export type Question =
  /** The object in whatever version it has. `holder`: the account that holds it, null for one with a topic of its own. */
  | { readonly kind: 'object'; readonly holder: Bytes32 | null; readonly objectId: Bytes32 }
  | { readonly kind: 'consumed'; readonly objectRef: HeldRef }
  | { readonly kind: 'balance'; readonly owner: Bytes32; readonly resourceId: Bytes32 }
  | { readonly kind: 'resource'; readonly resourceId: Bytes32 }
  | { readonly kind: 'grant'; readonly giver: Bytes32; readonly timeMs: U64; readonly objectId: Bytes32 }
  | { readonly kind: 'once'; readonly once: Once }
  /** `topic`: of the contract or the supply it was used up for. */
  | { readonly kind: 'import'; readonly actor: Bytes32; readonly topic: string; readonly importId: Bytes32 }
  /** Whether the ledger has a program, or with `bytes` the program itself. */
  | { readonly kind: 'program'; readonly bytes: boolean; readonly program: Bytes32 }
  | { readonly kind: 'intention'; readonly holder: Bytes32; readonly effectId: Bytes32 }
  | { readonly kind: 'row'; readonly rowId: Bytes32 }
  | { readonly kind: 'unit'; readonly unit: Bytes32; readonly resourceId: Bytes32 }
  | { readonly kind: 'limits' }

interface Answers {
  object: VersionedObject | null
  consumed: ConsumedMarker | null
  balance: U256
  resource: { readonly definition: ResourceDescriptor; readonly supply: SupplyRecord } | null
  /** The grant and those it came from, nearest first, and the most that may still be spent by them now; null for no limit. */
  grant: { readonly grants: readonly GrantRecord[]; readonly left: U256 | null } | null
  /**
   * `txId`: the transaction that was carried out under this `once`. Without one, `known` says whether the state can still tell:
   * true for "not carried out yet", false when the marks of that time are gone. Then only the log's history can.
   */
  once: { readonly txId: Bytes32 | null; readonly known: boolean }
  import: ImportMarker | null
  program: Uint8Array | boolean
  /** What a settled contract wrote to the outside, by Chronolog's id for it. */
  intention: { readonly id: Bytes32; readonly topic: string; readonly payload: CborVal } | null
  /** One that was laid, as long as something is left in it. */
  row: LaidRow | null
  unit: UnitMarker | null
  limits: LedgerLimits
}
export type Answer<Q extends Question> = Q extends { readonly kind: 'program'; readonly bytes: true } ? Uint8Array | null : Q extends { readonly kind: 'program'; readonly bytes: false } ? boolean : Answers[Q['kind']]

const bounds: Reader<Record<string, bigint>> = v => Object.fromEntries(Object.entries(asRecord(v)).map(([name, n]) => [name, u64(n)]))
const read: { [K in Question['kind']]: Reader<unknown> } = {
  object: nullable(decodeVersionedObject), consumed: nullable(decodeConsumedMarker), balance: amount,
  resource: nullable(fields({ definition: decodeResourceDescriptor, supply: decodeSupplyRecord })),
  grant: nullable(fields({ grants: list(decodeGrantRecord), left: nullable(amount) })),
  once: v => { const { txId, known, ...more } = asRecord(v); if (Object.keys(more).length) throw new TypeError('once'); return { txId: txId ? digest(txId) : null, known: flag(known!) } },
  import: nullable(fields<ImportMarker>({ atMs: u64, txId: digest, sourceLogId: digest, sourceDomainId: domainId })),
  program: v => v.tag === 'bool' ? v.value : nullable(raw)(v),
  intention: nullable(fields({ id: digest, topic: str, payload: v => v })), row: nullable(decodeLaidRow), unit: nullable(decodeUnitMarker),
  limits: fields<LedgerLimits>({ maxFuel: u64, open: flag, checkable: flag, bounds }),
}

export const encodeQuestions = (questions: readonly Question[]): Uint8Array => encodeLedgerCbor(toCbor(questions))
/** The answers in the order of the questions. */
export function decodeAnswers<const Q extends readonly Question[]>(questions: Q, bytes: Uint8Array): { -readonly [I in keyof Q]: Answer<Q[I]> } {
  const { items } = expectTag(decodeLedgerCbor(bytes, MAX_CBOR_BYTES), 'array')
  if (items.length !== questions.length) throw new TypeError('answers')
  return questions.map((q, i) => { const a = read[q.kind](items[i]!); return q.kind === 'program' && !q.bytes ? a === true : a }) as never
}

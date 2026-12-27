import { decodeLedgerCbor, expectTag, MAX_CBOR_BYTES } from './cbor.js'
import { amount, asRecordOf, choice, flag, id, list, nullable, raw, record, str, u32, u64, type Codec, type Of } from './codec.js'
import { Fees } from './findings.js'
import { AdmittedRecord, Definition, Frozen, LaidRow, Mark, Marked, SupplyRecord } from './transition.js'

/** What a ledger's program answers about a state, whichever replica holds it (`crates/ledger/src/query.rs`). Whoever asks brings the topics it is about; the program says which one is lacking. */
export const LEDGER_QUESTIONS = 'ledger/read/1'

export const Question = choice({
  balance: { owner: id, resourceId: id },
  resource: { resourceId: id },
  /** Whether something has happened in a topic, given by its name: that of an account or of a supply. */
  mark: { mark: Mark, topic: str },
  /** Whether the ledger has a program, or with `bytes` the program itself. */
  program: { program: id, bytes: flag },
  /** What stands in a thing's state, or under an empty key which program it has. */
  state: { thing: id, rowKey: raw },
  row: { rowId: id },
  /** Whether somebody is frozen in an asset, or in what a unit of a collection is in rows (`unitAsset`). */
  frozen: { owner: id, resourceId: id },
  /** Permanent admission record for `(laws, module)`, if admitted. */
  admitted: { laws: id, module: id },
  /** What a member of the log, by their seat, still has for nothing at a time, and until when the ledger knows this device as theirs. */
  share: { seat: u32, nowMs: u64, device: id },
  /** The number after the highest under which somebody paid for the entry of another key. It and the 63 after it are free. */
  agreed: { owner: id },
  limits: {},
})
export type Question = Of<typeof Question>

const Answers = {
  balance: amount,
  resource: nullable(record({ definition: Definition, supply: SupplyRecord })),
  /**
   * Without a mark, `known` says whether the state can still tell: true for "it has not happened", false when the marks of that time are gone.
   * Then only the log's history can.
   */
  mark: record({ mark: nullable(Marked), known: flag }),
  state: nullable(raw),
  /** One that was laid, as long as something is left in it. */
  row: nullable(LaidRow),
  frozen: nullable(Frozen),
  /** Permanent admission record for `(laws, module)`, if admitted. */
  admitted: nullable(AdmittedRecord),
  /** None where the ledger gives nobody a share. `again`: when the next window begins. `until`: null for a device it was never shown. */
  share: nullable(record({ left: u64, again: u64, until: nullable(u64) })),
  agreed: u64,
  /** What a ledger allows, by its config and by its program, and what it takes for that. */
  limits: record({ maxFuel: u64, open: flag, checkable: flag, fees: nullable(Fees), bounds: asRecordOf(u64) }),
}
export type LedgerLimits = Of<typeof Answers.limits>
export type Answer<Q extends Question> = Q extends { readonly kind: 'program'; readonly bytes: true } ? Uint8Array | null : Q extends { readonly kind: 'program'; readonly bytes: false } ? boolean
  : Q['kind'] extends keyof typeof Answers ? Of<(typeof Answers)[Q['kind']]> : never
const answerOf = (q: Question): Codec<unknown> => (q.kind === 'program' ? q.bytes ? nullable(raw) : flag : Answers[q.kind]) as Codec<unknown>

export const encodeQuestions = (questions: readonly Question[]): Uint8Array => list(Question).encode(questions)
/** The answers in the order of the questions. */
export function decodeAnswers<const Q extends readonly Question[]>(questions: Q, bytes: Uint8Array): { -readonly [I in keyof Q]: Answer<Q[I]> } {
  const { items } = expectTag(decodeLedgerCbor(bytes, MAX_CBOR_BYTES), 'array')
  if (items.length !== questions.length) throw new TypeError('answers')
  return questions.map((q, i) => answerOf(q).read(items[i]!)) as never
}

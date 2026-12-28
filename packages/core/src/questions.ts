import { decodeLedgerCbor, expectTag, MAX_CBOR_BYTES } from './cbor.js'
import { amount, asRecordOf, choice, flag, id, list, nullable, raw, record, str, u64, type Codec, type Of } from './codec.js'
import { Definition, Frozen, LaidRow, Mark, Marked, SupplyRecord } from './transition.js'

/** Layer-2 money book read queries and row indexing (`crates/book/src/query.rs`). */
export const BOOK_QUESTIONS = 'ledger/book/1'
export const BOOK_ROWS = 'ledger/rows/1'

/** Layer-1 rules read queries and row indexing (`crates/rules/src/query.rs`). */
export const RULES_QUESTIONS = 'ledger/rules/1'
export const RULES_ROWS = 'ledger/rows/1'

export const BookQuestion = choice({
  balance: { owner: id, resourceId: id },
  resource: { resourceId: id },
  mark: { mark: Mark, topic: str },
  state: { account: id, rowKey: raw },
  row: { rowId: id },
  limits: {},
})
export type BookQuestion = Of<typeof BookQuestion>

export const RulesQuestion = choice({
  frozen: { owner: id, resourceId: id },
  limits: {},
})
export type RulesQuestion = Of<typeof RulesQuestion>

const BookAnswers = {
  balance: amount,
  resource: nullable(record({ definition: Definition, supply: SupplyRecord })),
  mark: record({ mark: nullable(Marked), known: flag }),
  state: nullable(raw),
  row: nullable(LaidRow),
  limits: record({ maxFuel: u64, noticeMs: u64, bounds: asRecordOf(u64) }),
}
export type BookLimits = Of<typeof BookAnswers.limits>
export type BookAnswer<Q extends BookQuestion> = Q['kind'] extends keyof typeof BookAnswers ? Of<(typeof BookAnswers)[Q['kind']]> : never

const RulesAnswers = {
  frozen: nullable(Frozen),
  limits: record({ maxFuel: u64, noticeMs: u64, checkable: flag, book: id }),
}
export type RulesLimits = Of<typeof RulesAnswers.limits>
export type RulesAnswer<Q extends RulesQuestion> = Q['kind'] extends keyof typeof RulesAnswers ? Of<(typeof RulesAnswers)[Q['kind']]> : never

export const encodeBookQuestions = (questions: readonly BookQuestion[]): Uint8Array => list(BookQuestion).encode(questions)
export function decodeBookAnswers<const Q extends readonly BookQuestion[]>(questions: Q, bytes: Uint8Array): { -readonly [I in keyof Q]: BookAnswer<Q[I]> } {
  const { items } = expectTag(decodeLedgerCbor(bytes, MAX_CBOR_BYTES), 'array')
  if (items.length !== questions.length) throw new TypeError('book answers')
  return questions.map((q, i) => (BookAnswers[q.kind] as Codec<unknown>).read(items[i]!)) as never
}

export const encodeRulesQuestions = (questions: readonly RulesQuestion[]): Uint8Array => list(RulesQuestion).encode(questions)
export function decodeRulesAnswers<const Q extends readonly RulesQuestion[]>(questions: Q, bytes: Uint8Array): { -readonly [I in keyof Q]: RulesAnswer<Q[I]> } {
  const { items } = expectTag(decodeLedgerCbor(bytes, MAX_CBOR_BYTES), 'array')
  if (items.length !== questions.length) throw new TypeError('rules answers')
  return questions.map((q, i) => (RulesAnswers[q.kind] as Codec<unknown>).read(items[i]!)) as never
}

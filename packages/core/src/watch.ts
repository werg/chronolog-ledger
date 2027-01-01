import { choice, domainId, id, list, nullable, raw, record, signature, str, u32, u64, type Of } from './codec.js'
import { fixedBytes, prefixedHash } from './ids.js'
import { ShownPart } from './imports.js'
import type { Bytes32 } from './types.js'

/**
 * Watch / vault step-verification wire types (`crates/contracts/watch/src/judge.rs`, Spec 07 §3 and §3.1).
 * Findings left the kernel: `watch` runs the other ledger's money book alone via Chronolog's `verdict` word.
 */

/** What a vault / watch pins of another ledger: its money book alone (`crates/contracts/watch/src/judge.rs`). */
export const BookOf = record({
  logId: id,
  domainId,
  program: id,
  config: raw,
})
export type BookOf = Of<typeof BookOf>
export const bookOfDigest = (b: BookOf): Bytes32 => prefixedHash('chronolog-ledger/book-of/v1', BookOf.encode(b))

/** One step committed in a watch claim's Merkle tree (Spec 07 §3.1). */
export const StepInput = record({
  atMs: u64,
  /** What the entry let the book take. */
  fuel: u32,
  given: raw,
  input: raw,
  shown: list(ShownPart),
  content: list(id),
})
export type StepInput = Of<typeof StepInput>

/** A transaction that home is asked to have carried out: what the book is asked, and the signatures that its rules would hand down (`BookInput`, `RulesToBook`), and what its entry declares, without the book itself. */
export const Carried = record({ content: list(id), input: raw, signatures: list(signature) })
export type Carried = Of<typeof Carried>
/** What it is called at home. It covers the signatures and the content, so nobody can show that the book refuses it by bringing bad ones, or by leaving a program out. */
export const carriedHash = (encoded: Uint8Array): Bytes32 => prefixedHash('chronolog-ledger/carried/v1', encoded)
export const stepInputHash = (encoded: Uint8Array): Bytes32 => prefixedHash('chronolog-ledger/step-input/v2', encoded)

const LEAF = { input: id, after: id, clockMs: u64, keysHash: nullable(id) }
export const StepLeaf = record(LEAF)
export type StepLeaf = Of<typeof StepLeaf>

const NOTHING = new Uint8Array(32)
const leafHash = (l: StepLeaf) =>
  prefixedHash('chronolog-ledger/step/v2', fixedBytes(l.input), fixedBytes(l.after), u64.encode(l.clockMs), nullable(id).encode(l.keysHash))
const nodeHash = (a: Bytes32, b: Bytes32) => prefixedHash('chronolog-ledger/steps/v1', a, b)

function levels(leaves: readonly StepLeaf[]): Bytes32[][] {
  const all = [leaves.map(leafHash)]
  let empty: Bytes32 = NOTHING
  for (let row = all[0]!; row.length > 1; all.push(row)) {
    const below = row, filler = empty
    row = Array.from({ length: Math.ceil(below.length / 2) }, (_, i) => nodeHash(below[2 * i]!, below[2 * i + 1] ?? filler))
    empty = nodeHash(filler, filler)
  }
  return all
}

export const stepsRoot = (leaves: readonly StepLeaf[]): Bytes32 => levels(leaves).at(-1)![0] ?? NOTHING
export function stepPath(leaves: readonly StepLeaf[], index: number): Bytes32[] {
  let empty: Bytes32 = NOTHING
  return levels(leaves).slice(0, -1).map((row, h) => {
    const sibling = row[(index >> h) ^ 1] ?? empty
    empty = nodeHash(empty, empty)
    return sibling
  })
}

export const Claim = record({
  book: id,
  from: id,
  /** Up to when `from` has everything: no step is dated before that. */
  fromMs: u64,
  to: id,
  throughMs: u64,
  count: u64,
  steps: id,
})
export type Claim = Of<typeof Claim>

export const stepKeysHash = (above: Bytes32 | null, topics: Bytes32 | null): Bytes32 | null =>
  above || topics ? prefixedHash('chronolog/step-keys/v1', above ?? NOTHING, topics ?? NOTHING) : null

export const Above = record({
  topics: list(record({ name: str, root: nullable(id) })),
  witness: raw,
  keys: nullable(raw),
})
export type Above = Of<typeof Above>

export const ShownStep = record({
  input: raw,
  after: id,
  clockMs: u64,
  keysHash: nullable(id),
})
export type ShownStep = Of<typeof ShownStep>

export const Evidence = choice({
  data: { steps: list(ShownStep) },
  step: {
    bookOf: BookOf,
    input: raw,
    after: id,
    clockMs: u64,
    path: list(id),
    before: nullable(record({ ...LEAF, path: list(id) })),
    above: Above,
    witness: raw,
    editKeys: nullable(raw),
    committed: nullable(id),
  },
  refused: {
    bookOf: BookOf,
    above: Above,
    carried: raw,
    witness: raw,
  },
}).part()
export type Evidence = Of<typeof Evidence>

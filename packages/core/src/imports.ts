import { AMOUNT, AMOUNTS, type Path, type Step } from '@chronolog/peer-session/canonical'
import { choice, domainId, id, list, nullable, raw, record, str, u64, type Of } from './codec.js'
import { fromHex } from './ids.js'
import { balanceKey, stateKey, statePath, type RowKey } from './places.js'
import type { Bytes32 } from './types.js'

/** Whose word Chronolog checked for a shown part (`docs/SHOWN.md`). */
export const ShownFrom = choice({
  /** A source configured on this domain (`setSource`). */
  source: { name: str },
  /** A log that introduced itself without a source record. */
  log: { logId: id, domainId },
  /** Nobody's word: the contract compares `root` itself (such as a closed vault). */
  none: {},
})
export type ShownFrom = Of<typeof ShownFrom>

export type { Path }
/** What a step of a path is called by. */
const StepKey = choice({
  text: { value: str },
  index: { value: u64 },
  bytes: { value: raw },
})
/** One step of a path in a state tree of Chronolog. An amount, and a table of amounts, are never what a row with the same key is. */
export const PathStep = choice({
  text: { value: str },
  index: { value: u64 },
  bytes: { value: raw },
  amount: { step: StepKey },
  amounts: { step: StepKey },
})
export type PathStep = Of<typeof PathStep>

/** One proved row under a shown part's `root`. */
export const ShownEntryRow = record({
  path: list(PathStep),
  /** Null if nothing stands there (`found == false`); else the raw value bytes. */
  value: nullable(raw),
  /** Who took the row once in Chronolog (`OnceMarks`), if anyone. */
  taken: nullable(list(PathStep)),
})
export type ShownEntryRow = Of<typeof ShownEntryRow>

/** One checked shown part passed from Chronolog to a ledger fact (`crates/book/src/imports.rs`). */
export const ShownPart = record({
  of: ShownFrom,
  root: id,
  /** Up to when the source's state has everything; null where `of` is `none`. */
  throughMs: nullable(u64),
  rows: list(ShownEntryRow),
})
export type ShownPart = Of<typeof ShownPart>

/** How many bytes a transaction shows: as many as each program that is asked is given of it. It names at least so many (`Deal.shows`). */
export const shownSize = (parts: readonly ShownPart[]): number => parts.length === 0 ? 0 : list(ShownPart).encode([...parts]).length

const toStepKey = (step: Step): Of<typeof StepKey> => {
  if (typeof step === 'string') return { kind: 'text', value: step }
  if (step instanceof Uint8Array) return { kind: 'bytes', value: step }
  if (typeof step === 'object') throw new TypeError('path: an amount within an amount')
  return { kind: 'index', value: BigInt(step) }
}
/** A path as Chronolog has it, in the ledger's words. */
export const toPathSteps = (path: Path): PathStep[] =>
  path.map((step): PathStep => typeof step === 'object' && !(step instanceof Uint8Array) ? { kind: step[0] === AMOUNT ? 'amount' : 'amounts', step: toStepKey(step[1]) } : toStepKey(step))
/** The same path back. */
export const fromPathSteps = (path: readonly PathStep[]): Path => {
  const plain = ({ kind, value }: Of<typeof StepKey>) => kind === 'index' ? Number(value) : value
  return path.map((step): Step => step.kind === 'amount' ? [AMOUNT, plain(step.step)] : step.kind === 'amounts' ? [AMOUNTS, plain(step.step)] : plain(step))
}

/** Where a row of the ledger at `domain` stands in the state of its log: `['tree', ...domain, 'book', ...topic, '', ...tableAndKey]`. */
export const treeRowPath = (domain: string, key: RowKey): Path => ['tree', ...statePath(domain, key)]
/** Where a book row stands directly under the `book` branch root: `[...topic, '', ...tableAndKey]`. */
export const branchRowPath = ([own, table, key]: RowKey): Path => {
  const bare = own.startsWith('book/') ? own.slice('book/'.length) : own
  const segs = bare.split('/').filter(s => s.length > 0)
  const prefix: Path = [...segs, '']
  if (table === 'balances') return [...prefix, [AMOUNTS, table], [AMOUNT, key]]
  if (table === 'state') return [...prefix, key]
  return ['definitions', 'rows', 'supply'].includes(table) ? [...prefix, table] : [...prefix, table, key]
}
/** The same of a row of an account's state. */
export const stateRowPath = (domain: string, at: Bytes32, rowKey: Uint8Array): Path => treeRowPath(domain, stateKey(at, rowKey))
/** Which row of an account's state a path like that names, whatever ledger it is of. */
export function stateRowOf(path: Path): { readonly at: Bytes32; readonly key: Uint8Array } | null {
  const [book, kind, id, end, key] = path.slice(-5)
  return book === 'book' && kind === 'state' && typeof id === 'string' && end === '' && key instanceof Uint8Array ? { at: fromHex(id), key } : null
}
/** The same of what an account has of an asset. */
export const balanceRowPath = (domain: string, principal: Bytes32, resourceId: Bytes32): Path => treeRowPath(domain, balanceKey(principal, resourceId))

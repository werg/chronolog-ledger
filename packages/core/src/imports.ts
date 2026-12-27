import { choice, domainId, id, list, nullable, raw, record, str, u64, type Of } from './codec.js'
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

/** One step in a Chronolog state-tree path. */
export const PathStep = choice({
  text: { value: str },
  index: { value: u64 },
  bytes: { value: raw },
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

/** One checked shown part passed from Chronolog to a ledger fact (`crates/ledger/src/imports.rs`). */
export const ShownPart = record({
  of: ShownFrom,
  root: id,
  /** Up to when the source's state has everything; null where `of` is `none`. */
  throughMs: nullable(u64),
  rows: list(ShownEntryRow),
})
export type ShownPart = Of<typeof ShownPart>

/** How many bytes a transaction shows: as many as each thing that is asked is given of it. It names at least so many (`IntentBody.shows`). */
export const shownSize = (parts: readonly ShownPart[]): number => parts.length === 0 ? 0 : list(ShownPart).encode([...parts]).length

/** Convert a plain Chronolog path (`(string | number | Uint8Array)[]`) to `PathStep[]`. */
export const toPathSteps = (path: readonly (string | number | Uint8Array)[]): PathStep[] =>
  path.map((step): PathStep => typeof step === 'string' ? { kind: 'text', value: step } : typeof step === 'number' ? { kind: 'index', value: BigInt(step) } : { kind: 'bytes', value: step })

/** Path of a Ledger row in Chronolog's domain state tree (`['tree', <topic>, <tableTag || key>]`, and for a mark with a time `['tree', <topic>, <tableTag>, <key>]`). */
export const treeRowPath = (key: RowKey): [string, string, ...Uint8Array[]] => ['tree', ...statePath(key)]
/** Path of a thing's state row in Chronolog's domain state tree. */
export const stateRowPath = (thing: Bytes32, rowKey: Uint8Array): [string, string, ...Uint8Array[]] => treeRowPath(stateKey(thing, rowKey))
/** Path of an account balance row in Chronolog's domain state tree. */
export const balanceRowPath = (principal: Bytes32, resourceId: Bytes32): [string, string, ...Uint8Array[]] => treeRowPath(balanceKey(principal, resourceId))

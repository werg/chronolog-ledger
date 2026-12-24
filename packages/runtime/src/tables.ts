import type { BatchChanges } from '@chronolog/peer-session'
import {
  asRecord, decodeBalance, decodeLedgerCbor, Definition, expectTag, LaidRow, MAX_CBOR_BYTES, SupplyRecord, toHex, type Bytes32, type CborVal,
} from '@chronolog-ledger/core'

/** The form in which the ledger's program says what differs between two states (`crates/ledger/src/query.rs`). */
export const LEDGER_ROWS = 'ledger/rows/1'

/** Which things to find. A thing must match all that is given; nothing given is all of them. */
export interface ThingFilter {
  readonly thing?: Bytes32
  /** With this program, by its id. */
  readonly program?: Bytes32
  /** With this person, thing or asset somewhere in its state, as far as that is written in canonical CBOR. */
  readonly named?: Bytes32
}
/** Which of the rows that were laid to find (`ThingFilter`). */
export interface RowFilter {
  readonly owner?: Bytes32
  /** Somebody its terms name: who may take from it, or to whom alone it may go. */
  readonly named?: Bytes32
  readonly asset?: Bytes32
}

/** What a device has at hand by more than its place. Whoever knows the place asks the program (`LedgerSession.read`). */
interface Kept { balances: bigint; definitions: Definition; supply: SupplyRecord; rows: LaidRow; state: Uint8Array }
type Table = keyof Kept
const bytes = (v: CborVal) => expectTag(v, 'bytes').value
const READ: { readonly [T in Table]: (row: CborVal) => Kept[T] } = {
  balances: v => decodeBalance(bytes(v)), definitions: v => Definition.read(v), supply: v => SupplyRecord.read(v), rows: v => LaidRow.read(v), state: bytes }
const isKept = (table: string): table is Table => Object.hasOwn(READ, table)
/** `key`: the parts of the row's key, as a program of this interface gives them. */
export interface Filed<T extends Table> { readonly key: readonly Uint8Array[]; readonly row: Kept[T] }
interface Entry { readonly key: readonly Uint8Array[]; readonly row: unknown; readonly labels: readonly string[] }

/**
 * This device's own tables of the ledger, filed by whom and what each row is about. They are not part of the
 * ledger's state: they are made from it and can be made again at any time. To follow a new state, whether the
 * next one or one that a late entry changed, a device is told only what differs.
 */
export class LedgerTables<State> {
  private at: State | null = null
  private readonly rows = new Map<string, Entry>()
  private readonly by = new Map<string, Set<string>>()
  private turn: Promise<unknown> = Promise.resolve()
  constructor(private readonly source: {
    /** The state now. */
    now(): State
    /** What differs between two states, from nothing if `from` is null. It throws where a part of one is not to be had. */
    changes(from: State | null, to: State, take: (topic: string, part: BatchChanges) => void): Promise<void>
    same(a: State, b: State): boolean
    /** It is not asked about again. */
    done(state: State): void
  }) {}

  /** The rows of `table` as of now with all of `labels`, in the order of their keys. Beside the program's own labels each has `id`, the last part of its key. */
  find<T extends Table>(table: T, labels: Readonly<Record<string, Uint8Array | undefined>> = {}): Promise<Filed<T>[]> {
    const found = this.turn.then(async () => { await this.follow(); return this.match(table, labels) })
    this.turn = found.catch(() => {})
    return found
  }

  private match<T extends Table>(table: T, labels: Readonly<Record<string, Uint8Array | undefined>>): Filed<T>[] {
    const wanted = [table, ...Object.entries(labels).flatMap(([name, value]) => value ? [`${table}/${name}/${toHex(value)}`] : [])]
    const [first, ...rest] = wanted.map(l => this.by.get(l) ?? new Set<string>()).sort((a, b) => a.size - b.size)
    return [...first!].filter(name => rest.every(s => s.has(name))).sort().map(name => {
      const { key, row } = this.rows.get(name)!
      return { key, row: structuredClone(row) as Kept[T] }
    })
  }

  private async follow() {
    const from = this.at, to = this.source.now()
    if (from !== null && this.source.same(from, to)) return this.source.done(to)
    const told: [topic: string, part: BatchChanges][] = []
    try {
      try {
        await this.source.changes(from, to, (topic, part) => { told.push([topic, part]) })
      } catch (error) {
        if (from === null) throw error
        // This device no longer has all of the older one
        told.length = 0
        await this.source.changes(null, to, (topic, part) => { told.push([topic, part]) })
        this.rows.clear()
        this.by.clear()
      }
    } catch (error) {
      this.source.done(to)
      throw error
    }
    for (const [topic, part] of told) this.take(topic, part)
    this.at = to
    if (from !== null) this.source.done(from)
  }

  private take(topic: string, { emptied, rows }: BatchChanges) {
    const of = topic.slice(topic.indexOf('/') + 1)
    for (const table of emptied) for (const name of [...this.by.get(table) ?? []]) if (name.startsWith(`${table}/${of}`)) this.drop(name)
    for (const { table, key, value, labels } of rows) {
      if (!isKept(table)) continue
      const name = `${table}/${toHex(key)}`
      this.drop(name)
      if (!value) continue
      const said = asRecord(decodeLedgerCbor(value, MAX_CBOR_BYTES))
      const parts = expectTag(said.key!, 'array').items.flatMap(k => k.tag === 'bytes' ? [k.value] : [])
      const entry: Entry = { key: parts, row: READ[table](said.row!), labels: [table, `${table}/id/${toHex(parts.at(-1)!)}`, ...[...labels].flatMap(([label, ids]) => ids.map(id => `${table}/${label}/${toHex(id)}`))] }
      this.rows.set(name, entry)
      for (const l of entry.labels) { const s = this.by.get(l); if (s) s.add(name); else this.by.set(l, new Set([name])) }
    }
  }
  private drop(name: string) {
    for (const l of this.rows.get(name)?.labels ?? []) { const s = this.by.get(l)!; s.delete(name); if (!s.size) this.by.delete(l) }
    this.rows.delete(name)
  }
}

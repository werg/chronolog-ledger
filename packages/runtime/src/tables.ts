import type { BatchChanges, TakeChanges } from '@chronolog/peer-session'
import {
  asRecord, codec, decodeLedgerCbor, Definition, expectTag, fromHex, MAX_CBOR_BYTES, SupplyRecord, toHex, type Bytes32, type CborVal,
} from '@chronolog-ledger/core'

/** Which contracts to find, which are accounts with a program. One must match all that is given; nothing given is all of them. */
export interface ContractFilter {
  readonly at?: Bytes32
  /** With this program, by its id. */
  readonly program?: Bytes32
  /** With this person, account or asset somewhere in its state, as far as that is written in canonical CBOR. */
  readonly named?: Bytes32
}
/** What a device has at hand by more than its place. Whoever knows the place asks the program (`LedgerSession.read`). `contracts`: the program of each. */
interface Kept { balances: bigint; definitions: Definition; supply: SupplyRecord; state: Uint8Array; contracts: Uint8Array }
type Table = keyof Kept
/** The money book's own tables, whose rows say themselves whose they are. */
const READ: { readonly [T in Exclude<Table, 'state' | 'contracts'>]: (row: CborVal) => Kept[T] } = {
  balances: v => codec.amount.read(v), definitions: v => Definition.read(v), supply: v => SupplyRecord.read(v) }
const isKept = (table: string): table is keyof typeof READ => Object.hasOwn(READ, table)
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
  /** The topic of each contract that the tables have, by where it is. */
  private readonly topics = new Map<string, string>()
  private turn: Promise<unknown> = Promise.resolve()
  constructor(private readonly source: {
    /** The state now. */
    now(): State
    /** What differs between two states, from nothing if `from` is null. It throws where a part of one is not to be had. */
    changes(from: State | null, to: State, take: TakeChanges): Promise<void>
    same(a: State, b: State): boolean
    /** Whether anything stands at `topic`. */
    stands(state: State, topic: string): boolean
  }) {}

  /** Run one or more table queries against a single synchronized snapshot. */
  read<R>(fn: (match: <T extends Table>(table: T, labels?: Readonly<Record<string, Uint8Array | undefined>>) => Filed<T>[]) => R): Promise<R> {
    const found = this.turn.then(async () => { await this.follow(); return fn((table, labels = {}) => this.match(table, labels)) })
    this.turn = found.catch(() => {})
    return found
  }

  /** The rows of `table` as of now with all of `labels`, in the order of their keys. Beside the program's own labels each has `id`, the last part of its key. */
  find<T extends Table>(table: T, labels: Readonly<Record<string, Uint8Array | undefined>> = {}): Promise<Filed<T>[]> {
    return this.read(match => match(table, labels))
  }

  private match<T extends Table>(table: T, labels: Readonly<Record<string, Uint8Array | undefined>>): Filed<T>[] {
    const wanted = [table, ...Object.entries(labels).flatMap(([name, value]) => value ? [`${table}/${name}/${toHex(value)}`] : [])]
    const [first, ...rest] = wanted.map(l => this.by.get(l) ?? new Set<string>()).sort((a, b) => a.size - b.size)
    return [...first!].filter(name => rest.every(s => s.has(name))).sort().map(name => {
      const { key, row } = this.rows.get(name)!
      return { key, row: cloneRow(row) as Kept[T] }
    })
  }

  private async follow() {
    const from = this.at, to = this.source.now()
    if (from !== null && this.source.same(from, to)) return
    const told: Parameters<TakeChanges>[] = []
    try {
      await this.source.changes(from, to, (...part) => { told.push(part) })
    } catch (error) {
      if (from === null) throw error
      // This device no longer has all of the older one
      told.length = 0
      await this.source.changes(null, to, (...part) => { told.push(part) })
      this.rows.clear()
      this.by.clear()
      this.topics.clear()
    }
    for (const [topic, part, by] of told) if (by) this.takeState(topic, part, by); else this.take(topic, part)
    this.dropGone(to)
    this.at = to
  }
  /**
   * A contract that a later state has not: what began it was withdrawn, or is refused now that an earlier entry came
   * late. `changes` tells nothing of a topic that is gone, so each one is looked for.
   */
  private dropGone(to: State) {
    for (const [of, topic] of this.topics) {
      if (this.source.stands(to, topic)) continue
      for (const name of [...this.by.get(`state/at/${of}`) ?? []]) this.drop(name)
      this.drop(`contracts/${of}`)
      this.topics.delete(of)
    }
  }

  private take(topic: string, { emptied, rows }: BatchChanges) {
    const of = topic.slice(topic.lastIndexOf('/') + 1)
    for (const table of emptied) for (const name of [...this.by.get(table) ?? []]) if (name.startsWith(`${table}/${of}`)) this.drop(name)
    for (const { table, key, value, labels } of rows) {
      if (!isKept(table)) continue
      const name = `${table}/${toHex(key)}`
      if (!value) { this.drop(name); continue }
      const said = asRecord(decodeLedgerCbor(value, MAX_CBOR_BYTES))
      const parts = expectTag(said.key!, 'array').items.flatMap(k => k.tag === 'bytes' ? [k.value] : [])
      this.put(name, parts, READ[table](said.row!), [table, `${table}/id/${toHex(parts.at(-1)!)}`, ...labelled(table, labels)])
    }
  }
  /** What a contract says of its own topic. Its parts keep what is theirs to themselves. */
  private takeState(topic: string, { emptied, rows }: BatchChanges, by: { readonly topic: string; readonly program: string }) {
    const of = topic.slice(topic.lastIndexOf('/') + 1), at = fromHex(of)
    if (by.topic !== topic || !topic.endsWith(`state/${of}`)) return
    if (emptied.length) for (const name of [...this.by.get(`state/at/${of}`) ?? []]) this.drop(name)
    const program = fromHex(by.program)
    this.put(`contracts/${of}`, [at], program, ['contracts', `contracts/at/${of}`, `contracts/program/${by.program}`])
    this.topics.set(of, topic)
    for (const { key, value, labels } of rows) {
      const name = `state/${of}/${toHex(key)}`
      if (value) this.put(name, [at, key], value, ['state', `state/at/${of}`, ...labelled('state', labels)])
      else this.drop(name)
    }
  }
  private put(name: string, key: readonly Uint8Array[], row: unknown, labels: readonly string[]) {
    this.drop(name)
    this.rows.set(name, { key, row, labels })
    for (const l of labels) { const s = this.by.get(l); if (s) s.add(name); else this.by.set(l, new Set([name])) }
  }
  private drop(name: string) {
    for (const l of this.rows.get(name)?.labels ?? []) { const s = this.by.get(l)!; s.delete(name); if (!s.size) this.by.delete(l) }
    this.rows.delete(name)
  }
}
const cloneRow = (row: unknown): unknown => typeof row === 'bigint' ? row : row instanceof Uint8Array ? Uint8Array.from(row) : structuredClone(row)
const labelled = (table: string, labels: BatchChanges['rows'][number]['labels']): string[] => [...labels].flatMap(([label, ids]) => ids.map(id => `${table}/${label}/${toHex(id)}`))

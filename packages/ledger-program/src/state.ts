import {
  asRecord, bytes, decodeAccountRecord, decodeConsumedMarker, decodeGrantRecord, decodeLedgerCbor, decodeResourceDescriptor, decodeSupplyRecord, decodeUnitMarker,
  decodeVersionedObject, encodeAccountRecord, encodeGrantRecord, encodeLedgerCbor, encodeResourceDescriptor, encodeSupplyRecord, encodeVersionedObject, expectTag,
  fixedBytes, fromHex, toCbor, toHex,
  type AccountRecord, type Bytes32, type CborVal, type ConsumedMarker, type GrantRecord, type ResourceDescriptor, type SupplyRecord, type UnitMarker, type VersionedObject,
} from '@chronolog-ledger/core'
import { decodeProgram, encodeProgram, type Program } from '@chronolog-ledger/crl-ref'

/**
 * The ledger topic's state on a page log: the root of the ledger's tables, one order-keyed
 * Chronolog prolly tree (`chronolog:prolly` in the reducer, `@chronolog/prolly` in Node). The
 * checkpoint stateRoot commits to this JSON, the JSON to the tables root, and the root to every
 * entry: one commitment chain.
 *
 * Every table entry is the key `<table>/<lowercase hex table key>` and the value the lowercase hex
 * of the table value's canonical ledger CBOR (`tableKey`). `pending` holds entries not yet in the
 * tree: a binding's initial state carries its genesis there (a replica's CAS need not hold any
 * genesis nodes), and the first accepted transition commits them.
 * TODO(upstream: peer CAS fetch over the fact protocol; then bind the genesis as a tables root and drop `pending`).
 */
export interface LedgerStateJson {
  readonly format: typeof LEDGER_STATE_FORMAT
  /** The tables root, `cas:sha256-<hex>`: the ledger's state commitment (`domainStateRoot`). */
  readonly tables: string
  readonly pending?: Readonly<Record<string, string>>
}
export const LEDGER_STATE_FORMAT = 'chronolog-ledger-state/v3'
/** The prolly domain of the ledger tables tree (order-keyed, Chronolog's default chunker 32/4/256). */
export const TABLES_DOMAIN = 'chronolog-ledger/tables/v1'
/** The empty tables tree's root (pinned by conformance/prolly-parity.test.ts against both backends). */
export const EMPTY_TABLES_ROOT = 'cas:sha256-c8d2a2faffac41f71f26c294b42fd997ce116a1c15dc9bcbf768baf30e05b840'
/**
 * `objects`, `accounts`, `consumed`, `definitions` and `supply` hold value; `units` every non-fungible unit ever
 * minted; `grants` what is left of every capability ever issued; `programs` the predicates this ledger may run, by ref; `intentions` the effects accepted
 * transitions wrote, by Chronolog effect id, which `chronolog/effects` checks releases against.
 */
export type TableName = 'objects' | 'accounts' | 'consumed' | 'definitions' | 'supply' | 'units' | 'grants' | 'programs' | 'imports' |
  'requests' | 'receipts' | 'intentions'
export const tableKey = (table: TableName, keyHex: string) => table + '/' + keyHex
/** The key of an import used up for `actor`: the object, the owner of its accounts, or the resource whose predicate acted on it. */
export const importKey = (actor: Uint8Array, id: Uint8Array) => toHex(actor) + toHex(id)

export interface Receipt { readonly txId: string; readonly outcomeDigest: string }
/** An effect payload: text, lists and maps of text, the same value in JSON and in ledger CBOR. */
export type EffectValue = string | readonly EffectValue[] | { readonly [key: string]: EffectValue }
export interface EffectIntention { readonly id: string; readonly topic: string; readonly payload: EffectValue }
export interface ImportMarker { txId: Bytes32; atMs: bigint; sourceLogId: Bytes32; sourceDomainId: string }

/** A mutation of the tables tree, as `chronolog:prolly`'s `mutate` takes it. */
export type TableOp = { readonly type: 'set'; readonly key: string; readonly value: string } | { readonly type: 'delete'; readonly key: string }
/**
 * The tables tree's store: `chronolog:prolly` in the QuickJS reducer, Chronolog's prolly over a CAS
 * in Node. Roots are `cas:sha256-` references; both backings produce byte-identical roots.
 */
export interface LedgerTablesBackend {
  /** Create (store) the empty tree and return its root. */
  empty(): string
  get(root: string, key: string): string | null
  mutate(root: string, ops: readonly TableOp[]): string
  /** Every entry whose key starts with `prefix`, in key order. */
  range(root: string, prefix: string): readonly { readonly key: string; readonly value: string }[]
  /** A node of a tree by its hash, null when it is not held. For running a transition over nodes alone (`tablesOver`). */
  node(hash: string): TableNode | null
}
/** A node of the tables tree as Chronolog stores it: its bytes and the hashes (hex) it links. */
export interface TableNode { readonly bytes: Uint8Array; readonly links: readonly string[] }
/** A node the backing store does not hold (a witness that omits one). */
export class MissingTableNode extends Error {
  constructor(readonly hash: string) {
    super('ledger tables: missing CAS node ' + hash)
    this.name = 'MissingTableNode'
  }
}

let defaultBackend: LedgerTablesBackend | undefined
/** The backing `new LedgerState` uses when given none (the Node entry registers Chronolog's prolly). */
export function setDefaultTablesBackend(backend: LedgerTablesBackend): void { defaultBackend = backend }
export function defaultTablesBackend(): LedgerTablesBackend {
  if (!defaultBackend) throw new TypeError('ledger tables backend')
  return defaultBackend
}

const encode = (x: unknown) => encodeLedgerCbor(toCbor(x))
const hex = (b: Uint8Array) => toHex(b)

/** The tree with the writes of one execution not yet committed. */
class TablesView {
  constructor(readonly backend: LedgerTablesBackend, public root: string, public overlay: Map<string, string | null>) {}
  // The empty tree has no entries and is never read: a replica's CAS holds no genesis nodes, and a
  // read-only query cannot create them. It is created when the first writes commit.
  read(key: string): string | null {
    if (this.overlay.has(key)) return this.overlay.get(key)!
    return this.root === EMPTY_TABLES_ROOT ? null : this.backend.get(this.root, key)
  }
  write(key: string, value: string | null): void { this.overlay.set(key, value) }
  keys(prefix: string): string[] {
    const out = new Set(this.root === EMPTY_TABLES_ROOT ? [] : this.backend.range(this.root, prefix).map(e => e.key))
    for (const [k, v] of this.overlay) if (k.startsWith(prefix)) { if (v === null) out.delete(k); else out.add(k) }
    return [...out].sort()
  }
  commit(): string {
    if (this.overlay.size) {
      const ops: TableOp[] = [...this.overlay.keys()].sort().map(key => {
        const value = this.overlay.get(key)!
        return value === null ? { type: 'delete', key } : { type: 'set', key, value }
      })
      if (this.root === EMPTY_TABLES_ROOT && this.backend.empty() !== EMPTY_TABLES_ROOT) throw new TypeError('ledger tables backend')
      this.root = this.backend.mutate(this.root, ops)
      this.overlay = new Map()
    }
    return this.root
  }
}

/** One table of the tree, decoding only what a transition touches. Keys are lowercase hex. */
export class LedgerTable<T> {
  private readonly cache = new Map<string, T>()
  constructor(private readonly view: () => TablesView, private readonly name: TableName,
    private readonly decode: (b: Uint8Array) => T, private readonly pack: (x: T) => Uint8Array) {}
  has(key: string): boolean { return this.raw(key) !== null }
  get(key: string): T | undefined {
    let v = this.cache.get(key)
    if (v === undefined) {
      const raw = this.raw(key)
      if (raw === null) return undefined
      v = this.decode(fromHex(raw))
      this.cache.set(key, v)
    }
    return structuredClone(v)
  }
  set(key: string, value: T): this {
    this.view().write(tableKey(this.name, key), hex(this.pack(value)))
    this.cache.set(key, structuredClone(value))
    return this
  }
  delete(key: string): boolean {
    if (!this.has(key)) return false
    this.view().write(tableKey(this.name, key), null)
    this.cache.delete(key)
    return true
  }
  /** The table's keys (lowercase hex) that start with `start`, sorted. */
  keys(start = ''): string[] {
    const prefix = tableKey(this.name, '')
    return this.view().keys(prefix + start).map(k => k.slice(prefix.length))
  }
  /** Bytes as stored: the canonical CBOR of the table value. */
  bytes(key: string): Uint8Array | undefined {
    const raw = this.raw(key)
    return raw === null ? undefined : fromHex(raw)
  }
  private raw(key: string): string | null { return this.view().read(tableKey(this.name, key)) }
}

export const objectBytes = (o: VersionedObject) => encodeLedgerCbor(encodeVersionedObject(o))
export const supplyBytes = (r: SupplyRecord) => encodeLedgerCbor(encodeSupplyRecord(r))
export const descriptorBytes = (d: ResourceDescriptor) => encodeLedgerCbor(encodeResourceDescriptor(d))
export const receiptBytes = (r: Receipt) => encode({ txId: fromHex(r.txId), outcomeDigest: fromHex(r.outcomeDigest) })
const id32 = (v: CborVal | undefined) => fixedBytes(expectTag(v, 'bytes').value)
const decodeImportMarker = (b: Uint8Array): ImportMarker => {
  const r = asRecord(decodeLedgerCbor(b))
  return { txId: id32(r.txId), atMs: expectTag(r.atMs, 'uint').value,
    sourceLogId: id32(r.sourceLogId), sourceDomainId: expectTag(r.sourceDomainId, 'text').value }
}
const decodeReceipt = (b: Uint8Array): Receipt => {
  const r = asRecord(decodeLedgerCbor(b))
  return { txId: toHex(id32(r.txId)), outcomeDigest: toHex(id32(r.outcomeDigest)) }
}
function effectValue(v: CborVal | undefined): EffectValue {
  if (v?.tag === 'text') return v.value
  if (v?.tag === 'array') return v.items.map(effectValue)
  return Object.fromEntries(Object.entries(asRecord(v!)).map(([k, x]) => [k, effectValue(x)]))
}
const intentionBytes = (e: EffectIntention) => encode({ id: fromHex(e.id), topic: e.topic, payload: e.payload })
const decodeIntention = (b: Uint8Array): EffectIntention => {
  const r = asRecord(decodeLedgerCbor(b))
  return { id: toHex(id32(r.id)), topic: expectTag(r.topic, 'text').value, payload: effectValue(r.payload) }
}

/** The kernel's view of the ledger topic. Execution forks before writing any table. */
export class LedgerState {
  private view: TablesView
  readonly objects: LedgerTable<VersionedObject>
  /** By principal and resource (`accountKey`). */
  readonly accounts: LedgerTable<AccountRecord>
  readonly consumed: LedgerTable<ConsumedMarker>
  readonly definitions: LedgerTable<ResourceDescriptor>
  readonly supply: LedgerTable<SupplyRecord>
  /** What this ledger has acted on of others, by who acted and `importId` (`importKey`). */
  readonly imports: LedgerTable<ImportMarker>
  readonly requests: LedgerTable<Receipt>
  readonly receipts: LedgerTable<Receipt>
  readonly units: LedgerTable<UnitMarker>
  readonly grants: LedgerTable<GrantRecord>
  readonly programs: LedgerTable<Program>
  readonly intentions: LedgerTable<EffectIntention>

  constructor(readonly logId: Bytes32, readonly domainId: string, json: LedgerStateJson = emptyState(),
      backend: LedgerTablesBackend | undefined = defaultBackend) {
    if (json === null || typeof json !== 'object' || json.format !== LEDGER_STATE_FORMAT || typeof json.tables !== 'string')
      throw new TypeError('ledger state format')
    if (!backend) throw new TypeError('ledger tables backend')
    this.view = new TablesView(backend, json.tables, new Map(Object.entries(json.pending ?? {})))
    const view = () => this.view
    this.objects = new LedgerTable(view, 'objects', b => decodeVersionedObject(b), objectBytes)
    this.accounts = new LedgerTable(view, 'accounts', b => decodeAccountRecord(b), a => encodeLedgerCbor(encodeAccountRecord(a)))
    this.consumed = new LedgerTable(view, 'consumed', b => decodeConsumedMarker(b), encode)
    this.definitions = new LedgerTable(view, 'definitions', b => decodeResourceDescriptor(b), descriptorBytes)
    this.supply = new LedgerTable(view, 'supply', b => decodeSupplyRecord(b), supplyBytes)
    this.imports = new LedgerTable(view, 'imports', decodeImportMarker, encode)
    this.requests = new LedgerTable(view, 'requests', decodeReceipt, receiptBytes)
    this.receipts = new LedgerTable(view, 'receipts', decodeReceipt, receiptBytes)
    this.units = new LedgerTable(view, 'units', b => decodeUnitMarker(b), encode)
    this.grants = new LedgerTable(view, 'grants', b => decodeGrantRecord(b), g => encodeLedgerCbor(encodeGrantRecord(g)))
    this.programs = new LedgerTable(view, 'programs', b => decodeProgram(expectTag(decodeLedgerCbor(b), 'bytes').value),
      p => encodeLedgerCbor(bytes(encodeProgram(p))))
    this.intentions = new LedgerTable(view, 'intentions', decodeIntention, intentionBytes)
  }

  get backend(): LedgerTablesBackend { return this.view.backend }

  fork(): LedgerState { return this.on(this.view.backend) }
  /** The same tables, with the writes not yet in the tree, over another store. */
  on(backend: LedgerTablesBackend): LedgerState {
    const next = new LedgerState(this.logId, this.domainId, { format: LEDGER_STATE_FORMAT, tables: this.view.root }, backend)
    next.view = new TablesView(backend, this.view.root, new Map(this.view.overlay))
    return next
  }

  /** Writes not yet in the tree, as table entries (a deletion is null). */
  pendingEntries(): IterableIterator<[string, string | null]> { return this.view.overlay.entries() }

  /** Commit pending writes and return the tables root (`cas:sha256-<hex>`). */
  tablesRoot(): string { return this.view.commit() }

  toJson(): LedgerStateJson {
    return { format: LEDGER_STATE_FORMAT, tables: this.tablesRoot() }
  }
}

/** The ledger's state commitment: the 32 bytes of its tables root (`domainStateRoot` everywhere). */
export function ledgerStateRoot(state: LedgerState): Bytes32 {
  return fromHex(state.tablesRoot().slice('cas:sha256-'.length))
}

export function emptyState(): LedgerStateJson {
  return { format: LEDGER_STATE_FORMAT, tables: EMPTY_TABLES_ROOT }
}

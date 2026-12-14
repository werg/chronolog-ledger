import {
  addU256, decodeConsumedMarker, decodeLedgerCbor, decodeResourceDescriptor, decodeSupplyRecord, decodeVersionedObject,
  encodeLedgerCbor, encodeVersionedObject, equalBytes, fixedBytes, fromHex, resourceId, toCbor, toHex, u256ToBytes,
  type Bytes32, type ConsumedMarker, type ResourceDescriptor, type SupplyRecord, type VersionedObject,
} from '@chronolog-ledger/core'
import { MAX_DATUM_BYTES } from '@chronolog-ledger/crl-ref'

/**
 * The ledger topic's state on a page log: the root of the ledger's tables, one order-keyed
 * Chronolog prolly tree (`chronolog:prolly` in the reducer, `@chronolog/prolly` in Node), and the
 * effect intentions `chronolog/effects` reads. The checkpoint stateRoot commits to this JSON, the
 * JSON to the tables root, and the root to every entry: one commitment chain.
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
  /**
   * Effect intentions by Chronolog effect id (`ctx.effectId`), in the shape the closed
   * `chronolog/effects` program reads (`{ id, topic, payload }`). The release decision lives in that
   * program's topic, written in the same fact; this is the source half it checks against.
   */
  readonly intentions: Readonly<Record<string, EffectIntention>>
}
export const LEDGER_STATE_FORMAT = 'chronolog-ledger-state/v2'
/** The prolly domain of the ledger tables tree (order-keyed, Chronolog's default chunker 32/4/256). */
export const TABLES_DOMAIN = 'chronolog-ledger/tables/v1'
/** The empty tables tree's root (pinned by conformance/prolly-parity.test.ts against both backends). */
export const EMPTY_TABLES_ROOT = 'cas:sha256-c8d2a2faffac41f71f26c294b42fd997ce116a1c15dc9bcbf768baf30e05b840'
export type TableName = 'objects' | 'consumed' | 'definitions' | 'supply' | 'consumed-exports' | 'requests' | 'receipts'
export const tableKey = (table: TableName, keyHex: string) => table + '/' + keyHex

export interface Receipt { readonly txId: string; readonly outcomeDigest: string }
export type JsonValue = null | boolean | number | string | readonly JsonValue[] | { readonly [key: string]: JsonValue }
export interface EffectIntention { readonly id: string; readonly topic: string; readonly payload: JsonValue }
export interface ExportMarker { consumedTxId: Bytes32; consumedAtMs: bigint; sourceLogId: Bytes32; sourceDomainId: string }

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
  fork(): TablesView { return new TablesView(this.backend, this.root, new Map(this.overlay)) }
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
  /** The table's keys (lowercase hex), sorted. */
  keys(): string[] {
    const prefix = tableKey(this.name, '')
    return this.view().keys(prefix).map(k => k.slice(prefix.length))
  }
  /** Bytes as stored: the canonical CBOR of the table value. */
  bytes(key: string): Uint8Array | undefined {
    const raw = this.raw(key)
    return raw === null ? undefined : fromHex(raw)
  }
  private raw(key: string): string | null { return this.view().read(tableKey(this.name, key)) }
}

export const objectBytes = (o: VersionedObject) => encodeLedgerCbor(encodeVersionedObject(o))
export function supplyBytes(r: SupplyRecord) {
  return encode({ resourceId: r.resourceId, totalMinted: u256ToBytes(r.totalMinted), totalBurned: u256ToBytes(r.totalBurned),
    circulating: u256ToBytes(r.circulating) })
}
export function descriptorBytes(d: ResourceDescriptor) {
  return encode({ ...d, maxSupply: d.maxSupply === null ? null : u256ToBytes(d.maxSupply) })
}
export const receiptBytes = (r: Receipt) => encode({ txId: fromHex(r.txId), outcomeDigest: fromHex(r.outcomeDigest) })
function fieldsOf(b: Uint8Array) {
  const v = decodeLedgerCbor(b)
  const r = Object.fromEntries((v.tag === 'map' ? v.entries : []).map(([k, x]) => [k.tag === 'text' ? k.value : '', x]))
  const bytes = (x: typeof v | undefined) => x?.tag === 'bytes' ? x.value : new Uint8Array()
  return { r, bytes }
}
const decodeExportMarker = (b: Uint8Array): ExportMarker => {
  const { r, bytes } = fieldsOf(b)
  return { consumedTxId: bytes(r.consumedTxId), consumedAtMs: r.consumedAtMs?.tag === 'uint' ? r.consumedAtMs.value : 0n,
    sourceLogId: bytes(r.sourceLogId), sourceDomainId: r.sourceDomainId?.tag === 'text' ? r.sourceDomainId.value : '' }
}
const decodeReceipt = (b: Uint8Array): Receipt => {
  const { r, bytes } = fieldsOf(b)
  return { txId: toHex(fixedBytes(bytes(r.txId))), outcomeDigest: toHex(fixedBytes(bytes(r.outcomeDigest))) }
}

/** The kernel's view of the ledger topic. Execution forks before writing any table. */
export class LedgerState {
  private view: TablesView
  readonly objects: LedgerTable<VersionedObject>
  readonly consumed: LedgerTable<ConsumedMarker>
  readonly definitions: LedgerTable<ResourceDescriptor>
  readonly supply: LedgerTable<SupplyRecord>
  readonly consumedExports: LedgerTable<ExportMarker>
  readonly requests: LedgerTable<Receipt>
  readonly receipts: LedgerTable<Receipt>
  intentions: Record<string, EffectIntention>

  constructor(readonly logId: Bytes32, readonly domainId: string, json: LedgerStateJson = emptyState(),
      backend: LedgerTablesBackend | undefined = defaultBackend) {
    if (json === null || typeof json !== 'object' || json.format !== LEDGER_STATE_FORMAT || typeof json.tables !== 'string')
      throw new TypeError('ledger state format')
    if (!backend) throw new TypeError('ledger tables backend')
    this.view = new TablesView(backend, json.tables, new Map(Object.entries(json.pending ?? {})))
    const view = () => this.view
    this.objects = new LedgerTable(view, 'objects', b => decodeVersionedObject(b), objectBytes)
    this.consumed = new LedgerTable(view, 'consumed', b => decodeConsumedMarker(b), encode)
    this.definitions = new LedgerTable(view, 'definitions', b => decodeResourceDescriptor(b), descriptorBytes)
    this.supply = new LedgerTable(view, 'supply', b => decodeSupplyRecord(b), supplyBytes)
    this.consumedExports = new LedgerTable(view, 'consumed-exports', decodeExportMarker, encode)
    this.requests = new LedgerTable(view, 'requests', decodeReceipt, receiptBytes)
    this.receipts = new LedgerTable(view, 'receipts', decodeReceipt, receiptBytes)
    this.intentions = { ...json.intentions }
  }

  get backend(): LedgerTablesBackend { return this.view.backend }

  fork(): LedgerState {
    const next = new LedgerState(this.logId, this.domainId, { format: LEDGER_STATE_FORMAT, tables: this.view.root,
      intentions: this.intentions }, this.view.backend)
    next.view = this.view.fork()
    return next
  }

  /** Writes not yet in the tree, as table entries (a deletion is null). */
  pendingEntries(): IterableIterator<[string, string | null]> { return this.view.overlay.entries() }

  /** Commit pending writes and return the tables root (`cas:sha256-<hex>`). */
  tablesRoot(): string { return this.view.commit() }

  toJson(): LedgerStateJson {
    return { format: LEDGER_STATE_FORMAT, tables: this.tablesRoot(), intentions: sorted(this.intentions) }
  }
}
function sorted<V>(record: Readonly<Record<string, V>>): Record<string, V> {
  const out: Record<string, V> = {}
  for (const k of Object.keys(record).sort()) out[k] = record[k]!
  return out
}

/** The ledger's state commitment: the 32 bytes of its tables root (`domainStateRoot` everywhere). */
export function ledgerStateRoot(state: LedgerState): Bytes32 {
  return fromHex(state.tablesRoot().slice('cas:sha256-'.length))
}

export function emptyState(): LedgerStateJson {
  return { format: LEDGER_STATE_FORMAT, tables: EMPTY_TABLES_ROOT, intentions: {} }
}

/** Genesis content of the ledger topic: objects and resource definitions the binding starts from. */
export interface LedgerGenesis {
  logId: Bytes32
  domainId: string
  objects?: readonly VersionedObject[]
  resources?: readonly ResourceDescriptor[]
}

class GenesisError extends Error {}
function genesisRule(condition: unknown, code: string): asserts condition {
  if (!condition) throw new GenesisError(code)
}

/**
 * Validate genesis objects and resources and return the binding's initial ledger state. Run by the
 * binder before signing the `bind`; every replica folds from the signed initial state.
 */
export function genesisState(genesis: LedgerGenesis): LedgerStateJson {
  const state = new LedgerState(fixedBytes(genesis.logId), genesis.domainId, emptyState(), GENESIS_BACKEND)
  for (const d of genesis.resources ?? []) {
    genesisRule(d.kind === 'fungible', 'resource:nft_deferred')
    const id = hex(d.resourceId)
    genesisRule(!state.definitions.has(id) && equalBytes(d.resourceId,
      resourceId(d.originLogId, d.originDomainId, d.issuerPrincipalId, d.salt)), 'resource:invalid_descriptor')
    genesisRule((d.maxSupply !== null) === (d.supplyPolicy === 'capped'), 'resource:invalid_descriptor')
    state.definitions.set(id, d)
    state.supply.set(id, { resourceId: new Uint8Array(d.resourceId), totalMinted: 0n, totalBurned: 0n, circulating: 0n })
  }
  const caps = new Set<string>()
  for (const o of genesis.objects ?? []) {
    const key = hex(fixedBytes(o.objectId))
    genesisRule(o.domainId === genesis.domainId && !state.objects.has(key) && o.version === 0n, 'object:invalid_genesis')
    decodeLedgerCbor(o.datum, MAX_DATUM_BYTES)
    decodeVersionedObject(objectBytes(o))
    if (o.capability) {
      const capId = hex(o.capability.capId)
      genesisRule(!caps.has(capId), 'conservation:capability_mismatch')
      caps.add(capId)
    }
    for (const r of o.resources) {
      const id = hex(r.resourceId)
      const s = state.supply.get(id)
      genesisRule(s && r.fungibleAmount > 0n, 'conservation:unknown_resource')
      s.circulating = s.totalMinted = addU256(s.circulating, r.fungibleAmount)
      const max = state.definitions.get(id)!.maxSupply
      genesisRule(max === null || s.circulating <= max, 'conservation:cap_exceeded')
      state.supply.set(id, s)
    }
    state.objects.set(key, o)
  }
  return { ...emptyState(), pending: Object.fromEntries([...state.pendingEntries()].filter((e): e is [string, string] => e[1] !== null).sort(([a], [b]) => a < b ? -1 : 1)) }
}

/** Genesis builds its entries over the empty tree without reading or writing any store. */
const GENESIS_BACKEND: LedgerTablesBackend = {
  empty: () => EMPTY_TABLES_ROOT,
  get: () => null,
  mutate: () => { throw new TypeError('genesis tables are pending') },
  range: () => [],
}

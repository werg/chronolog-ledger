import {
  addU256, decodeConsumedMarker, decodeLedgerCbor, decodeResourceDescriptor, decodeSupplyRecord, decodeVersionedObject,
  encodeLedgerCbor, encodeVersionedObject, equalBytes, fixedBytes, fromHex, prefixedHash, resourceId, StateTable,
  toCbor, toHex, u256ToBytes,
  type Bytes32, type ConsumedMarker, type LedgerTopicState, type ProllyRoot, type ResourceDescriptor, type SupplyRecord,
  type VersionedObject,
} from '@chronolog-ledger/core'
import { MAX_DATUM_BYTES } from '@chronolog-ledger/crl-ref'

/**
 * The ledger topic's state on a page log: plain JSON (the page fold carries no bigint or bytes), every
 * table value the canonical CBOR the ledger tables have always hashed, as lowercase hex. Chronolog
 * owns order, heads, finality and the log's state root; this is only the ledger topic's content.
 */
export interface LedgerStateJson {
  readonly format: typeof LEDGER_STATE_FORMAT
  /** Accepted transitions so far: a transition executes at height `height + 1`. */
  readonly height: number
  readonly objects: Readonly<Record<string, string>>
  readonly consumed: Readonly<Record<string, string>>
  readonly definitions: Readonly<Record<string, string>>
  readonly supply: Readonly<Record<string, string>>
  readonly consumedExports: Readonly<Record<string, string>>
  readonly requests: Readonly<Record<string, Receipt>>
  readonly receipts: Readonly<Record<string, Receipt>>
  /**
   * Effect intentions by Chronolog effect id (`ctx.effectId`), in the shape the closed
   * `chronolog/effects` program reads (`{ id, topic, payload }`). The release decision lives in that
   * program's topic, written in the same fact; this is the source half it checks against.
   */
  readonly intentions: Readonly<Record<string, EffectIntention>>
}
export const LEDGER_STATE_FORMAT = 'chronolog-ledger-state/v1'
export interface Receipt { readonly txId: string; readonly outcomeDigest: string }
export type JsonValue = null | boolean | number | string | readonly JsonValue[] | { readonly [key: string]: JsonValue }
export interface EffectIntention { readonly id: string; readonly topic: string; readonly payload: JsonValue }
export interface ExportMarker { consumedTxId: Bytes32; settledHeight: bigint; sourceLogId: Bytes32; sourceDomainId: string }

const encode = (x: unknown) => encodeLedgerCbor(toCbor(x))
const hex = (b: Uint8Array) => toHex(b)

/** A table of decoded values over hex-CBOR JSON, decoding only what a transition touches. */
export class LazyTable<T> {
  private readonly cache = new Map<string, T>()
  private raw: Record<string, string>
  private owned = false
  constructor(raw: Readonly<Record<string, string>>, private readonly decode: (b: Uint8Array) => T,
    private readonly pack: (x: T) => Uint8Array) {
    this.raw = raw as Record<string, string>
  }
  has(key: string): boolean { return Object.hasOwn(this.raw, key) }
  get(key: string): T | undefined {
    if (!this.has(key)) return undefined
    let v = this.cache.get(key)
    if (v === undefined) {
      v = this.decode(fromHex(this.raw[key]!))
      this.cache.set(key, v)
    }
    return structuredClone(v)
  }
  set(key: string, value: T): this {
    this.write()[key] = hex(this.pack(value))
    this.cache.set(key, structuredClone(value))
    return this
  }
  delete(key: string): boolean {
    if (!this.has(key)) return false
    delete this.write()[key]
    this.cache.delete(key)
    return true
  }
  keys(): string[] { return Object.keys(this.raw).sort() }
  get size(): number { return Object.keys(this.raw).length }
  toJson(): Record<string, string> { return sorted(this.raw) }
  /** Bytes as stored: the table value the ledger's state tables hash. */
  bytes(key: string): Uint8Array | undefined { return this.has(key) ? fromHex(this.raw[key]!) : undefined }
  fork(): LazyTable<T> { return new LazyTable(this.raw, this.decode, this.pack) }
  private write(): Record<string, string> {
    if (!this.owned) { this.raw = { ...this.raw }; this.owned = true }
    return this.raw
  }
}
function sorted<V>(record: Readonly<Record<string, V>>): Record<string, V> {
  const out: Record<string, V> = {}
  for (const k of Object.keys(record).sort()) out[k] = record[k]!
  return out
}

export const objectBytes = (o: VersionedObject) => encodeLedgerCbor(encodeVersionedObject(o))
export function supplyBytes(r: SupplyRecord) {
  return encode({ resourceId: r.resourceId, totalMinted: u256ToBytes(r.totalMinted), totalBurned: u256ToBytes(r.totalBurned),
    circulating: u256ToBytes(r.circulating) })
}
export function descriptorBytes(d: ResourceDescriptor) {
  return encode({ ...d, maxSupply: d.maxSupply === null ? null : u256ToBytes(d.maxSupply) })
}
const decodeExportMarker = (b: Uint8Array): ExportMarker => {
  const v = decodeLedgerCbor(b)
  const r = Object.fromEntries((v.tag === 'map' ? v.entries : []).map(([k, x]) => [k.tag === 'text' ? k.value : '', x]))
  const bytes = (x: typeof v | undefined) => x?.tag === 'bytes' ? x.value : new Uint8Array()
  return { consumedTxId: bytes(r.consumedTxId), settledHeight: r.settledHeight?.tag === 'uint' ? r.settledHeight.value : 0n,
    sourceLogId: bytes(r.sourceLogId), sourceDomainId: r.sourceDomainId?.tag === 'text' ? r.sourceDomainId.value : '' }
}

/** The kernel's view of the ledger topic. Execution forks before writing any table. */
export class LedgerState {
  objects: LazyTable<VersionedObject>
  consumed: LazyTable<ConsumedMarker>
  definitions: LazyTable<ResourceDescriptor>
  supply: LazyTable<SupplyRecord>
  consumedExports: LazyTable<ExportMarker>
  requests: Record<string, Receipt>
  receipts: Record<string, Receipt>
  intentions: Record<string, EffectIntention>
  height: number

  constructor(readonly logId: Bytes32, readonly domainId: string, json: LedgerStateJson = emptyState()) {
    if (json.format !== LEDGER_STATE_FORMAT || !Number.isSafeInteger(json.height) || json.height < 0)
      throw new TypeError('ledger state format')
    this.objects = new LazyTable(json.objects, b => decodeVersionedObject(b), objectBytes)
    this.consumed = new LazyTable(json.consumed, b => decodeConsumedMarker(b), encode)
    this.definitions = new LazyTable(json.definitions, b => decodeResourceDescriptor(b), descriptorBytes)
    this.supply = new LazyTable(json.supply, b => decodeSupplyRecord(b), supplyBytes)
    this.consumedExports = new LazyTable(json.consumedExports, decodeExportMarker, encode)
    this.requests = { ...json.requests }
    this.receipts = { ...json.receipts }
    this.intentions = { ...json.intentions }
    this.height = json.height
  }

  fork(): LedgerState {
    const next = Object.create(LedgerState.prototype) as LedgerState
    Object.assign(next, {
      logId: this.logId, domainId: this.domainId, height: this.height,
      objects: this.objects.fork(), consumed: this.consumed.fork(), definitions: this.definitions.fork(),
      supply: this.supply.fork(), consumedExports: this.consumedExports.fork(),
      requests: { ...this.requests }, receipts: { ...this.receipts }, intentions: { ...this.intentions },
    })
    return next
  }

  toJson(): LedgerStateJson {
    return {
      format: LEDGER_STATE_FORMAT, height: this.height,
      objects: this.objects.toJson(), consumed: this.consumed.toJson(), definitions: this.definitions.toJson(),
      supply: this.supply.toJson(), consumedExports: this.consumedExports.toJson(),
      requests: sorted(this.requests), receipts: sorted(this.receipts), intentions: sorted(this.intentions),
    }
  }
}

export function emptyState(): LedgerStateJson {
  return { format: LEDGER_STATE_FORMAT, height: 0, objects: {}, consumed: {}, definitions: {}, supply: {},
    consumedExports: {}, requests: {}, receipts: {}, intentions: {} }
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
  const state = new LedgerState(fixedBytes(genesis.logId), genesis.domainId)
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
  return state.toJson()
}

function table<T>(domain: string, t: LazyTable<T>): StateTable {
  const out = new StateTable(domain)
  for (const k of t.keys()) out.set(fromHex(k), t.bytes(k)!)
  return out
}
function receiptTable(domain: string, r: Readonly<Record<string, Receipt>>): StateTable {
  const out = new StateTable(domain)
  for (const k of Object.keys(r).sort()) out.set(fromHex(k), encode({ txId: fromHex(r[k]!.txId), outcomeDigest: fromHex(r[k]!.outcomeDigest) }))
  return out
}

/**
 * The ledger's authenticated tables over its topic state: a pure view, never stored. Witnesses,
 * validity proofs and the Lean root vectors open these tables; the page log's own state root
 * (Chronolog's) commits to the JSON they are computed from.
 */
export function ledgerTables(state: LedgerState) {
  return {
    objects: table('ledger/objects/v1', state.objects),
    consumed: table('ledger/consumed/v1', state.consumed),
    definitions: table('ledger/definitions/v1', state.definitions),
    supply: table('ledger/supply/v1', state.supply),
    consumedExports: table('ledger/consumed-exports/v1', state.consumedExports),
    requests: receiptTable('domain/requests/v1', state.requests),
    receipts: receiptTable('domain/receipts/v1', state.receipts),
  }
}

/** Table roots in `LedgerTopicState` order (objects, consumed, definitions, supply, -, -, -). */
export function ledgerTopicState(state: LedgerState): LedgerTopicState {
  const t = ledgerTables(state)
  return [t.objects.root, t.consumed.root, t.definitions.root, t.supply.root, null, null, null]
}
/**
 * One digest over all seven ledger tables: the pre and post state a transition witness or validity
 * proof binds (`chronolog-ledger/state/v2`). It is not Chronolog's state root, which commits to the
 * topic JSON these tables are computed from.
 */
export function ledgerStateDigest(state: LedgerState): Bytes32 {
  const t = ledgerTables(state)
  const roots: ProllyRoot[] = [t.objects.root, t.consumed.root, t.definitions.root, t.supply.root,
    t.consumedExports.root, t.requests.root, t.receipts.root]
  return prefixedHash('chronolog-ledger/state/v2', encodeLedgerCbor(toCbor(roots)))
}

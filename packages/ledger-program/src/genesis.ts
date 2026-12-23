import {
  decodeLedgerCbor, decodeVersionedObject, fixedBytes, fromHex, isUnits, quantity, toHex,
  type Bytes32, type ResourceDescriptor, type ResourceEntry, type VersionedObject, type Withdrawal,
} from '@chronolog-ledger/core'
import { MAX_DATUM_BYTES, programRef, type Program } from '@chronolog-ledger/crl-ref'
import { accountKey } from './accounts.js'
import { checkCapabilityShape, rootRevoker } from './capabilities.js'
import { checkDescriptor, checkEntries, unitKey } from './conservation.js'
import { MAX_OBJECT_RESOURCES } from './kernel.js'
import { requireRule, sum } from './rules.js'
import { emptyState, EMPTY_TABLES_ROOT, LedgerState, objectBytes, type LedgerStateJson, type LedgerTablesBackend } from './state.js'

/** What a ledger starts from: the predicates it may run, resource definitions, objects and account balances. All optional. */
export interface LedgerGenesis {
  logId: Bytes32
  domainId: string
  programs?: readonly Program[]
  resources?: readonly ResourceDescriptor[]
  objects?: readonly VersionedObject[]
  accounts?: readonly Withdrawal[]
}

/**
 * Validate a genesis and return the binding's initial ledger state. The binder runs it before signing
 * the `bind`; every replica checks the signed state with `isGenesisState`.
 */
export function genesisState(genesis: LedgerGenesis): LedgerStateJson {
  const state = new LedgerState(fixedBytes(genesis.logId), genesis.domainId, emptyState(), PENDING_ONLY)
  for (const p of genesis.programs ?? []) state.programs.set(toHex(programRef(p)[1]), p)
  for (const d of genesis.resources ?? []) {
    const id = toHex(d.resourceId)
    checkDescriptor(d)
    requireRule(!state.definitions.has(id), 'resource:already_defined')
    requireRule(!d.policyPredicateRef || state.programs.has(toHex(d.policyPredicateRef[1])), 'predicate:unknown_program')
    state.definitions.set(id, d)
    state.supply.set(id, { resourceId: d.resourceId, totalMinted: 0n, totalBurned: 0n, circulating: 0n })
  }
  function supplied(r: ResourceEntry) {
    const id = toHex(r.resourceId), s = state.supply.get(id)!, max = state.definitions.get(id)!.maxSupply
    s.circulating = s.totalMinted = sum(s.circulating, quantity(r))
    requireRule(max === null || s.circulating <= max, 'conservation:cap_exceeded')
    state.supply.set(id, s)
  }
  for (const { principalId, resourceId, amount } of genesis.accounts ?? []) {
    const key = accountKey(fixedBytes(principalId), fixedBytes(resourceId)), entry: ResourceEntry = { resourceId, amount }
    requireRule(!state.accounts.has(key), 'account:malformed')
    checkEntries([entry], id => state.definitions.get(id))
    supplied(entry)
    state.accounts.set(key, { balance: amount })
  }
  for (const o of genesis.objects ?? []) {
    const key = toHex(o.objectId), g = o.ownership
    requireRule(o.domainId === genesis.domainId && !state.objects.has(key) && o.version === 0n &&
      (g.kind !== 'sharedByPredicate' || g.domainId === genesis.domainId) && (!o.capability || o.resources.length === 0) &&
      o.resources.length <= MAX_OBJECT_RESOURCES, 'object:invalid_genesis')
    if (g.kind === 'ownedByPredicate' || g.kind === 'sharedByPredicate') requireRule(state.programs.has(toHex(g.predicateRef[1])), 'predicate:unknown_program')
    decodeLedgerCbor(o.datum, MAX_DATUM_BYTES)
    decodeVersionedObject(objectBytes(o))
    if (o.capability) {
      checkCapabilityShape(o.capability)
      requireRule(o.capability.lineage.length === 0, 'object:invalid_genesis')
      state.grants.set(key, { limits: o.capability.limits, lineage: [], revoker: rootRevoker(o.capability.spec, id => state.definitions.get(toHex(id))),
        revoked: false, used: 0n, period: 0n, usedInPeriod: 0n })
    }
    checkEntries(o.resources, id => state.definitions.get(id))
    for (const r of o.resources) {
      supplied(r)
      if (isUnits(r)) for (const u of r.units) {
        requireRule(!state.units.has(unitKey(r.resourceId, u)), 'conservation:unit_already_minted')
        state.units.set(unitKey(r.resourceId, u), { mintTxId: o.provenance.createdTxId })
      }
    }
    state.objects.set(key, o)
  }
  const pending = [...state.pendingEntries()].filter((e): e is [string, string] => e[1] !== null).sort(([a], [b]) => a < b ? -1 : 1)
  return { ...emptyState(), pending: Object.fromEntries(pending) }
}

/**
 * Whether `state` is what `genesisState` makes of some genesis of this ledger: the one it describes,
 * validated and built again. Anything else could hold value nobody issued.
 */
export function isGenesisState(state: unknown, logId: Bytes32, domainId: string): boolean {
  try {
    const { tables, pending = {}, ...rest } = state as LedgerStateJson
    if (tables !== EMPTY_TABLES_ROOT || Object.keys(rest).length !== 1) return false
    const s = new LedgerState(logId, domainId, state as LedgerStateJson, PENDING_ONLY)
    const all = <T>(t: { keys(): string[]; get(k: string): T | undefined }) => t.keys().map(k => t.get(k)!)
    const again = genesisState({ logId, domainId, programs: all(s.programs), resources: all(s.definitions), objects: all(s.objects),
      accounts: s.accounts.keys().map(k => ({ principalId: fromHex(k.slice(0, 64)), resourceId: fromHex(k.slice(64)), amount: s.accounts.get(k)!.balance })) }).pending!
    return Object.keys(pending).length === Object.keys(again).length && Object.entries(again).every(([k, v]) => pending[k] === v)
  } catch { return false }
}

/** Genesis builds its entries over the empty tree without reading or writing any store. */
const PENDING_ONLY: LedgerTablesBackend = {
  empty: () => EMPTY_TABLES_ROOT,
  get: () => null,
  mutate: () => { throw new TypeError('genesis tables are pending') },
  range: () => [],
  node: () => null,
}

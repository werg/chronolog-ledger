import {
  compareBytes, equalBytes, isUnits, quantity, resourceId, subU256, toHex,
  type IntentBody, type ResourceDescriptor, type ResourceEntry, type SupplyRecord, type VersionedObject,
} from '@chronolog-ledger/core'
import { MAX_ENTRY_UNITS } from '@chronolog-ledger/crl-ref'
import { requireRule, strictlySorted, sum } from './rules.js'
import type { LedgerState } from './state.js'

/** The rules a definition meets wherever it comes from, a transition or the genesis. */
export function checkDescriptor(d: ResourceDescriptor): void {
  requireRule(equalBytes(d.resourceId, resourceId(d.originLogId, d.originDomainId, d.issuerPrincipalId, d.salt)) &&
    (d.maxSupply !== null) === (d.supplyPolicy === 'capped') && (d.kind === 'fungible' || d.displayDecimals === 0) &&
    (d.policyPredicateRef === null ? d.supplyPolicy !== 'predicate-controlled' : d.policyPredicateRef[1].length === 32), 'resource:invalid_descriptor')
}
export type Definitions = (id: string) => ResourceDescriptor | undefined

/** Entries are sorted by resource, one each, of the defined kind, and hold something. */
export function checkEntries(entries: readonly ResourceEntry[], definitions: Definitions): void {
  entries.forEach((r, i) => {
    const order = i === 0 ? -1 : compareBytes(entries[i - 1]!.resourceId, r.resourceId)
    requireRule(order !== 0, 'conservation:duplicate_resource')
    requireRule(order < 0, 'conservation:unsorted_resources')
    const d = definitions(toHex(r.resourceId))
    requireRule(d, 'conservation:unknown_resource')
    requireRule(isUnits(r) === (d.kind === 'non-fungible'), 'conservation:wrong_kind')
    requireRule(quantity(r) > 0n, 'conservation:zero_dust')
    if (isUnits(r)) requireRule(r.units.length <= MAX_ENTRY_UNITS && strictlySorted(r.units), 'conservation:unsorted_units')
  })
}

export interface Conserved { supply: Map<string, SupplyRecord>; mintedUnits: string[] }
export const unitKey = (resource: Uint8Array, unit: Uint8Array) => toHex(resource) + toHex(unit)

/**
 * Stage 4, independent of every predicate: for each fungible resource, consumed plus withdrawn plus
 * minted equals created (payments into accounts included) plus burned; for each unit, the same with every side at most one. Supply follows the
 * deltas and stays within the definition. No unit is ever minted twice.
 */
export function checkConservation(state: LedgerState, b: IntentBody, inputs: readonly VersionedObject[], definitions: Definitions): Conserved {
  const left = new Map<string, bigint>(), right = new Map<string, bigint>()
  const supply = new Map<string, SupplyRecord>(), mintedUnits: string[] = []
  function add(side: Map<string, bigint>, r: ResourceEntry) {
    const id = toHex(r.resourceId)
    if (!isUnits(r)) { side.set(id, sum(side.get(id) ?? 0n, r.amount)); return }
    for (const u of r.units) {
      const key = unitKey(r.resourceId, u)
      requireRule(!side.has(key), 'conservation:duplicate_unit')
      side.set(key, 1n)
    }
  }
  for (const o of [...inputs, ...b.proposedOutputs]) checkEntries(o.resources, definitions)
  for (const o of inputs) for (const r of o.resources) add(left, r)
  for (const w of b.withdrawals) {
    const taken: ResourceEntry = { resourceId: w.resourceId, amount: w.amount }
    checkEntries([taken], definitions)
    add(left, taken)
  }
  for (const o of b.proposedOutputs) for (const r of o.resources) add(right, r)
  for (const d of b.definitions) supply.set(toHex(d.resourceId), { resourceId: d.resourceId, totalMinted: 0n, totalBurned: 0n, circulating: 0n })
  for (const { entry, direction } of b.resourceDeltas) {
    checkEntries([entry], definitions)
    const id = toHex(entry.resourceId), n = quantity(entry)
    const isNew = b.definitions.some(x => equalBytes(x.resourceId, entry.resourceId))
    requireRule(definitions(id)!.supplyPolicy !== 'fixed' || (isNew && direction === 'mint'), 'conservation:supply_fixed')
    const s = supply.get(id) ?? state.supply.get(id)!
    if (direction === 'mint') {
      s.totalMinted = sum(s.totalMinted, n)
      if (isUnits(entry)) for (const u of entry.units) {
        const key = unitKey(entry.resourceId, u)
        requireRule(!state.units.has(key), 'conservation:unit_already_minted')
        mintedUnits.push(key)
      }
      add(left, entry)
    } else {
      s.totalBurned = sum(s.totalBurned, n)
      add(right, entry)
    }
    supply.set(id, s)
  }
  for (const [id, s] of supply) {
    requireRule(s.totalMinted >= s.totalBurned, 'conservation:mismatch')
    s.circulating = subU256(s.totalMinted, s.totalBurned)
    const max = definitions(id)!.maxSupply
    requireRule(max === null || s.circulating <= max, 'conservation:cap_exceeded')
  }
  for (const key of new Set([...left.keys(), ...right.keys()])) requireRule(left.get(key) === right.get(key), 'conservation:mismatch')
  return { supply, mintedUnits }
}

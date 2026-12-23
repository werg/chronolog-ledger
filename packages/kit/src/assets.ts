import {
  compareBytes, described, sha256, unitAsset, utf8, type Capability, type CapabilityLimits, type ResourceDescriptor,
} from '@chronolog-ledger/core'
import { actFor, type Party } from './accounts.js'
import { UNIT } from './codec.js'
import type { Cap, Held, IntentPlan, Judged, LedgerId, RowTo, Taking } from './intent.js'

/**
 * Assets: money, points, shares (amounts), and tickets, credentials, works (units). The issuer
 * defines one and mints its first supply in one transition; later supply needs a capability issued
 * in that same transition, so everyone can see from the definition on who may ever mint. Whoever has
 * something may destroy it.
 */
export interface AssetTerms {
  name: string
  kind?: ResourceDescriptor['kind']
  decimals?: number
  /** `fixed`: never more than the first supply. A number: that much at most in circulation. Default: as its capabilities allow. */
  supply?: 'fixed' | bigint
  /** A predicate that judges every mint and burn. */
  policy?: ResourceDescriptor['policyPredicateRef']
  /** Hash of the terms or the picture the asset stands for; default, of its name. */
  metadataDigest?: Uint8Array
}
export function asset(ledger: LedgerId, issuer: Uint8Array, t: AssetTerms): ResourceDescriptor {
  const salt = sha256(utf8(t.name)), limit = typeof t.supply === 'bigint' ? t.supply : null
  return described({ kind: t.kind ?? 'fungible', originLogId: ledger.logId,
    originDomainId: ledger.domainId, issuerPrincipalId: issuer, salt, displayDecimals: t.decimals ?? 0, maxSupply: limit,
    supplyPolicy: t.supply === 'fixed' ? 'fixed' : limit === null ? 'capability-controlled' : 'capped',
    policyPredicateRef: t.policy ?? null, metadataDigest: t.metadataDigest ?? salt })
}

/** An amount as people write it, `12.5`, for an asset of so many decimals. */
export function formatAmount(amount: bigint, decimals: number): string {
  const digits = (amount < 0n ? -amount : amount).toString().padStart(decimals + 1, '0'), at = digits.length - decimals
  const part = digits.slice(at).replace(/0+$/, '')
  return (amount < 0n ? '-' : '') + digits.slice(0, at) + (part && '.' + part)
}
/** What a person typed as an amount, exactly; null unless it is one, above zero and with no more decimals than the asset has. */
export function parseAmount(text: string, decimals: number): bigint | null {
  const m = /^(\d{1,60})(?:\.(\d+))?$/.exec(text.trim()), part = m?.[2] ?? ''
  if (!m || part.length > decimals) return null
  const n = BigInt(m[1]! + part.padEnd(decimals, '0'))
  return n > 0n ? n : null
}

export const NO_LIMITS: CapabilityLimits = { total: null, perTx: null, period: null }
const FOREVER: Capability['temporalBound'] = { validFromMs: null, expiresAtMs: null, expiresAtAuthorityCutMs: null }
/** A root capability; `more` narrows it. `giver` is the grantor, or for minting the asset's issuer. */
export const rootCapability = (giver: Uint8Array, spec: Capability['spec'], more: Partial<Omit<Capability, 'spec' | 'giver' | 'lineage'>> = {}): Capability =>
  ({ spec, giver, limits: NO_LIMITS, temporalBound: FOREVER, minAuthorityCutMs: 0n, delegationDepth: 0, ...more, lineage: [] })

const owner = (principalId: Uint8Array) => ({ kind: 'ownedByPrincipal' as const, principalId })
export interface Grantee { to: Uint8Array; limits?: Partial<CapabilityLimits>; delegationDepth?: number }
/** So much of an asset, or one unit of a collection. */
export type Quantity = { readonly amount: bigint } | { readonly unit: Uint8Array }
export type Issue = { readonly to: Exclude<RowTo, { supply: Uint8Array }> } & Quantity
export const sortIds = (ids: readonly Uint8Array[]) => [...ids].sort(compareBytes)
const supplied = (resourceId: Uint8Array, q: Quantity) => 'unit' in q ? { supply: resourceId, unit: q.unit } : { supply: resourceId }
const howMuch = (q: Quantity) => 'unit' in q ? 1n : q.amount
/** The program that has to agree when this is made or destroyed, for a plan's `guards`. */
export const policyOf = (d: Pick<ResourceDescriptor, 'policyPredicateRef'>): Uint8Array[] => d.policyPredicateRef ? [d.policyPredicateRef[1]] : []
/** An asset, and what its program judges by if it has one. */
export interface Judgeable { asset: Pick<ResourceDescriptor, 'resourceId' | 'policyPredicateRef'>; policy?: Judged }
const asked = ({ asset, policy }: Judgeable) => ({ guards: policyOf(asset), judged: asset.policyPredicateRef ? { policy: policy ?? { redeemer: UNIT } } : {} })
const make = (x: Judgeable, to: readonly Issue[], mint?: Cap): Taking[] =>
  to.map(t => ({ from: supplied(x.asset.resourceId, t), amount: howMuch(t), to: t.to, ...mint && { mint }, ...asked(x).judged }))

/** Define an asset, make its first supply and name who may make more later. The issuer signs. */
export function defineAsset(d: ResourceDescriptor, first: readonly Issue[], may: { mint?: Grantee; policy?: Judged } = {}): IntentPlan {
  const { mint } = may, x = { asset: d, ...may.policy && { policy: may.policy } }
  return { signers: [d.issuerPrincipalId], definitions: [d], takes: make(x, first), guards: first.length ? policyOf(d) : [], outputs: mint ? [{ ownership: owner(mint.to),
    capability: rootCapability(d.issuerPrincipalId, { kind: 'MintCap', resourceIds: [d.resourceId] }, { limits: { ...NO_LIMITS, ...mint.limits }, delegationDepth: mint.delegationDepth ?? 0 }) }] : [] }
}
/** Make more, by a `MintCap` its holder `by` uses; without one where the asset's program decides alone. */
export const issue = (x: Judgeable, by: Uint8Array, to: readonly Issue[], cap?: Held & Cap): IntentPlan =>
  ({ signers: [by], refs: cap ? [cap] : [], takes: make(x, to, cap), guards: asked(x).guards })
/** Destroy something. Whoever has it may, if the asset's program agrees. */
export function burn(x: Judgeable, from: Party, what: Quantity): IntentPlan {
  const { who, signers, refs, judged, once } = actFor(from), id = x.asset.resourceId, a = asked(x)
  return { ...once && { once }, signers, refs, guards: a.guards, takes: [{ from: { owner: who, resourceId: 'unit' in what ? unitAsset(id, what.unit) : id }, amount: howMuch(what),
    to: supplied(id, what), ...judged, ...a.judged }] }
}

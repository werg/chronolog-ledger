import {
  compareBytes, described, equalBytes, isUnits, quantity, sha256, toHex, utf8,
  type Capability, type CapabilityLimits, type ResourceDescriptor, type ResourceEntry, type VersionedObject,
} from '@chronolog-ledger/core'
import { actFor, type Party } from './accounts.js'
import type { Cap, Held, IntentPlan, LedgerId, NewOutput } from './intent.js'

/**
 * Assets: money, points, shares (amounts), and tickets, credentials, works (units). The issuer
 * defines one and mints its first supply in one transition; later supply needs a capability issued
 * in that same transition, so everyone can see from the definition on who may ever mint.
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
/** A root capability; `more` narrows it. `giver` is the grantor, or for minting and burning the asset's issuer. */
export const rootCapability = (giver: Uint8Array, spec: Capability['spec'], more: Partial<Omit<Capability, 'spec' | 'giver' | 'lineage'>> = {}): Capability =>
  ({ spec, giver, limits: NO_LIMITS, temporalBound: FOREVER, minAuthorityCutMs: 0n, delegationDepth: 0, ...more, lineage: [] })

const owner = (principalId: Uint8Array) => ({ kind: 'ownedByPrincipal' as const, principalId })
export interface Grantee { to: Uint8Array; limits?: Partial<CapabilityLimits>; delegationDepth?: number }
export interface Issue { to: Uint8Array; entry: ResourceEntry; toAccount?: boolean }
const receive = (x: Issue): NewOutput => ({ ownership: owner(x.to), resources: [x.entry], ...(x.toAccount ? { toAccount: true } : {}) })
/** One entry over all `issues`, as a delta counts it. */
function total(issues: readonly Issue[]): ResourceEntry {
  const [first] = issues
  if (!first) throw new TypeError('asset: nothing to issue')
  const units = issues.flatMap(x => isUnits(x.entry) ? x.entry.units : [])
  return units.length ? { resourceId: first.entry.resourceId, units: sortIds(units) }
    : { resourceId: first.entry.resourceId, amount: issues.reduce((n, x) => n + quantity(x.entry), 0n) }
}
export const sortIds = (ids: readonly Uint8Array[]) => [...ids].sort(compareBytes)

/** Define an asset, mint its first supply and name who may mint or burn later. The issuer signs. */
export function defineAsset(d: ResourceDescriptor, first: readonly Issue[], may: { mint?: Grantee; burn?: Grantee } = {}): IntentPlan {
  const capability = (kind: 'MintCap' | 'BurnCap', g: Grantee | undefined): NewOutput[] => g ? [{ ownership: owner(g.to),
    capability: rootCapability(d.issuerPrincipalId, { kind, resourceIds: [d.resourceId] }, { limits: { ...NO_LIMITS, ...g.limits }, delegationDepth: g.delegationDepth ?? 0 }) }] : []
  return { signers: [d.issuerPrincipalId], definitions: [d],
    deltas: first.length ? [{ entry: total(first), direction: 'mint', capability: null }] : [],
    outputs: [...first.map(receive), ...capability('MintCap', may.mint), ...capability('BurnCap', may.burn)] }
}
/** The program that has to agree when this is minted or burned, for a plan's `guards`. */
export const policyOf = (d: Pick<ResourceDescriptor, 'policyPredicateRef'>): Uint8Array[] => d.policyPredicateRef ? [d.policyPredicateRef[1]] : []
/** Mint more, by a `MintCap` its holder `by` uses. */
export const issue = (cap: Held & Cap, by: Uint8Array, to: readonly Issue[], guards: readonly Uint8Array[] = []): IntentPlan =>
  ({ signers: [by], refs: [cap], deltas: [{ entry: total(to), direction: 'mint', capability: cap }], outputs: to.map(receive), guards })
/** Burn everything `object` holds of one asset, by a `BurnCap` its owner holds too. */
export function burn(cap: Held & Cap, object: VersionedObject, by: Uint8Array, guards: readonly Uint8Array[] = []): IntentPlan {
  const [entry, ...others] = object.resources
  if (!entry || others.length) throw new TypeError('asset: one resource expected')
  return { signers: [by], inputs: [{ object }], refs: [cap], deltas: [{ entry, direction: 'burn', capability: cap }], guards }
}
/** Burn `amount` out of an account, by a `BurnCap` `by` holds; whose account it is agrees as for a payment. */
export function burnFrom(cap: Held & Cap, by: Uint8Array, p: { from: Party; resourceId: Uint8Array; amount: bigint }, guards: readonly Uint8Array[] = []): IntentPlan {
  const { who, signers, refs, judged, once } = actFor(p.from), entry = { resourceId: p.resourceId, amount: p.amount }
  return { ...once && { once }, signers: signers.some(s => equalBytes(s, by)) ? signers : [...signers, by], refs: [...refs, cap],
    withdrawals: [{ principalId: who, ...entry, ...judged }], deltas: [{ entry, direction: 'burn', capability: cap }], guards }
}
/** Give `entry` out of `objects` that `from` owns; what is left stays with `from` in one object. */
export function transfer(objects: readonly VersionedObject[], from: Uint8Array, to: Uint8Array, entry: ResourceEntry): IntentPlan {
  const id = toHex(entry.resourceId), all = objects.flatMap(o => o.resources)
  if (all.some(r => toHex(r.resourceId) !== id || isUnits(r) !== isUnits(entry))) throw new TypeError('asset: another resource')
  let rest: ResourceEntry | null
  if (isUnits(entry)) {
    const given = new Set(entry.units.map(toHex)), have = all.flatMap(r => isUnits(r) ? r.units : [])
    if (!entry.units.every(u => have.some(h => toHex(h) === toHex(u)))) throw new TypeError('asset: insufficient')
    const left = have.filter(u => !given.has(toHex(u)))
    rest = left.length ? { resourceId: entry.resourceId, units: sortIds(left) } : null
  } else {
    const left = all.reduce((n, r) => n + quantity(r), 0n) - entry.amount
    if (left < 0n) throw new TypeError('asset: insufficient')
    rest = left ? { resourceId: entry.resourceId, amount: left } : null
  }
  return { signers: [from], inputs: objects.map(object => ({ object })),
    outputs: [{ ownership: owner(to), resources: [entry] }, ...(rest ? [{ ownership: owner(from), resources: [rest] }] : [])] }
}

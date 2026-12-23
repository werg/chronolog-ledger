import { equalBytes, sha256, type Capability, type CapabilityLimits, type VersionedObject } from '@chronolog-ledger/core'
import { NO_LIMITS, rootCapability } from './assets.js'
import { actFor, type OnBehalf, type Party } from './accounts.js'
import { wire } from './codec.js'
import { SPEND_SCOPE } from './dsl.js'
import type { Cap, IntentPlan } from './intent.js'

/**
 * Rights to spend: a `person`, a treasury or an office lets `to` pay out of its account in one asset, within limits the kernel counts: in all, at once, and in
 * each period. Collect with `pay({ allowance })`. With `recipient` it is a mandate: a subscription is a right of a service, payable only to that service,
 * with an amount per period. The holder may pass on part of it when `delegationDepth` allows; `from` can revoke it, with everything passed on, at any time.
 * It is a power to act (`empower`) of the scope `spend`, which these contracts understand. The account of a key has no contract: there an allowance is an
 * amount that is set aside (`purse`).
 */
export interface GrantTerms {
  from: Party
  to: Uint8Array
  limits?: Partial<CapabilityLimits>
  validFromMs?: bigint
  expiresAtMs?: bigint
  delegationDepth?: number
}
export interface AllowanceTerms extends GrantTerms { from: OnBehalf; resourceId: Uint8Array; recipient?: Uint8Array }
/** Leave to act for `from` where a contract asks for `scope`, on the object `target` and the agreement `bound` only, if given. */
export interface PowerTerms extends GrantTerms { scope: string; target?: Uint8Array; bound?: Uint8Array }
const owner = (principalId: Uint8Array) => ({ kind: 'person' as const, principalId })
function grant(t: GrantTerms, spec: (grantor: Uint8Array) => Capability['spec']): IntentPlan {
  const { who, signers, refs, judged, once } = actFor(t.from)
  return { ...once && { once }, signers, refs, outputs: [{ ownership: owner(t.to), grant: judged,
    capability: rootCapability(who, spec(who), { limits: { ...NO_LIMITS, ...t.limits }, delegationDepth: t.delegationDepth ?? 0,
      temporalBound: { validFromMs: t.validFromMs ?? null, expiresAtMs: t.expiresAtMs ?? null, expiresAtAuthorityCutMs: null } }) }] }
}
/** What a right to spend is for (`SpendTy`). */
export const spendBound = (resourceId: Uint8Array, recipient: Uint8Array | null): Uint8Array => sha256(wire({ resourceId, to: recipient && [1, recipient] }))
export const allow = (t: AllowanceTerms): IntentPlan => empower({ ...t, scope: SPEND_SCOPE, bound: spendBound(t.resourceId, t.recipient ?? null) })
export const empower = (t: PowerTerms): IntentPlan => grant(t, grantor => ({ kind: 'ActCap', grantor, scope: t.scope, targetObjectId: t.target ?? null, boundDigest: t.bound ?? null }))

/** How much less than its own a holder passes on. */
export interface Narrower {
  limits?: Partial<CapabilityLimits>
  spec?: Capability['spec']
  expiresAtMs?: bigint
  delegationDepth?: number
  /** Capabilities passed on earlier that end in the same transition, because this one takes their place. */
  ends?: readonly Cap[]
}
/**
 * The holder passes on part of a capability. The new holder's use counts against the whole of it too.
 * A capability in a guarded object, such as a treasury's, is passed on by that object: `holder` is then
 * what its module makes for it (`asTreasury`), and the object is spent and stays as it was. Output 0
 * is what `to` gets.
 */
export function passOn(parent: VersionedObject, holder: Party, to: Uint8Array, narrower: Narrower = {}): IntentPlan {
  const c = parent.capability
  if (!c) throw new TypeError('allowance: no capability')
  const { signers, judged, once } = actFor(holder), guarded = 'object' in holder
  if (guarded && !equalBytes(holder.object.objectId, parent.objectId)) throw new TypeError('allowance: not the holder')
  const { ownership, datum } = parent
  return { ...once && { once }, signers, ...(guarded ? { inputs: [{ object: parent, ...judged }] } : { refs: [parent] }),
    outputs: [{ ownership: owner(to), capability: { ...c, spec: narrower.spec ?? c.spec,
      limits: { ...NO_LIMITS, ...narrower.limits }, delegationDepth: narrower.delegationDepth ?? 0, lineage: [...c.lineage, parent.objectId],
      temporalBound: { ...c.temporalBound, expiresAtMs: narrower.expiresAtMs ?? c.temporalBound.expiresAtMs } } },
    ...(guarded ? [{ ownership, datum, capability: c, successorOf: parent, ...judged }] : [])],
    revoke: (narrower.ends ?? []).map(c => ({ ...c, ...judged })) }
}
/** End capabilities and everything passed on from them, by who granted or passed them on. */
export const revoke = (by: Party, ...capabilities: readonly Cap[]): IntentPlan => {
  const { signers, refs, judged, once } = actFor(by)
  return { ...once && { once }, signers, refs, revoke: capabilities.map(c => ({ ...c, ...judged })) }
}

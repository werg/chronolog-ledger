import { equalBytes, type Capability, type CapabilityLimits, type ObjectRef, type VersionedObject } from '@chronolog-ledger/core'
import { NO_LIMITS, rootCapability, sortIds } from './assets.js'
import { actFor, type Party } from './accounts.js'
import type { IntentPlan } from './intent.js'

/**
 * Allowances: `from` lets `to` spend named assets it owns, within limits the kernel counts. Collect
 * with `pay({ allowance })`, which takes exactly the amount out of `from`'s account. An allowance can
 * spend an object of `from`'s too, but then all the object holds counts, change included. With `recipients` it is a mandate: a subscription is an allowance to a
 * service, payable only to that service, with an amount per period. The holder may pass on part of
 * it when `delegationDepth` allows; `from` can revoke it, with everything passed on, at any time.
 */
export interface GrantTerms {
  from: Party
  to: Uint8Array
  limits?: Partial<CapabilityLimits>
  validFromMs?: bigint
  expiresAtMs?: bigint
  delegationDepth?: number
  commandId?: Uint8Array
}
export interface AllowanceTerms extends GrantTerms { resourceIds: readonly Uint8Array[]; recipients?: readonly Uint8Array[] }
/** Leave to act for `from` where a contract asks for `scope`, on the object `target` and the agreement `bound` only, if given. */
export interface PowerTerms extends GrantTerms { scope: string; target?: Uint8Array; bound?: Uint8Array }
const owner = (principalId: Uint8Array) => ({ kind: 'ownedByPrincipal' as const, principalId })
function grant(t: GrantTerms, spec: (grantor: Uint8Array) => Capability['spec']): IntentPlan {
  const { who, signers, refs, judged } = actFor(t.from)
  return { signers, refs, commandId: t.commandId ?? null, outputs: [{ ownership: owner(t.to), grant: judged,
    capability: rootCapability(spec(who), { limits: { ...NO_LIMITS, ...t.limits }, delegationDepth: t.delegationDepth ?? 0,
      temporalBound: { validFromMs: t.validFromMs ?? null, expiresAtMs: t.expiresAtMs ?? null, expiresAtAuthorityCutMs: null } }) }] }
}
export const allow = (t: AllowanceTerms): IntentPlan => grant(t, grantor => ({ kind: 'SpendCap', grantor, resourceIds: sortIds(t.resourceIds),
  allowedRecipients: t.recipients ? sortIds(t.recipients) : null }))
export const empower = (t: PowerTerms): IntentPlan => grant(t, grantor => ({ kind: 'ActCap', grantor, scope: t.scope, targetObjectId: t.target ?? null, boundDigest: t.bound ?? null }))

/** How much less than its own a holder passes on. */
export interface Narrower {
  limits?: Partial<CapabilityLimits>
  spec?: Capability['spec']
  expiresAtMs?: bigint
  delegationDepth?: number
  /** Capabilities passed on earlier that end in the same transition, because this one takes their place. */
  ends?: readonly ObjectRef[]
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
  const { signers, judged } = actFor(holder), guarded = 'object' in holder
  if (guarded && !equalBytes(holder.object.objectId, parent.objectId)) throw new TypeError('allowance: not the holder')
  const { ownership, resources, datum } = parent
  return { signers, ...(guarded ? { inputs: [{ object: parent, ...judged }] } : { refs: [parent] }),
    outputs: [{ ownership: owner(to), capability: { ...c, spec: narrower.spec ?? c.spec,
      limits: { ...NO_LIMITS, ...narrower.limits }, delegationDepth: narrower.delegationDepth ?? 0, lineage: [...c.lineage, parent.objectId],
      temporalBound: { ...c.temporalBound, expiresAtMs: narrower.expiresAtMs ?? c.temporalBound.expiresAtMs } } },
    ...(guarded ? [{ ownership, resources, datum, capability: c, successorOf: parent }] : [])],
    revoke: (narrower.ends ?? []).map(({ objectId, version }) => ({ objectId, version, ...judged })) }
}
/** End capabilities and everything passed on from them, by who granted or passed them on. */
export const revoke = (by: Party, ...capabilities: readonly ObjectRef[]): IntentPlan => {
  const { signers, refs, judged } = actFor(by)
  return { signers, refs, revoke: capabilities.map(({ objectId, version }) => ({ objectId, version, ...judged })) }
}

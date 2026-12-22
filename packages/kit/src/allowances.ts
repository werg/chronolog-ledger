import type { Capability, CapabilityLimits, ObjectRef, VersionedObject } from '@chronolog-ledger/core'
import { NO_LIMITS, rootCapability, sortIds } from './assets.js'
import type { IntentPlan } from './intent.js'

/**
 * Allowances: `from` lets `to` spend named assets it owns, within limits the kernel counts. Collect
 * with `pay({ allowance })`, which takes exactly the amount out of `from`'s account. An allowance can
 * spend an object of `from`'s too, but then all the object holds counts, change included. With `recipients` it is a mandate: a subscription is an allowance to a
 * service, payable only to that service, with an amount per period. The holder may pass on part of
 * it when `delegationDepth` allows; `from` can revoke it, with everything passed on, at any time.
 */
export interface AllowanceTerms {
  from: Uint8Array
  to: Uint8Array
  resourceIds: readonly Uint8Array[]
  limits?: Partial<CapabilityLimits>
  recipients?: readonly Uint8Array[]
  validFromMs?: bigint
  expiresAtMs?: bigint
  delegationDepth?: number
  commandId?: Uint8Array
}
const owner = (principalId: Uint8Array) => ({ kind: 'ownedByPrincipal' as const, principalId })
export const allow = (t: AllowanceTerms): IntentPlan => ({ signers: [t.from], commandId: t.commandId ?? null, outputs: [{ ownership: owner(t.to),
  capability: rootCapability({ kind: 'SpendCap', grantor: t.from, resourceIds: sortIds(t.resourceIds),
    allowedRecipients: t.recipients ? sortIds(t.recipients) : null }, { limits: { ...NO_LIMITS, ...t.limits }, delegationDepth: t.delegationDepth ?? 0,
    temporalBound: { validFromMs: t.validFromMs ?? null, expiresAtMs: t.expiresAtMs ?? null, expiresAtAuthorityCutMs: null } }) }] })

/** The holder passes on part of a capability. The new holder's use counts against the whole of it too. */
export function passOn(parent: VersionedObject, holder: Uint8Array, to: Uint8Array,
    narrower: { limits?: Partial<CapabilityLimits>; spec?: Capability['spec']; expiresAtMs?: bigint; delegationDepth?: number } = {}): IntentPlan {
  const c = parent.capability
  if (!c) throw new TypeError('allowance: no capability')
  return { signers: [holder], refs: [parent], outputs: [{ ownership: owner(to), capability: { ...c, spec: narrower.spec ?? c.spec,
    limits: { ...NO_LIMITS, ...narrower.limits }, delegationDepth: narrower.delegationDepth ?? 0, lineage: [...c.lineage, parent.objectId],
    temporalBound: { ...c.temporalBound, expiresAtMs: narrower.expiresAtMs ?? c.temporalBound.expiresAtMs } } }] }
}
/** End capabilities and everything passed on from them. Signed by who granted or passed them on. */
export const revoke = (by: Uint8Array, ...capabilities: readonly ObjectRef[]): IntentPlan => ({ signers: [by], revoke: capabilities })

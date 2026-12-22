import {
  encodeCapability, encodeLedgerCbor, equalBytes, MAX_DELEGATION_DEPTH, MAX_SCOPE_BYTES, objectPrincipal, quantity, toHex, utf8,
  type Capability, type CapabilitySpec, type GrantRecord, type IntentBody, type ResourceDescriptor, type PredicateTarget, type ProposedObject, type VersionedObject,
} from '@chronolog-ledger/core'
import { MAX_TX_ACTS } from '@chronolog-ledger/crl-ref'
import { isGuarded, type ObjectOf, type Touched } from './accounts.js'
import type { Definitions } from './conservation.js'
import { contains, requireRule, sameRef, strictlySorted, sum } from './rules.js'

/** An exercised `ActCap`, as predicates see it. */
export interface Act { capability: Capability; holder: Uint8Array | null; target: PredicateTarget; amount: bigint }
type Holder = VersionedObject & { capability: Capability }

/**
 * The grant records one transition reads and changes. Revocations come first, then uses; a use
 * counts against the capability and every ancestor, summed over the transition before the check.
 */
export class Grants {
  /** Records changed or created, by capability object id (hex). */
  readonly changed = new Map<string, GrantRecord>()
  private readonly charges = new Map<string, bigint>()
  constructor(private readonly table: { get(id: string): GrantRecord | undefined }, private readonly effectiveTimeMs: bigint) {}

  private record(id: Uint8Array): GrantRecord {
    const g = this.changed.get(toHex(id)) ?? this.table.get(toHex(id))
    requireRule(g, 'capability:not_found')
    return g
  }
  /** `may` holds for the signers, and for the guarded objects whose predicates will be asked (`revokingObject`). */
  revoke(id: Uint8Array, may: (principal: Uint8Array) => boolean): void {
    const g = this.record(id)
    requireRule(!g.revoked, 'capability:revoked')
    requireRule([id, ...g.lineage].some(x => may(this.record(x).revoker)), 'capability:revoker_unsigned')
    this.changed.set(toHex(id), { ...g, revoked: true })
  }
  requireLive(o: Holder): void {
    requireRule([o.objectId, ...o.capability.lineage].every(id => !this.record(id).revoked), 'capability:revoked')
  }
  charge(o: Holder, amount: bigint): void {
    requireRule(amount > 0n, 'capability:zero_amount')
    for (const id of [o.objectId, ...o.capability.lineage]) this.charges.set(toHex(id), sum(this.charges.get(toHex(id)) ?? 0n, amount))
  }
  /** Check every charge against its record's limits and count it, in the order first charged. */
  settle(): void {
    for (const [id, amount] of this.charges) {
      const g = this.changed.get(id) ?? this.table.get(id)!, { total, perTx, period } = g.limits
      // Counted only against a total: the user of an `ActCap` names any amount, and must not fill a counter nothing bounds
      const used = total === null ? 0n : sum(g.used, amount), now = period ? this.effectiveTimeMs / period.lengthMs : 0n
      requireRule(now >= g.period, 'capability:period_closed')
      const usedInPeriod = period ? sum(now === g.period ? g.usedInPeriod : 0n, amount) : 0n
      requireRule((perTx === null || amount <= perTx) && (total === null || used <= total) && (!period || usedInPeriod <= period.amount),
        'capability:quantitative_exceeded')
      this.changed.set(id, { ...g, used, period: now, usedInPeriod })
    }
  }
  issue(id: Uint8Array, c: Capability, revoker: Uint8Array): void {
    this.changed.set(toHex(id), { limits: c.limits, lineage: c.lineage, revoker, revoked: false, used: 0n, period: 0n, usedInPeriod: 0n })
  }
}

/**
 * The object whose predicate answers for revoking `id`: the nearest that granted or passed on it or an
 * ancestor. None when a signer may revoke it.
 */
export function revokingObject(table: { get(id: string): GrantRecord | undefined }, id: Uint8Array, signers: readonly Uint8Array[], objectOf: ObjectOf): VersionedObject | null {
  const revokers = [id, ...table.get(toHex(id))?.lineage ?? []].flatMap(x => table.get(toHex(x))?.revoker ?? [])
  if (revokers.some(r => contains(signers, r))) return null
  for (const r of revokers) { const o = objectOf(r); if (o) return o }
  return null
}
/** The object in whose name an output's capability is granted: a new root allowance or power to act, by its grantor's accounts. */
export function grantingObject(o: ProposedObject, objectOf: ObjectOf): VersionedObject | null {
  const c = o.capability
  return c && o.identity.kind === 'fresh' && !c.lineage.length && 'grantor' in c.spec ? objectOf(c.spec.grantor) : null
}

const MAX_NAMED = 16

/** The static shape of a proposed capability. */
export function checkCapabilityShape(c: Capability): void {
  const ok = 'capability:malformed', s = c.spec
  requireRule(c.lineage.length <= MAX_DELEGATION_DEPTH && c.delegationDepth <= MAX_DELEGATION_DEPTH, ok)
  const { total, perTx, period } = c.limits
  requireRule(total !== 0n && perTx !== 0n && (!period || (period.lengthMs > 0n && period.amount > 0n)), ok)
  if (s.kind === 'ActCap') {
    const n = utf8(s.scope).length
    requireRule(n > 0 && n <= MAX_SCOPE_BYTES, ok)
  } else requireRule(s.resourceIds.length > 0 && s.resourceIds.length <= MAX_NAMED && strictlySorted(s.resourceIds), ok)
  if (s.kind === 'SpendCap' && s.allowedRecipients)
    requireRule(s.allowedRecipients.length <= MAX_NAMED && strictlySorted(s.allowedRecipients), ok)
}

/**
 * Stage 3: every withdrawal has its account owner's signature, a named use of a SpendCap, or, from a
 * guarded object's account, that object read or consumed, so its predicate judges it (stage 5). Every
 * input is spent by its owner's signature, its predicate (stage 5) or named uses of
 * SpendCaps; every mint and burn names its capability. A guarded object revokes as a signer does, and
 * its predicate judges that too. Revokes, charges `grants` and returns the
 * acts predicates see. A capability is held by a signer who owns it, or by the predicate that guards
 * it when the transition consumes it.
 */
export function authorize(b: IntentBody, inputs: readonly VersionedObject[], refs: readonly VersionedObject[],
  outputs: readonly VersionedObject[], definitions: Definitions, accounts: readonly Touched[], objectOf: ObjectOf, grants: Grants, effectiveTimeMs: bigint): Act[] {
  for (const id of b.revocations) grants.revoke(id, who => contains(b.requiredSigners, who) || objectOf(who) !== null)
  const acts: Act[] = []
  const signs = (id: Uint8Array) => contains(b.requiredSigners, id)
  const find = (ref: { objectId: Uint8Array; version: bigint }) => {
    const o = [...inputs, ...refs].find(x => sameRef(x, ref))
    requireRule(o?.capability, 'capability:not_found')
    return o as Holder
  }
  const exercise = (o: Holder, amount: bigint) => { requireUsable(o, b, inputs, grants, effectiveTimeMs); grants.charge(o, amount) }
  const needed = new Map<string, bigint>()
  inputs.forEach((o, i) => {
    if (o.ownership.kind !== 'ownedByPrincipal' || signs(o.ownership.principalId)) return
    requireRule(o.resources.length > 0 && !o.capability, 'auth:missing_owner_signature')
    for (const r of o.resources) needed.set(i + '/' + toHex(r.resourceId), quantity(r))
  })
  // The first accounts are those withdrawn from, in the intent's order
  b.withdrawals.forEach((w, i) => { if (!accounts[i]!.object && !signs(w.principalId)) needed.set('account/' + i, w.amount) })
  for (const { capRef, use } of b.capabilityUses) {
    const cap = find(capRef), s = cap.capability.spec
    if (use.kind !== 'act') {
      const key = use.kind === 'spend' ? use.inputIndex + '/' + toHex(use.resourceId) : 'account/' + use.withdrawalIndex, amount = needed.get(key)
      requireRule(amount !== undefined, 'capability:unneeded_use')
      const taken = use.kind === 'withdraw' ? b.withdrawals[use.withdrawalIndex]! : null
      const owner = taken ? { kind: 'ownedByPrincipal' as const, principalId: taken.principalId } : inputs[(use as { inputIndex: number }).inputIndex]!.ownership
      const resource = taken ? taken.resourceId : (use as { resourceId: Uint8Array }).resourceId
      requireRule(s.kind === 'SpendCap' && owner.kind === 'ownedByPrincipal' && equalBytes(s.grantor, owner.principalId) &&
        contains(s.resourceIds, resource), 'capability:scope_violation')
      const to = s.allowedRecipients
      requireRule(!to || (!b.resourceDeltas.some(d => equalBytes(d.entry.resourceId, resource)) &&
        b.proposedOutputs.every(out => !out.resources.some(r => equalBytes(r.resourceId, resource)) ||
          (out.ownership.kind === 'ownedByPrincipal' && (contains(to, out.ownership.principalId) || equalBytes(s.grantor, out.ownership.principalId))))),
      'capability:scope_violation')
      exercise(cap, amount)
      needed.delete(key)
    } else {
      const { target } = use
      const id = target.kind === 'input' ? inputs[target.index]?.objectId : target.kind === 'output' ? outputs[target.index]?.objectId
        : target.kind === 'withdrawal' ? (target.index < b.withdrawals.length ? accounts[target.index]!.object?.objectId : undefined)
        : target.kind === 'resourceDelta' ? null : undefined
      requireRule(id !== undefined && (target.kind !== 'resourceDelta' || target.index < b.resourceDeltas.length) && acts.length < MAX_TX_ACTS,
        'intent:malformed_inputs')
      requireRule(s.kind === 'ActCap' && (!s.targetObjectId || (id !== null && equalBytes(s.targetObjectId, id))), 'capability:scope_violation')
      exercise(cap, use.amount)
      acts.push({ capability: cap.capability, target, amount: use.amount,
        holder: cap.ownership.kind === 'ownedByPrincipal' ? cap.ownership.principalId : null })
    }
  }
  requireRule(needed.size === 0, 'auth:missing_owner_signature')
  for (const d of b.resourceDeltas) {
    if (d.authorizingCapRef === null) {
      // The issuer signs a definition; its first supply needs no capability, nor does a supply its predicate decides
      requireRule((d.direction === 'mint' && b.definitions.some(x => equalBytes(x.resourceId, d.entry.resourceId))) ||
        definitions(toHex(d.entry.resourceId))?.supplyPolicy === 'predicate-controlled', 'capability:not_found')
      continue
    }
    const cap = find(d.authorizingCapRef), s = cap.capability.spec
    requireRule(s.kind === (d.direction === 'mint' ? 'MintCap' : 'BurnCap') && contains(s.resourceIds, d.entry.resourceId), 'capability:scope_violation')
    exercise(cap, quantity(d.entry))
  }
  grants.settle()
  return acts
}

/** Held, within its time and authority bounds, and not revoked, nor any ancestor of it. */
function requireUsable(o: Holder, b: IntentBody, inputs: readonly VersionedObject[], grants: Grants, effectiveTimeMs: bigint) {
  const c = o.capability, t = c.temporalBound
  requireRule(o.ownership.kind === 'ownedByPrincipal' ? contains(b.requiredSigners, o.ownership.principalId) : isGuarded(o) && inputs.includes(o),
    'capability:not_held')
  requireRule((t.validFromMs === null || effectiveTimeMs >= t.validFromMs) && (t.expiresAtMs === null || effectiveTimeMs <= t.expiresAtMs) &&
    (t.expiresAtAuthorityCutMs === null || b.authorityCutMs <= t.expiresAtAuthorityCutMs), 'capability:expired')
  requireRule(b.authorityCutMs >= c.minAuthorityCutMs, 'capability:stale_authority')
  grants.requireLive(o)
}

const subset = (a: readonly Uint8Array[], b: readonly Uint8Array[]) => a.every(x => contains(b, x))
const sameId = (a: Uint8Array | null, b: Uint8Array | null) => a === b || (a !== null && b !== null && equalBytes(a, b))
const sameIds = (a: readonly Uint8Array[], b: readonly Uint8Array[]) => a.length === b.length && a.every((x, i) => equalBytes(x, b[i]!))
/** Whether `child` permits nothing `parent` does not. */
function narrows(child: CapabilitySpec, parent: CapabilitySpec): boolean {
  if (child.kind === 'ActCap') return parent.kind === 'ActCap' && equalBytes(child.grantor, parent.grantor) && child.scope === parent.scope &&
    (parent.targetObjectId === null || sameId(child.targetObjectId, parent.targetObjectId)) &&
    (parent.boundDigest === null || sameId(child.boundDigest, parent.boundDigest))
  if (parent.kind !== child.kind || !subset(child.resourceIds, parent.resourceIds)) return false
  if (child.kind !== 'SpendCap' || parent.kind !== 'SpendCap') return true
  return equalBytes(child.grantor, parent.grantor) &&
    (parent.allowedRecipients === null || (child.allowedRecipients !== null && subset(child.allowedRecipients, parent.allowedRecipients)))
}
function within(c: Capability, p: Capability): boolean {
  const from = (a: bigint | null, z: bigint | null) => z === null || (a !== null && a >= z)
  const until = (a: bigint | null, z: bigint | null) => z === null || (a !== null && a <= z)
  return from(c.temporalBound.validFromMs, p.temporalBound.validFromMs) && until(c.temporalBound.expiresAtMs, p.temporalBound.expiresAtMs) &&
    until(c.temporalBound.expiresAtAuthorityCutMs, p.temporalBound.expiresAtAuthorityCutMs) && c.minAuthorityCutMs >= p.minAuthorityCutMs
}

/**
 * Who may revoke a root capability: its grantor, or the one issuer of its resources, which must all
 * be defined and not of fixed supply.
 */
export function rootRevoker(s: CapabilitySpec, definition: (id: Uint8Array) => ResourceDescriptor | undefined): Uint8Array {
  if (s.kind === 'SpendCap' || s.kind === 'ActCap') return s.grantor
  const issuer = definition(s.resourceIds[0]!)?.issuerPrincipalId
  requireRule(issuer && s.resourceIds.every(id => {
    const d = definition(id)
    return d && d.supplyPolicy !== 'fixed' && equalBytes(d.issuerPrincipalId, issuer)
  }), 'capability:not_issuable')
  return issuer
}

/**
 * Stage 4's capability half. An output carries a capability only as the unchanged successor of a
 * consumed one, as a root its grantor signs or, when that is a guarded object read or consumed here,
 * its predicate judges (for minting and burning, in the defining transition of the resources), or as a narrower child of one its holder names here. A child's limits are its
 * own: its uses count against its ancestors' too. Records every capability issued.
 */
export function checkCapabilityOutputs(b: IntentBody, inputs: readonly VersionedObject[], refs: readonly VersionedObject[],
  outputs: readonly VersionedObject[], objectOf: ObjectOf, grants: Grants, effectiveTimeMs: bigint): void {
  b.proposedOutputs.forEach((out, i) => {
    const c = out.capability
    if (!c) return
    if (out.identity.kind === 'successor') {
      const p = inputs[out.identity.inputIndex]?.capability
      requireRule(p && equalBytes(encodeLedgerCbor(encodeCapability(c)), encodeLedgerCbor(encodeCapability(p))), 'capability:successor_mismatch')
    } else if (c.lineage.length === 0) {
      const revoker = rootRevoker(c.spec, id => b.definitions.find(d => equalBytes(d.resourceId, id)))
      requireRule(contains(b.requiredSigners, revoker) || grantingObject(out, objectOf), 'capability:grantor_unsigned')
      grants.issue(outputs[i]!.objectId, c, revoker)
    } else {
      const parent = [...inputs, ...refs].find(o => equalBytes(o.objectId, c.lineage[c.lineage.length - 1]!)) as Holder | undefined
      const p = parent?.capability
      requireRule(parent && p, 'capability:not_found')
      requireUsable(parent, b, inputs, grants, effectiveTimeMs)
      requireRule(sameIds(c.lineage, [...p.lineage, parent.objectId]) && c.delegationDepth < p.delegationDepth && narrows(c.spec, p.spec) && within(c, p),
        'capability:not_attenuated')
      // A guarded object passes on under the principal of its accounts, and can revoke by it
      grants.issue(outputs[i]!.objectId, c, parent.ownership.kind === 'ownedByPrincipal' ? parent.ownership.principalId : objectPrincipal(parent.objectId))
    }
  })
}

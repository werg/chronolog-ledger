import { equalBytes, isUnits, toHex, type Capability, type IntentBody, type ObjectRef, type OwnershipGuard, type ResourceEntry, type VersionedObject } from '@chronolog-ledger/core'
import { accountOf, readHold } from './accounts.js'
import { sortIds } from './assets.js'
import { readMessage, readPeer, readVault } from './bridge.js'
import type { Guarding } from './codec.js'
import { readEscrow } from './escrow.js'
import { readOffer, readOrder } from './offers.js'
import { readOffice } from './office.js'
import { readPerson } from './person.js'
import { readMotion, readTreasury } from './treasury.js'
import { readVesting } from './vesting.js'

/**
 * What an intent does to one person, to show before their key signs it. A page has no signing prompt
 * of its own, so an app must call this on the intent it is about to sign, not on the plan it built
 * it from. It reads the intent and the objects it names; whether the ledger accepts it is the
 * kernel's to say. An app should not offer to sign while there are `concerns` it cannot explain.
 */
const readers = { escrow: readEscrow, hold: readHold, vesting: readVesting, treasury: readTreasury, motion: readMotion, office: readOffice, person: readPerson, offer: readOffer, order: readOrder,
  /** A bridge's vault, what it knows of the other ledger away from there, and deposits and exits. */
  vault: readVault, peer: readPeer, message: readMessage }
export type ModuleTerms = { [K in keyof typeof readers]: { readonly module: K; readonly terms: NonNullable<ReturnType<(typeof readers)[K]>> } }[keyof typeof readers]
/** The kit module that guards an object or output and its terms; null when the kit knows neither. */
export function recognize(object: Guarding): ModuleTerms | null {
  for (const [module, read] of Object.entries(readers)) {
    const terms = read(object)
    if (terms) return { module, terms } as ModuleTerms
  }
  return null
}

export type Concern =
  /** An object the intent consumes, or an account it takes from, is not known here, so this review is missing something. */
  | { readonly kind: 'unknown-input'; readonly objectId: string }
  /** Value goes under rules the kit cannot read. */
  | { readonly kind: 'unknown-guard'; readonly output: number }
  /** Value goes where nobody can ever spend it. */
  | { readonly kind: 'frozen'; readonly output: number }
  /** Someone gets to spend the assets of this person or of an object in `settles`, or act for them, without a limit on how much. */
  | { readonly kind: 'unlimited-power'; readonly output: number }
export interface GuardedPart {
  readonly resources: readonly ResourceEntry[]
  readonly rules: ModuleTerms | null
  /** What the transition takes out of the object's own accounts; absent when nothing. */
  readonly draws?: readonly ResourceEntry[]
}
export interface IntentReview {
  /** What leaves this person, net of what returns to them, from objects and accounts. */
  readonly gives: readonly ResourceEntry[]
  readonly receives: readonly ResourceEntry[]
  /** What others get, one entry an output, whoever it comes from. An account may be a contract's (`accountOf`). */
  readonly pays: readonly { readonly to: Uint8Array; readonly resources: readonly ResourceEntry[] }[]
  /** Guarded objects the transition spends, takes from the accounts of, or grants a power over; their signature may be deciding that. */
  readonly settles: readonly GuardedPart[]
  /** What the transition puts under a module's rules. */
  readonly locks: readonly GuardedPart[]
  /** Capabilities the transition issues, and to whom. */
  readonly powers: readonly { readonly capability: Capability; readonly holder: OwnershipGuard }[]
  /** Ids (hex) of capabilities it revokes, and digests (hex) of statements it relies on. */
  readonly revokes: readonly string[]
  readonly statements: readonly string[]
  /** Ids (hex) of what it uses of other ledgers. */
  readonly imports: readonly string[]
  readonly concerns: readonly Concern[]
}

/** Whether a capability is a new power over what is `p`'s. */
const grantorOf = (c: Capability | null, p: Uint8Array) => c !== null && !c.lineage.length && 'grantor' in c.spec && equalBytes(c.spec.grantor, p)

/** `who` is the person: their key, and any other principal that is theirs, such as the account of a `person` they are a device of. */
export function reviewIntent(body: IntentBody, who: Uint8Array | readonly Uint8Array[], find: (ref: ObjectRef) => VersionedObject | null | undefined): IntentReview {
  const amounts = new Map<string, bigint>(), units = new Map<string, Map<string, number>>(), ids = new Map<string, Uint8Array>(), concerns: Concern[] = []
  const count = (r: ResourceEntry, sign: 1 | -1) => {
    const k = toHex(r.resourceId)
    ids.set(k, r.resourceId)
    if (!isUnits(r)) return void amounts.set(k, (amounts.get(k) ?? 0n) + BigInt(sign) * r.amount)
    const held = units.get(k) ?? new Map<string, number>()
    for (const u of r.units) { ids.set(toHex(u), u); held.set(toHex(u), (held.get(toHex(u)) ?? 0) + sign) }
    units.set(k, held)
  }
  const self = who instanceof Uint8Array ? [who] : who, me = (p: Uint8Array) => self.some(x => equalBytes(x, p))
  const mine = (o: OwnershipGuard) => o.kind === 'ownedByPrincipal' && me(o.principalId)
  const guarded = (o: OwnershipGuard) => o.kind === 'ownedByPredicate' || o.kind === 'sharedByPredicate'
  const settles: GuardedPart[] = [], locks: GuardedPart[] = [], pays: { to: Uint8Array; resources: readonly ResourceEntry[] }[] = []
  const known = (ref: ObjectRef) => {
    const o = find(ref)
    if (o && equalBytes(o.objectId, ref.objectId) && o.version === ref.version) return o
    concerns.push({ kind: 'unknown-input', objectId: toHex(ref.objectId) })
    return null
  }
  const drawn = (o: VersionedObject) => {
    const owner = accountOf(o)
    return body.withdrawals.filter(w => equalBytes(w.principalId, owner)).map(({ resourceId, amount }) => ({ resourceId, amount }))
  }
  const objects: Uint8Array[] = []
  for (const ref of body.consumedInputs) {
    const o = known(ref)
    if (!o) continue
    if (mine(o.ownership)) o.resources.forEach(r => count(r, -1))
    else if (guarded(o.ownership)) {
      const draws = drawn(o)
      objects.push(accountOf(o))
      settles.push({ resources: o.resources, rules: recognize(o), ...draws.length ? { draws } : {} })
    }
  }
  // Objects that are only read: what matters of one is what leaves its accounts, and who gets a power over them. Predicates judge that, so each has a redeemer
  if (body.redeemersByTarget.some(r => r.target.kind === 'withdrawal' || r.target.kind === 'grant')) for (const r of body.readOnlyRefs) {
    const o = r.kind === 'object' ? known(r.objectRef) : null
    if (!o || !guarded(o.ownership)) continue
    const draws = drawn(o), owner = accountOf(o)
    objects.push(owner)
    if (draws.length || body.proposedOutputs.some(x => grantorOf(x.capability, owner))) settles.push({ resources: [], rules: recognize(o), ...draws.length ? { draws } : {} })
  }
  for (const w of body.withdrawals) if (me(w.principalId)) count({ resourceId: w.resourceId, amount: w.amount }, -1)
  const powers = body.proposedOutputs.flatMap((o, output) => {
    if (mine(o.ownership)) o.resources.forEach(r => count(r, 1))
    else if (o.ownership.kind === 'ownedByPrincipal') {
      if (o.resources.length) pays.push({ to: o.ownership.principalId, resources: o.resources })
    } else if (guarded(o.ownership)) {
      const rules = recognize(o)
      if (!rules) concerns.push({ kind: 'unknown-guard', output })
      locks.push({ resources: o.resources, rules })
    } else if (o.ownership.kind === 'immutable' && o.resources.length) concerns.push({ kind: 'frozen', output })
    const c = o.capability
    if (!c) return []
    const { limits } = c
    if ([...self, ...objects].some(p => grantorOf(c, p)) && limits.total === null && limits.period === null) concerns.push({ kind: 'unlimited-power', output })
    return [{ capability: c, holder: o.ownership }]
  })
  const net = (sign: 1 | -1): ResourceEntry[] => [
    ...[...amounts].filter(([, n]) => n * BigInt(sign) > 0n).map(([k, n]) => ({ resourceId: ids.get(k)!, amount: n * BigInt(sign) })),
    ...[...units].map(([k, held]) => ({ resourceId: ids.get(k)!, units: sortIds([...held].filter(([, n]) => n * sign > 0).map(([u]) => ids.get(u)!)) })).filter(r => r.units.length)]
  return { gives: net(-1), receives: net(1), pays, settles, locks, powers, revokes: body.revocations.map(r => toHex(r.id)),
    statements: body.readOnlyRefs.flatMap(r => r.kind === 'statement' ? [toHex(r.digest)] : []),
    imports: body.readOnlyRefs.flatMap(r => r.kind === 'import' ? [toHex(r.importId)] : []), concerns }
}

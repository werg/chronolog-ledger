import { equalBytes, objectPrincipal, suppliedAsset, toHex, txId, freshObjectId, type Capability, type IntentBody, type LaidRow, type Laying, type ObjectRef, type OwnershipGuard, type RowTake, type VersionedObject } from '@chronolog-ledger/core'
import { accountOf, type Sum } from './accounts.js'
import { readBox } from './box.js'
import { readMessage, readPeer, readVault } from './bridge.js'
import type { Guarding } from './codec.js'
import { readEscrow } from './escrow.js'
import { readOffice } from './office.js'
import { readPerson } from './person.js'
import { readMotion, readTreasury } from './treasury.js'
import { readVesting } from './vesting.js'

/**
 * What an intent does to one person, to show before their key signs it. A page has no signing prompt
 * of its own, so an app must call this on the intent it is about to sign, not on the plan it built
 * it from. It reads the intent, and the objects and rows it names; whether the ledger accepts it is the
 * kernel's to say. An app should not offer to sign while there are `concerns` it cannot explain.
 */
const readers = { escrow: readEscrow, vesting: readVesting, treasury: readTreasury, motion: readMotion, office: readOffice, person: readPerson, box: readBox,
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
  /** An object the intent consumes, or a contract it takes from, is not known here, so this review is missing something. */
  | { readonly kind: 'unknown-input'; readonly objectId: string }
  /** The same of a row that was laid. */
  | { readonly kind: 'unknown-row'; readonly rowId: string }
  /** Value goes under rules the kit cannot read. */
  | { readonly kind: 'unknown-guard'; readonly output: number }
  /** This person lays something out that anybody can have for nothing. */
  | { readonly kind: 'for-anybody'; readonly take: number }
  /** Someone gets to act for this person or an object in `settles` without a limit on how much. */
  | { readonly kind: 'unlimited-power'; readonly output: number }
export interface GuardedPart {
  readonly rules: ModuleTerms | null
  /** What leaves the object's own account, or comes into that of a new one. */
  readonly sums: readonly Sum[]
}
/** Something that is laid under terms (Spec 17 §2). */
export interface LaidPart extends Sum { readonly owner: Uint8Array; readonly laid: Laying }
export interface IntentReview {
  /**
   * What leaves this person, net of what returns to them. A unit of a collection is an asset by itself (`unitAsset`). What they lay under terms is still theirs,
   * and so it is in `lays` and not here.
   */
  readonly gives: readonly Sum[]
  readonly receives: readonly Sum[]
  /** What others get, one entry a take, whoever it comes from. An account may be a contract's (`accountOf`). */
  readonly pays: readonly (Sum & { readonly to: Uint8Array })[]
  /** What this person, or a contract, puts under terms, and what they get under terms of others. */
  readonly lays: readonly LaidPart[]
  /** Guarded objects the transition spends, takes from the accounts of, or grants a power over; their signature may be deciding that. */
  readonly settles: readonly GuardedPart[]
  /** What the transition puts under a module's rules. */
  readonly locks: readonly GuardedPart[]
  /** What is made of assets here, and what is destroyed. */
  readonly makes: readonly Sum[]
  readonly destroys: readonly Sum[]
  /** Capabilities the transition issues, and to whom. */
  readonly powers: readonly { readonly capability: Capability; readonly holder: OwnershipGuard }[]
  /** Ids (hex) of capabilities it revokes, and digests (hex) of statements it relies on. */
  readonly revokes: readonly string[]
  readonly statements: readonly string[]
  /** Ids (hex) of what it uses of other ledgers. */
  readonly imports: readonly string[]
  readonly concerns: readonly Concern[]
}
/** What a device knows of the ledger that an intent names. */
export interface Known {
  object(ref: ObjectRef): VersionedObject | null | undefined
  row?(rowId: Uint8Array): LaidRow | null | undefined
}

/** Whether a capability is a new power over what is `p`'s. */
const grantorOf = (c: Capability | null, p: Uint8Array) => c !== null && !c.lineage.length && 'grantor' in c.spec && equalBytes(c.spec.grantor, p)
const guarded = (o: OwnershipGuard) => o.kind === 'ownedByPredicate' || o.kind === 'sharedByPredicate'

/** `who` is the person: their key, and any other principal that is theirs, such as the account of a `person` they are a device of. */
export function reviewIntent(body: IntentBody, who: Uint8Array | readonly Uint8Array[], find: Known): IntentReview {
  const net = new Map<string, bigint>(), ids = new Map<string, Uint8Array>(), concerns: Concern[] = []
  const count = ({ resourceId, amount }: Sum, sign: bigint) => { const k = toHex(resourceId); ids.set(k, resourceId); net.set(k, (net.get(k) ?? 0n) + sign * amount) }
  const self = who instanceof Uint8Array ? [who] : who, me = (p: Uint8Array) => self.some(x => equalBytes(x, p))
  const settles: GuardedPart[] = [], pays: (Sum & { to: Uint8Array })[] = [], lays: LaidPart[] = [], makes: Sum[] = [], destroys: Sum[] = [], tx = txId(body)
  const rows = body.rows.map(r => {
    if (r.kind === 'supply') return { owner: null, resourceId: suppliedAsset(r) }
    if (r.kind === 'balance') return r
    const row = find.row?.(r.rowId)
    if (!row) concerns.push({ kind: 'unknown-row', rowId: toHex(r.rowId) })
    return row ?? null
  })
  const made = (i: number) => objectPrincipal(freshOf(i)), freshOf = (i: number) => { const { identity } = body.proposedOutputs[i]!; return identity.kind === 'successor' ? body.consumedInputs[identity.inputIndex]!.objectId : freshObjectId(tx, i) }
  /** Everything that moves, with whom it leaves and whom it reaches; null for a supply, or a row that isn't known here. */
  const moves = body.takes.flatMap((t: RowTake, i) => {
    const row = rows[t.row]
    if (!row) return []
    const to = t.to.kind === 'one' ? t.to.principalId : t.to.kind === 'output' ? made(t.to.index) : null
    return [{ i, owner: row.owner, to, sum: { resourceId: row.resourceId, amount: t.amount }, laid: t.laid, output: t.to.kind === 'output' ? t.to.index : null }]
  })
  for (const { i, owner, to, sum, laid, output } of moves) {
    if (!owner) makes.push(sum)
    if (!to) destroys.push(sum)
    if (owner && me(owner)) count(sum, -1n)
    if (to && me(to)) count(sum, 1n)
    else if (to && output === null && !(owner && equalBytes(owner, to))) pays.push({ to, ...sum })
    if (to && laid) lays.push({ ...sum, owner: to, laid })
    if (laid && owner && me(owner) && !laid.terms.by && !laid.terms.only && !laid.terms.least) concerns.push({ kind: 'for-anybody', take: i })
  }
  const known = (ref: ObjectRef) => {
    const o = find.object(ref)
    if (o && equalBytes(o.objectId, ref.objectId) && o.version === ref.version) return o
    concerns.push({ kind: 'unknown-input', objectId: toHex(ref.objectId) })
    return null
  }
  const drawn = (p: Uint8Array) => moves.flatMap(m => equalBytes(body.takes[m.i]!.by, p) ? [m.sum] : [])
  const objects: Uint8Array[] = []
  for (const ref of body.consumedInputs) {
    const o = known(ref)
    if (!o || !guarded(o.ownership)) continue
    objects.push(accountOf(o))
    settles.push({ rules: recognize(o), sums: drawn(accountOf(o)) })
  }
  // Objects that are only read: what matters of one is what leaves its accounts, and who gets a power over them. Predicates judge that, so each has a redeemer
  if (body.redeemersByTarget.some(r => r.target.kind === 'take' || r.target.kind === 'grant')) for (const r of body.readOnlyRefs) {
    const o = r.kind === 'object' ? known(r.objectRef) : null
    if (!o || !guarded(o.ownership)) continue
    const owner = accountOf(o), sums = drawn(owner)
    objects.push(owner)
    if (sums.length || body.proposedOutputs.some(x => grantorOf(x.capability, owner))) settles.push({ rules: recognize(o), sums })
  }
  const locks = body.proposedOutputs.flatMap((o, output): GuardedPart[] => {
    if (!guarded(o.ownership)) return []
    const rules = recognize(o)
    if (!rules) concerns.push({ kind: 'unknown-guard', output })
    return [{ rules, sums: moves.filter(m => m.output === output).map(m => m.sum) }]
  })
  const powers = body.proposedOutputs.flatMap((o, output) => {
    const c = o.capability
    if (!c) return []
    if ([...self, ...objects].some(p => grantorOf(c, p)) && c.limits.total === null && c.limits.period === null) concerns.push({ kind: 'unlimited-power', output })
    return [{ capability: c, holder: o.ownership }]
  })
  const side = (sign: bigint): Sum[] => [...net].filter(([, n]) => n * sign > 0n).map(([k, n]) => ({ resourceId: ids.get(k)!, amount: n * sign }))
  return { gives: side(-1n), receives: side(1n), pays, lays, settles, locks, makes, destroys, powers, revokes: body.revocations.map(r => toHex(r.id)),
    statements: body.readOnlyRefs.flatMap(r => r.kind === 'statement' ? [toHex(r.digest)] : []),
    imports: body.readOnlyRefs.flatMap(r => r.kind === 'import' ? [toHex(r.importId)] : []), concerns }
}

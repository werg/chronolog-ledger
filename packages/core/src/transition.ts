import { array, bytes, encodeLedgerCbor, record, toCbor, type CborVal } from './cbor.js'
import { concatBytes, encodeUtf8LenPrefixed, fixedBytes, prefixedHash, sha256 } from './ids.js'
import {
  amount, byKind, canonical, checkIndex, digest, domainId, fields, flag, indexUpTo, list, nullable, oneOf, readPart, readValue,
  signature, str, u32, u64, type Reader,
} from './reader.js'
import { checkedUint, u256ToBytes, type U256 } from './u256.js'

/**
 * Spec 03's types and codecs: objects, assets, capabilities, rows, signed statements and the intent a
 * transition's signers sign. The kernel knows no module; a module is a predicate over these types.
 * Quantities are bigint in memory and bstr(32) on the wire.
 */
type Bytes32 = Uint8Array
type U64 = bigint

export interface ObjectRef { objectId: Bytes32; version: U64 }
/** An object and where it lies: with the person or the contract that has it, by the principal that is paid, or alone if nobody can change it. */
export interface HeldRef extends ObjectRef { holder: Bytes32 | null }
/** A capability that is used, by the object that carries it and by whoever gave the first of its line. */
export interface CapRef extends ObjectRef { giver: Bytes32 }

export interface ResourceDescriptor {
  /** Follows from all the rest (`resourceId`), so nobody can put another in its place. It is not written. */
  resourceId: Bytes32
  kind: 'fungible' | 'non-fungible'
  originLogId: Bytes32
  originDomainId: string
  issuerPrincipalId: Bytes32
  salt: Bytes32
  displayDecimals: number
  /**
   * Who may make more of it: only the transition that defines it; its issuer, and whoever has their right to (`MintCap`); or whoever its program lets.
   * That needs no capability, but one that is named must allow it.
   */
  mintedBy: 'nobody' | 'issuer' | 'program'
  /** Asked whenever some of it is made or destroyed, whoever mints. */
  program: Bytes32 | null
  /** The most of it there may be at a time. */
  maxSupply: U256 | null
  metadataDigest: Bytes32
}
export interface SupplyRecord { totalMinted: U256; totalBurned: U256; circulating: U256 }

/**
 * Who has an object. Nobody: it stays as it is for good. A program: it is asked when the object is made, when it is consumed, and about what leaves
 * its accounts. So everything that lies under a program was let in by it, but for what was there from the start.
 */
export type Ownership =
  | { kind: 'nobody' }
  | { kind: 'person'; principalId: Bytes32 }
  | { kind: 'program'; programId: Bytes32 }

export type CapabilitySpec =
  /** Speak for these assets where some is made of them. Whoever has something may destroy it. */
  | { kind: 'MintCap'; resourceIds: Bytes32[] }
  /** Act for `grantor` in `scope`; predicates decide what that is worth. */
  | { kind: 'ActCap'; grantor: Bytes32; scope: string; targetObjectId: Bytes32 | null; boundDigest: Bytes32 | null }
/** What may be used of a capability, its descendants included: in all, in one transition, and in one period of `lengthMs`. */
export interface CapabilityLimits { total: U256 | null; perTx: U256 | null; period: { lengthMs: U64; amount: U256 } | null }
export interface TemporalBound { validFromMs: U64 | null; expiresAtMs: U64 | null; expiresAtAuthorityCutMs: U64 | null }

/**
 * Authority an object carries. The capability is identified by its object's id, which a successor
 * keeps. `lineage` names its ancestors from the root down, the parent last: revoking any of them
 * revokes it, and its use counts against the limits of them all (`GrantRecord`).
 */
export interface Capability {
  spec: CapabilitySpec
  /** Whoever gave the first of its line, with whom the ledger keeps what is left of each: the grantor of a right to act, for one to mint the asset's issuer. */
  giver: Bytes32
  limits: CapabilityLimits
  temporalBound: TemporalBound
  minAuthorityCutMs: U64
  /** How many more levels may be delegated below this capability. */
  delegationDepth: number
  lineage: Bytes32[]
}
export const MAX_DELEGATION_DEPTH = 8
export const MAX_SCOPE_BYTES = 64

export interface VersionedObject {
  objectId: Bytes32
  version: U64
  ownership: Ownership
  datum: Uint8Array
  capability: Capability | null
}
/** What a program is given to judge one thing by, and the most steps it may take. It stands beside that thing, and nowhere without need. */
export interface Redeemer { value: Uint8Array; fuelLimit: U64 }

/** A new object, or the next version of a consumed one. */
export type ProposedIdentity = { kind: 'fresh' } | { kind: 'successor'; inputIndex: number }
export interface ProposedObject {
  identity: ProposedIdentity
  ownership: Ownership
  datum: Uint8Array
  capability: Capability | null
  redeemer: Redeemer | null
  /** For the program of the object that grants the capability. */
  grant: Redeemer | null
}

export type ReadOnlyRef =
  | { kind: 'object'; objectRef: HeldRef }
  /** Something of another ledger's state, for the predicate at `target` to act on. */
  | { kind: 'import'; importId: Bytes32; target: PredicateTarget }
  | { kind: 'statement'; digest: Bytes32 }

/**
 * What a predicate is run to judge. A `take`, the `grant` of an output's capability and the `revocation` of one are what is done in the
 * name of a guarded object, under its principal. A `supply` is that of an asset, which take `index` makes or destroys some of.
 */
export type PredicateTarget = { kind: 'input' | 'output' | 'take' | 'supply' | 'grant' | 'revocation'; index: number }
/** One named use of a capability. The kernel never searches for one. */
export interface CapabilityUse {
  capRef: CapRef
  use:
    | { kind: 'act'; target: PredicateTarget; amount: U256 }
    /** Let an asset say what this take makes of it. */
    | { kind: 'mint'; takeIndex: number }
}
/** Somebody the terms of a row name: one, whoever lays it, or the contract that an output of the same transition makes. */
export type Named = { kind: 'one'; principalId: Bytes32 } | { kind: 'layer' } | { kind: 'output'; index: number }
/** How a row may leave its owner without them (Spec 17 §2). Days are counted from 1970, and are the same everywhere. */
export interface RowTerms {
  /** Who may let it go. Null: anybody. */
  by: Named | null
  /** For each begun `per` of it the owner gets at least `least` of `of`, from others and in the same transition. Without `per` the row is one piece. */
  of: Bytes32
  least: U256
  per: U256 | null
  /** To whom alone, besides the owner. */
  only: Named | null
  /** The first day on which it may leave. */
  from: U64
  /** From then on only the owner may touch it. In `days`: so many after the one on which it is laid, 36,525 at most. */
  until: { kind: 'day' | 'days'; number: U64 }
  /** Whether the owner has to wait for `until` too. */
  bound: boolean
}
/** What an owner attaches to a row they lay. `form`: under which terms they take what they are paid, as whoever pays has to write them. Null: free. */
export interface Laying { terms: RowTerms; form: RowTerms | null }
/** What there is of an asset that is counted, or of one unit of a collection. What lies in rows of a unit is one of `unitAsset`. */
export interface SupplyOf { resourceId: Bytes32; unit: Bytes32 | null }
/** A row that a transition takes from: what somebody has free of an asset, one that was laid, or what there isn't yet of an asset. A take from that makes it. */
export type RowSource = { kind: 'balance'; owner: Bytes32; resourceId: Bytes32 } | { kind: 'row'; rowId: Bytes32 } | { kind: 'supply' } & SupplyOf
/** Where a take goes: to somebody, to the contract that an output of the same transition makes, or back to the supply, which destroys it. */
export type Goes = { kind: 'one'; principalId: Bytes32 } | { kind: 'output'; index: number } | { kind: 'supply' } & SupplyOf
/**
 * So much of `rows[row]` goes there on the word of `by`: somebody who signs, a guarded object that is read or consumed, whose predicate then judges the
 * take, or an asset, for what is made of it (`assetPrincipal`). Only the owner of the row may attach something to it there.
 */
export interface RowTake {
  row: number; amount: U256; by: Bytes32; to: Goes; laid: Laying | null
  /** For the program of the contract that says so. */
  redeemer: Redeemer | null
  /** For the program of the asset, where some of it is made or destroyed. */
  supply: Redeemer | null
}
/** What somebody has to get from others in all, beside what their rows say. */
export interface RowWant { to: Bytes32; of: Bytes32; amount: U256; form: RowTerms | null }
/** A row that was laid, as it lies there: every name and day filled in. */
export interface LaidRow { owner: Bytes32; resourceId: Bytes32; amount: U256; laid: Laying }

/**
 * What is carried out at most once, whoever signs it and however often: an intention, and the account where its mark lies. That is one of the signers,
 * or a contract that decides here. The first four bytes of `id` are the minute until which it can be tried, or `ff ff ff ff` for ever (`onceUntil`).
 */
export interface Once { at: Bytes32; id: Bytes32 }
export interface Revocation { id: Bytes32; giver: Bytes32; redeemer: Redeemer | null }

export interface IntentBody {
  once: Once
  logId: Bytes32
  domainId: string
  authorityCutMs: U64
  /** Nothing in it counts before the one or after the other. */
  validFromMs: U64 | null
  validUntilMs: U64 | null
  requiredSigners: Bytes32[]
  /** What `takes` take from, each once. */
  rows: RowSource[]
  /** All carried out or none. */
  takes: RowTake[]
  wants: RowWant[]
  consumedInputs: { object: HeldRef; redeemer: Redeemer | null }[]
  /** The programs whose word is needed for what is there already: which these are does not follow from the rest. Sorted. */
  guards: Bytes32[]
  readOnlyRefs: ReadOnlyRef[]
  capabilityUses: CapabilityUse[]
  /** Capabilities revoked from this transition on, with everything delegated under them. Sorted by id. */
  revocations: Revocation[]
  /** Canonical CRL programs this transition adds to the ledger's programs (`encodeProgram`). */
  programs: Uint8Array[]
  definitions: ResourceDescriptor[]
  proposedOutputs: ProposedObject[]
}
/**
 * `signatures` has one place for each of the body's `requiredSigners`. It is null for whoever signs the entry this comes in, and for nobody else:
 * that signature covers the body too.
 */
export interface TransitionIntent { body: IntentBody; signatures: (Uint8Array | null)[] }

/**
 * Something principals signed outside the transaction: an agreement, a vote, a quote. `typeId` is
 * the hash of the type's name (`statementType`); `payload` is canonical CBOR the type defines. Each
 * signer signs the digest. The intent names the statements it uses, so its signers commit to them.
 */
export interface StatementCore {
  logId: Bytes32
  domainId: string
  authorityCutMs: U64
  typeId: Bytes32
  signers: Bytes32[]
  payload: Uint8Array
}
export interface SignedStatement { core: StatementCore; signatures: Uint8Array[] }

/** The consuming fact's position in authored order is `(authorTimeMs, factId)`. */
/** Something that can happen once in a topic, and has. */
export type Mark =
  /** An intention was carried out in the name of this account. */
  | { kind: 'once'; onceId: Bytes32 }
  /** This version of an object was used up, which lay here. */
  | { kind: 'used'; objectId: Bytes32; version: U64 }
  /** Something of another ledger was used here: by an object, its account, or an asset. */
  | { kind: 'import'; actor: Bytes32; importId: Bytes32 }
  /** This unit of the collection was made. It can be destroyed, and is never made again. */
  | { kind: 'unit'; unit: Bytes32 }
/** By which transaction. `said`: the hash of the object that was used up, so that what it said can still be told. */
export interface Marked { txId: Bytes32; said: Bytes32 | null }
/**
 * What the ledger keeps of a capability from its issue on, by object id. The object says who holds
 * it; this says what is left of it, so a use reads the capability and never has to consume it.
 */
export interface GrantRecord {
  limits: CapabilityLimits
  lineage: Bytes32[]
  /** Who may revoke it: its grantor, the issuer of its resources, or the holder who delegated it (null for a predicate). */
  revoker: Bytes32
  revoked: boolean
  /** Used so far; zero without a total. */
  used: U256
  /** The latest period (`effectiveTimeMs / lengthMs`) it was used in, and what was used in it. Zero without a period limit. */
  period: U64
  usedInPeriod: U256
}
/** What a principal, or a guarded object, has of one fungible resource outside objects: 16 bytes, the lowest first. Always as many, so an amount has one form. An empty account has none. */
export function encodeBalance(amount: U256): Uint8Array {
  if (amount < 1n || amount >> 128n) throw new RangeError('balance')
  return Uint8Array.from({ length: 16 }, (_, i) => Number(amount >> BigInt(8 * i) & 255n))
}
export function decodeBalance(row: Uint8Array): U256 {
  const n = row.reduceRight((n, b) => n << 8n | BigInt(b), 0n)
  if (row.length !== 16 || !n) throw new TypeError('balance')
  return n
}

const wireAmount = (n: U256) => u256ToBytes(n)
function wireRef(r: ObjectRef) {
  return { objectId: fixedBytes(r.objectId), version: checkedUint(r.version) }
}
const wireHeld = (r: HeldRef) => ({ holder: r.holder && fixedBytes(r.holder), ...wireRef(r) })
const wireCap = (r: CapRef) => ({ giver: fixedBytes(r.giver), ...wireRef(r) })
const wireIds = (ids: readonly Uint8Array[]) => ids.map(id => fixedBytes(id))
const wireId = (id: Uint8Array | null) => id && fixedBytes(id)
const wireTime = (t: U64 | null) => t === null ? null : checkedUint(t)
const wireRedeemer = (r: Redeemer | null) => r && { value: r.value, fuelLimit: checkedUint(r.fuelLimit) }
function wireSpec(s: CapabilitySpec) {
  switch (s.kind) {
    case 'MintCap': return { kind: s.kind, resourceIds: wireIds(s.resourceIds) }
    case 'ActCap': return { kind: s.kind, grantor: fixedBytes(s.grantor), scope: s.scope,
      targetObjectId: wireId(s.targetObjectId), boundDigest: wireId(s.boundDigest) }
  }
}
const wireLimit = (n: U256 | null) => n === null ? null : wireAmount(n)
const wireLimits = (l: CapabilityLimits) => ({ total: wireLimit(l.total), perTx: wireLimit(l.perTx),
  period: l.period && { lengthMs: checkedUint(l.period.lengthMs), amount: wireAmount(l.period.amount) } })
function wireCapability(c: Capability | null) {
  return c && {
    spec: wireSpec(c.spec), giver: fixedBytes(c.giver), limits: wireLimits(c.limits),
    temporalBound: { validFromMs: wireTime(c.temporalBound.validFromMs), expiresAtMs: wireTime(c.temporalBound.expiresAtMs),
      expiresAtAuthorityCutMs: wireTime(c.temporalBound.expiresAtAuthorityCutMs) },
    minAuthorityCutMs: checkedUint(c.minAuthorityCutMs), delegationDepth: checkIndex(c.delegationDepth, MAX_DELEGATION_DEPTH),
    lineage: wireIds(c.lineage),
  }
}
function wireOwnership(g: Ownership) {
  switch (g.kind) {
    case 'nobody': return { kind: g.kind }
    case 'person': return { kind: g.kind, principalId: fixedBytes(g.principalId) }
    case 'program': return { kind: g.kind, programId: fixedBytes(g.programId) }
  }
}
const wireContent = (o: VersionedObject | ProposedObject) => ({
  ownership: wireOwnership(o.ownership), datum: o.datum, capability: wireCapability(o.capability),
})
function wireTarget(t: PredicateTarget) { return { kind: t.kind, index: checkIndex(t.index) } }
function wireDescriptor(d: Omit<ResourceDescriptor, 'resourceId'>) {
  return { kind: d.kind, mintedBy: d.mintedBy, program: wireId(d.program), originDomainId: d.originDomainId, originLogId: fixedBytes(d.originLogId), issuerPrincipalId: fixedBytes(d.issuerPrincipalId),
    salt: fixedBytes(d.salt), displayDecimals: checkIndex(d.displayDecimals), maxSupply: d.maxSupply === null ? null : wireAmount(d.maxSupply), metadataDigest: fixedBytes(d.metadataDigest) }
}

const wireNamed = (n: Named | null) => n && (n.kind === 'one' ? { kind: n.kind, principalId: fixedBytes(n.principalId) } : n.kind === 'output' ? { kind: n.kind, index: checkIndex(n.index) } : { kind: n.kind })
const wireTerms = (t: RowTerms | null) => t && { by: wireNamed(t.by), of: fixedBytes(t.of), least: wireAmount(t.least), per: wireLimit(t.per), only: wireNamed(t.only),
  from: checkedUint(t.from), until: { kind: t.until.kind, number: checkedUint(t.until.number) }, bound: t.bound }
const wireSupply = (s: SupplyOf) => ({ kind: 'supply', resourceId: fixedBytes(s.resourceId), unit: wireId(s.unit) })
const wireSource = (r: RowSource) => r.kind === 'supply' ? wireSupply(r) : r.kind === 'row' ? { kind: r.kind, rowId: fixedBytes(r.rowId) } : { kind: r.kind, owner: fixedBytes(r.owner), resourceId: fixedBytes(r.resourceId) }
const wireGoes = (g: Goes) => g.kind === 'supply' ? wireSupply(g) : g.kind === 'output' ? { kind: g.kind, index: checkIndex(g.index) } : { kind: g.kind, principalId: fixedBytes(g.principalId) }
const wireLaying = (l: Laying | null) => l && { terms: wireTerms(l.terms), form: wireTerms(l.form) }
export const encodeLaidRow = (r: LaidRow): CborVal => toCbor({ owner: fixedBytes(r.owner), resourceId: fixedBytes(r.resourceId), amount: wireAmount(r.amount), laid: wireLaying(r.laid) })

type Described = Omit<ResourceDescriptor, 'resourceId'>
export const encodeResourceDescriptor = (d: Described): CborVal => toCbor(wireDescriptor(d))
/** An asset is called by all that is said of it. */
export const resourceId = (d: Described): Bytes32 => prefixedHash('chronolog-ledger/asset/v1', encodeLedgerCbor(encodeResourceDescriptor(d)))
export const described = (d: Described): ResourceDescriptor => ({ ...d, resourceId: resourceId(d) })
export const encodeSupplyRecord = (s: SupplyRecord): CborVal => toCbor({
  totalMinted: wireAmount(s.totalMinted), totalBurned: wireAmount(s.totalBurned), circulating: wireAmount(s.circulating) })
export const encodeGrantRecord = (g: GrantRecord): CborVal => toCbor({ limits: wireLimits(g.limits), lineage: wireIds(g.lineage),
  revoker: fixedBytes(g.revoker), revoked: g.revoked, used: wireAmount(g.used), period: checkedUint(g.period), usedInPeriod: wireAmount(g.usedInPeriod) })
export const encodeCapability = (c: Capability): CborVal => toCbor(wireCapability(c))
export const encodeVersionedObject = (o: VersionedObject): CborVal => toCbor({
  ...wireRef(o), ...wireContent(o) })
export const encodeIntentBody = (b: IntentBody): CborVal => toCbor({
  once: { at: fixedBytes(b.once.at), id: fixedBytes(b.once.id) }, logId: fixedBytes(b.logId), domainId: b.domainId, authorityCutMs: checkedUint(b.authorityCutMs),
  validFromMs: wireTime(b.validFromMs), validUntilMs: wireTime(b.validUntilMs),
  rows: b.rows.map(wireSource),
  takes: b.takes.map(t => ({ row: checkIndex(t.row), amount: wireAmount(t.amount), by: fixedBytes(t.by), to: wireGoes(t.to), laid: wireLaying(t.laid),
      redeemer: wireRedeemer(t.redeemer), supply: wireRedeemer(t.supply) })),
  wants: b.wants.map(w => ({ to: fixedBytes(w.to), of: fixedBytes(w.of), amount: wireAmount(w.amount), form: wireTerms(w.form) })),
  requiredSigners: wireIds(b.requiredSigners), consumedInputs: b.consumedInputs.map(x => ({ object: wireHeld(x.object), redeemer: wireRedeemer(x.redeemer) })), guards: wireIds(b.guards),
  readOnlyRefs: b.readOnlyRefs.map(r => r.kind === 'object' ? { kind: r.kind, objectRef: wireHeld(r.objectRef) }
      : r.kind === 'statement' ? { kind: r.kind, digest: fixedBytes(r.digest) }
      : { kind: r.kind, importId: fixedBytes(r.importId), target: wireTarget(r.target) }),
  capabilityUses: b.capabilityUses.map(({ capRef, use }) => ({ capRef: wireCap(capRef), use: use.kind === 'mint' ? { kind: use.kind, takeIndex: checkIndex(use.takeIndex) }
      : { kind: use.kind, target: wireTarget(use.target), amount: wireAmount(use.amount) } })),
  revocations: b.revocations.map(r => ({ id: fixedBytes(r.id), giver: fixedBytes(r.giver), redeemer: wireRedeemer(r.redeemer) })), programs: b.programs, definitions: b.definitions.map(wireDescriptor),
  proposedOutputs: b.proposedOutputs.map(o => ({ ...wireContent(o), redeemer: wireRedeemer(o.redeemer), grant: wireRedeemer(o.grant),
      identity: o.identity.kind === 'successor' ? { kind: 'successor', inputIndex: checkIndex(o.identity.inputIndex) } : { kind: o.identity.kind } })),
  })
export const encodeTransitionIntent = (i: TransitionIntent): CborVal =>
  record({ body: encodeIntentBody(i.body), signatures: toCbor(i.signatures.map(s => s && fixedBytes(s, 3309))) })
export const encodeStatementCore = (s: StatementCore): CborVal => toCbor({ logId: fixedBytes(s.logId), domainId: s.domainId,
  authorityCutMs: checkedUint(s.authorityCutMs), typeId: fixedBytes(s.typeId), signers: wireIds(s.signers), payload: s.payload })
export const encodeSignedStatement = (s: SignedStatement): CborVal =>
  record({ core: encodeStatementCore(s.core), signatures: array(s.signatures.map(x => bytes(fixedBytes(x, 3309)))) })

export const OBJECT_PRINCIPAL = 'chronolog-ledger/object-principal/v1'
/**
 * The id under which a predicate-guarded object has accounts. Anyone can pay into them; only a
 * take its predicate accepts takes out of them, and the object need not be consumed. A successor
 * keeps the object's id and with it the accounts. The preimage is one CBOR map, not a prefixed one,
 * so a predicate can compute it (`principalOf` in the kit); it can never be a key's `principalId`.
 */
export const objectPrincipal = (objectId: Bytes32): Bytes32 => sha256(encodeLedgerCbor(record({ [OBJECT_PRINCIPAL]: bytes(fixedBytes(objectId)) })))

/** Who an asset is where it gives and takes back what there is of it. It can never be a key's `principalId` either. */
export const assetPrincipal = (resourceId: Bytes32): Bytes32 => sha256(encodeLedgerCbor(record({ 'chronolog-ledger/asset-principal/v1': bytes(fixedBytes(resourceId)) })))
/** What a unit of a collection is called in rows: an asset of which there is one. */
export const unitAsset = (collection: Bytes32, unit: Bytes32): Bytes32 => prefixedHash('chronolog-ledger/unit/v1', fixedBytes(collection), fixedBytes(unit))
/** What of a supply lies in rows. */
export const suppliedAsset = (s: SupplyOf): Bytes32 => s.unit ? unitAsset(s.resourceId, s.unit) : s.resourceId

/** With whom an object lies that is owned like this. */
export const holderOf = (g: Ownership, objectId: Bytes32): Bytes32 | null =>
  g.kind === 'nobody' ? null : g.kind === 'person' ? g.principalId : objectPrincipal(objectId)
export const heldRef = (o: Pick<VersionedObject, 'objectId' | 'version' | 'ownership'>): HeldRef =>
  ({ holder: holderOf(o.ownership, o.objectId), objectId: o.objectId, version: o.version })

const PERIOD_MINUTES = 32 * 24 * 60
/** The minute after which nobody can carry it out any more, or null if that never comes. */
export function onceUntil(id: Bytes32): number | null {
  const n = new DataView(id.buffer, id.byteOffset).getUint32(0)
  return n === 0xffffffff ? null : n
}
/** An id for something that can be tried until the end of a minute, or for ever, made of 28 bytes that nobody can guess. */
export function onceId(untilMinute: number | null, secret: Uint8Array): Bytes32 {
  if (untilMinute !== null && !(Number.isInteger(untilMinute) && untilMinute >= 0 && untilMinute < 0xffffffff)) throw new RangeError('once')
  const id = new Uint8Array(32)
  new DataView(id.buffer).setUint32(0, untilMinute ?? 0xffffffff)
  id.set(fixedBytes(secret, 28), 4)
  return id
}
/** Where a mark lies in its topic. The first byte of the key says what of the four it is, since people choose the ids of what they carry out. */
export function markPlace(m: Mark): { table: 'marks' | 'marks/even' | 'marks/odd'; key: Uint8Array } {
  switch (m.kind) {
    case 'once': {
      const until = onceUntil(m.onceId)
      return { table: until === null ? 'marks' : Math.floor(until / PERIOD_MINUTES) % 2 ? 'marks/odd' : 'marks/even', key: concatBytes(Uint8Array.of(0), m.onceId) }
    }
    case 'used': { const version = new Uint8Array(8); new DataView(version.buffer).setBigUint64(0, m.version); return { table: 'marks', key: concatBytes(Uint8Array.of(1), m.objectId, version) } }
    case 'import': return { table: 'marks', key: concatBytes(Uint8Array.of(2), m.actor, m.importId) }
    case 'unit': return { table: 'marks', key: concatBytes(Uint8Array.of(3), m.unit) }
  }
}

export const txId = (body: IntentBody) => prefixedHash('chronolog-ledger/tx/v2', encodeLedgerCbor(encodeIntentBody(body)))
/**
 * The transition without who signs it and what statements it relies on, for whoever agrees to exactly this one in a statement before that is known.
 * All of `once` is in it, so what they agreed to happens at most once.
 */
export const planId = (body: IntentBody) => prefixedHash('chronolog-ledger/plan/v1',
  encodeLedgerCbor(encodeIntentBody({ ...body, requiredSigners: [], guards: [], readOnlyRefs: body.readOnlyRefs.filter(r => r.kind !== 'statement') })))

/** Chronolog's content address of bytes that link nothing: how a program is named. */
export const contentRef = (content: Uint8Array): Bytes32 =>
  prefixedHash('', encodeUtf8LenPrefixed('chronolog/cas/v1'), Uint8Array.of(0), encodeLedgerCbor(array([bytes(content), array([])])))
export const statementType = (name: string) => prefixedHash('chronolog-ledger/statement-type/v1', encodeUtf8LenPrefixed(name))
export const statementDigest = (core: StatementCore) =>
  prefixedHash('chronolog-ledger/statement/v1', encodeLedgerCbor(encodeStatementCore(core)))
const readHeld = fields<HeldRef>({ holder: nullable(digest), objectId: digest, version: u64 })
const readCap = fields<CapRef>({ giver: digest, objectId: digest, version: u64 })
const readOwnership = byKind<Ownership>({
  nobody: fields({ kind: oneOf('nobody') }),
  person: fields({ kind: oneOf('person'), principalId: digest }),
  program: fields({ kind: oneOf('program'), programId: digest }),
})
const readRedeemer = nullable(fields<Redeemer>({ value: canonical, fuelLimit: u64 }))
const readSpec = byKind<CapabilitySpec>({
  MintCap: fields({ kind: oneOf('MintCap'), resourceIds: list(digest) }),
  ActCap: fields({ kind: oneOf('ActCap'), grantor: digest, scope: str, targetObjectId: nullable(digest), boundDigest: nullable(digest) }),
})
const readLimits = fields<CapabilityLimits>({ total: nullable(amount), perTx: nullable(amount),
  period: nullable(fields<{ lengthMs: U64; amount: U256 }>({ lengthMs: u64, amount })) })
const readCapability = fields<Capability>({
  spec: readSpec, giver: digest, limits: readLimits,
  temporalBound: fields<TemporalBound>({ validFromMs: nullable(u64), expiresAtMs: nullable(u64), expiresAtAuthorityCutMs: nullable(u64) }),
  minAuthorityCutMs: u64, delegationDepth: indexUpTo(MAX_DELEGATION_DEPTH), lineage: list(digest),
})
const content = { ownership: readOwnership, datum: canonical, capability: nullable(readCapability) }
const readTarget = fields<PredicateTarget>({ kind: oneOf('input', 'output', 'take', 'supply', 'grant', 'revocation'), index: u32 })
const readDescribed = fields<Described>({
  kind: oneOf('fungible', 'non-fungible'), originLogId: digest, originDomainId: domainId,
  issuerPrincipalId: digest, salt: digest, displayDecimals: u32, mintedBy: oneOf('nobody', 'issuer', 'program'),
  program: nullable(digest), maxSupply: nullable(amount), metadataDigest: digest,
})
const readDescriptor: Reader<ResourceDescriptor> = v => described(readDescribed(v))
const above = <T extends bigint>(read: Reader<T>, most?: T): Reader<T> => v => {
  const n = read(v)
  if (n < 1n || most !== undefined && n > most) throw new TypeError('row terms')
  return n
}
const readNamed = nullable(byKind<Named>({ one: fields({ kind: oneOf('one'), principalId: digest }), layer: fields({ kind: oneOf('layer') }), output: fields({ kind: oneOf('output'), index: u32 }) }))
const readSupply = fields<{ kind: 'supply' } & SupplyOf>({ kind: oneOf('supply'), resourceId: digest, unit: nullable(digest) })
const readTerms = fields<RowTerms>({
  by: readNamed, of: digest, least: amount, per: nullable(above(amount)), only: readNamed, from: u64, bound: flag,
  until: byKind<RowTerms['until']>({ day: fields({ kind: oneOf('day'), number: u64 }), days: fields({ kind: oneOf('days'), number: above(u64, 36_525n) }) }),
})
const readLaying = fields<Laying>({ terms: readTerms, form: nullable(readTerms) })
const readBody = fields<IntentBody>({
  rows: list(byKind<RowSource>({ balance: fields({ kind: oneOf('balance'), owner: digest, resourceId: digest }), row: fields({ kind: oneOf('row'), rowId: digest }), supply: readSupply })),
  takes: list(fields<RowTake>({ row: u32, amount, by: digest, laid: nullable(readLaying), redeemer: readRedeemer, supply: readRedeemer,
    to: byKind<Goes>({ one: fields({ kind: oneOf('one'), principalId: digest }), output: fields({ kind: oneOf('output'), index: u32 }), supply: readSupply }) })),
  wants: list(fields<RowWant>({ to: digest, of: digest, amount, form: nullable(readTerms) })),
  once: fields<Once>({ at: digest, id: digest }), logId: digest, domainId, authorityCutMs: u64, validFromMs: nullable(u64), validUntilMs: nullable(u64),
  requiredSigners: list(digest), consumedInputs: list(fields<IntentBody['consumedInputs'][number]>({ object: readHeld, redeemer: readRedeemer })), guards: list(digest),
  readOnlyRefs: list(byKind<ReadOnlyRef>({
    object: fields({ kind: oneOf('object'), objectRef: readHeld }),
    import: fields({ kind: oneOf('import'), importId: digest, target: readTarget }),
    statement: fields({ kind: oneOf('statement'), digest }),
  })),
  capabilityUses: list(fields<CapabilityUse>({ capRef: readCap, use: byKind<CapabilityUse['use']>({
    act: fields({ kind: oneOf('act'), target: readTarget, amount }),
    mint: fields({ kind: oneOf('mint'), takeIndex: u32 }),
  }) })),
  revocations: list(fields<Revocation>({ id: digest, giver: digest, redeemer: readRedeemer })), programs: list(canonical), definitions: list(readDescriptor),
  proposedOutputs: list(fields<ProposedObject>({ ...content, redeemer: readRedeemer, grant: readRedeemer, identity: byKind<ProposedIdentity>({
    fresh: fields({ kind: oneOf('fresh') }), successor: fields({ kind: oneOf('successor'), inputIndex: u32 }),
  }) })),
})
type Encoded = CborVal | Uint8Array
export const decodeIntentBody = (v: Encoded) => readValue(v, readBody)
export const decodeTransitionIntent = (v: Encoded) =>
  readPart(v, fields<TransitionIntent>({ body: readBody, signatures: list(nullable(signature)) }))
export const decodeVersionedObject = (v: Encoded) => readValue(v, fields<VersionedObject>({
  ...content, objectId: digest, version: u64 }))
export const decodeLaidRow = (v: Encoded) => readValue(v, fields<LaidRow>({ owner: digest, resourceId: digest, amount, laid: readLaying }))
export const decodeSignedStatement = (v: Encoded) => readPart(v, fields<SignedStatement>({
  core: fields<StatementCore>({ logId: digest, domainId, authorityCutMs: u64, typeId: digest, signers: list(digest), payload: canonical }),
  signatures: list(signature),
}))
export const decodeResourceDescriptor = (v: Encoded) => readValue(v, readDescriptor)
export const decodeSupplyRecord = (v: Encoded) => readValue(v, fields<SupplyRecord>({
  totalMinted: amount, totalBurned: amount, circulating: amount,
}))
export const encodeMarked = (m: Marked): CborVal => toCbor({ txId: fixedBytes(m.txId), said: m.said && fixedBytes(m.said) })
export const decodeMarked = (v: Encoded) => readValue(v, fields<Marked>({ txId: digest, said: nullable(digest) }))
export const decodeGrantRecord = (v: Encoded) => readValue(v, fields<GrantRecord>({ limits: readLimits, lineage: list(digest),
  revoker: digest, revoked: flag, used: amount, period: u64, usedInPeriod: amount }))

import { array, bytes, encodeLedgerCbor, record, toCbor, type CborVal } from './cbor.js'
import { encodeUtf8LenPrefixed, fixedBytes, prefixedHash, sha256 } from './ids.js'
import {
  amount, byKind, canonical, casRef, checkIndex, digest, fields, flag, indexUpTo, list, nullable, oneOf, readPart, readValue,
  signature, str, u32, u64, type Reader,
} from './reader.js'
import { checkedUint, u256ToBytes, type U256 } from './u256.js'

/**
 * Spec 03's types and codecs: objects, resources, capabilities, signed statements and the intent a
 * transition's signers sign. The kernel knows no module; a module is a predicate over these types.
 * Quantities are bigint in memory and bstr(32) on the wire.
 */
type Bytes32 = Uint8Array
type U64 = bigint
type CasRef = readonly ['cas', Bytes32]

export interface ObjectRef { objectId: Bytes32; version: U64 }

/** An amount of a fungible resource, or a sorted, non-empty set of units of a non-fungible one. */
export type ResourceEntry =
  | { resourceId: Bytes32; amount: U256 }
  | { resourceId: Bytes32; units: Bytes32[] }
export const isUnits = (r: ResourceEntry): r is Extract<ResourceEntry, { units: Bytes32[] }> => 'units' in r
/** How much an entry counts against a supply or a capability's limit: its amount, or its number of units. */
export const quantity = (r: ResourceEntry): U256 => isUnits(r) ? BigInt(r.units.length) : r.amount

export interface ResourceDescriptor {
  resourceId: Bytes32
  kind: 'fungible' | 'non-fungible'
  originLogId: Bytes32
  originDomainId: string
  issuerPrincipalId: Bytes32
  salt: Bytes32
  displayDecimals: number
  /** `fixed`: only the defining transition mints. `capped`: `maxSupply` bounds what circulates.
   * `predicate-controlled`: the policy predicate alone decides every mint and burn; none needs a capability, but one that is named must allow it. */
  supplyPolicy: 'fixed' | 'capability-controlled' | 'capped' | 'predicate-controlled'
  maxSupply: U256 | null
  policyPredicateRef: CasRef | null
  metadataDigest: Bytes32
}
export interface SupplyRecord { resourceId: Bytes32; totalMinted: U256; totalBurned: U256; circulating: U256 }

export type OwnershipGuard =
  | { kind: 'immutable' }
  | { kind: 'ownedByPrincipal'; principalId: Bytes32 }
  | { kind: 'ownedByPredicate'; predicateRef: CasRef; paramsDigest: Bytes32; checkOnInit: boolean }
  | { kind: 'sharedByPredicate'; domainId: string; predicateRef: CasRef; paramsDigest: Bytes32 }

export type CapabilitySpec =
  | { kind: 'MintCap'; resourceIds: Bytes32[] }
  | { kind: 'BurnCap'; resourceIds: Bytes32[] }
  /** Spend what `grantor` owns, to `allowedRecipients` only unless null. */
  | { kind: 'SpendCap'; grantor: Bytes32; resourceIds: Bytes32[]; allowedRecipients: Bytes32[] | null }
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
  domainId: string
  ownership: OwnershipGuard
  resources: ResourceEntry[]
  datum: Uint8Array
  capability: Capability | null
  provenance: { originLogId: Bytes32; originDomainId: string; createdTxId: Bytes32 }
}

/** A new object, the next version of a consumed one, or value paid into its owner's accounts: no object then. */
export type ProposedIdentity = { kind: 'fresh' } | { kind: 'successor'; inputIndex: number } | { kind: 'account' }
export interface ProposedObject {
  identity: ProposedIdentity
  ownership: OwnershipGuard
  resources: ResourceEntry[]
  datum: Uint8Array
  capability: Capability | null
  /**
   * The predicate-guarded input this output settles, or null. A predicate judges the outputs
   * allocated to its own input, so two inputs can never count one output.
   */
  allocatedTo: number | null
}

export type ReadOnlyRef =
  | { kind: 'object'; objectRef: ObjectRef }
  /** Something of another ledger's state, for the predicate at `target` to act on. */
  | { kind: 'import'; importId: Bytes32; target: PredicateTarget }
  | { kind: 'statement'; digest: Bytes32 }

/**
 * What a predicate is run to judge. The last three are what is done in the name of a guarded object,
 * under the principal of its accounts: a `withdrawal`, the `grant` of an output's capability, and the
 * `revocation` of one.
 */
export type PredicateTarget = { kind: 'input' | 'output' | 'resourceDelta' | 'withdrawal' | 'grant' | 'revocation'; index: number }
/** One named use of a capability. The kernel never searches for one. */
export interface CapabilityUse {
  capRef: ObjectRef
  use:
    | { kind: 'spend'; inputIndex: number; resourceId: Bytes32 }
    | { kind: 'act'; target: PredicateTarget; amount: U256 }
    | { kind: 'withdraw'; withdrawalIndex: number }
}
/**
 * Value taken out of an account of a fungible resource. `principalId` is a principal, or the
 * `objectPrincipal` of a guarded object this transition reads or consumes, whose predicate then
 * judges the withdrawal under a target of its own. What is paid in is an output
 * (`ProposedIdentity`).
 */
export interface Withdrawal { principalId: Bytes32; resourceId: Bytes32; amount: U256 }
export interface ResourceDelta {
  entry: ResourceEntry
  direction: 'mint' | 'burn'
  /** Null only for a mint of a resource this same intent defines. */
  authorizingCapRef: ObjectRef | null
}
export interface TargetedRedeemer { target: PredicateTarget; redeemer: Uint8Array; fuelLimit: U64 }

export interface IntentBody {
  logId: Bytes32
  domainId: string
  authorityCutMs: U64
  requiredSigners: Bytes32[]
  consumedInputs: ObjectRef[]
  /** Sorted by principal, then resource; one for each account. */
  withdrawals: Withdrawal[]
  readOnlyRefs: ReadOnlyRef[]
  capabilityUses: CapabilityUse[]
  /** Capabilities (object ids) revoked from this transition on, with everything delegated under them. */
  revocations: Bytes32[]
  /** Canonical CRL programs this transition adds to the ledger's programs (`encodeProgram`). */
  programs: Uint8Array[]
  definitions: ResourceDescriptor[]
  proposedOutputs: ProposedObject[]
  resourceDeltas: ResourceDelta[]
  redeemersByTarget: TargetedRedeemer[]
  declaredBounds: {
    maxFuel: U64
    maxOutputs: number
    maxDatumBytes: number
    validFromMs: U64 | null
    validUntilMs: U64 | null
  }
  commandId: Bytes32 | null
}
export interface TransitionIntent { body: IntentBody; signatures: Uint8Array[] }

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
/** Who used up a version of an object and when. `object` is the hash of its canonical bytes, so that what it said can still be told (Spec 07 §4). */
export interface ConsumedMarker { txId: Bytes32; factId: Bytes32; authorTimeMs: U64; object: Bytes32 }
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
/** What a principal, or a guarded object, has of one fungible resource outside objects. An empty account has no record. */
export interface AccountRecord { balance: U256 }
/** A unit that was ever minted. The record outlives a burn, so the unit can never be minted again. */
export interface UnitMarker { mintTxId: Bytes32 }

const wireAmount = (n: U256) => u256ToBytes(n)
function wireRef(r: ObjectRef) {
  return { objectId: fixedBytes(r.objectId), version: checkedUint(r.version) }
}
const wireIds = (ids: readonly Uint8Array[]) => ids.map(id => fixedBytes(id))
const wireId = (id: Uint8Array | null) => id && fixedBytes(id)
const wireTime = (t: U64 | null) => t === null ? null : checkedUint(t)
function wireCas(ref: CasRef | null) {
  if (ref === null) return null
  if (ref.length !== 2 || ref[0] !== 'cas') throw new TypeError('CasRef')
  return ['cas', fixedBytes(ref[1])]
}
function wireEntry(r: ResourceEntry) {
  return isUnits(r) ? { resourceId: fixedBytes(r.resourceId), units: wireIds(r.units) }
    : { resourceId: fixedBytes(r.resourceId), amount: wireAmount(r.amount) }
}
function wireSpec(s: CapabilitySpec) {
  switch (s.kind) {
    case 'MintCap': case 'BurnCap': return { kind: s.kind, resourceIds: wireIds(s.resourceIds) }
    case 'SpendCap': return { kind: s.kind, grantor: fixedBytes(s.grantor), resourceIds: wireIds(s.resourceIds),
      allowedRecipients: s.allowedRecipients && wireIds(s.allowedRecipients) }
    case 'ActCap': return { kind: s.kind, grantor: fixedBytes(s.grantor), scope: s.scope,
      targetObjectId: wireId(s.targetObjectId), boundDigest: wireId(s.boundDigest) }
  }
}
const wireLimit = (n: U256 | null) => n === null ? null : wireAmount(n)
const wireLimits = (l: CapabilityLimits) => ({ total: wireLimit(l.total), perTx: wireLimit(l.perTx),
  period: l.period && { lengthMs: checkedUint(l.period.lengthMs), amount: wireAmount(l.period.amount) } })
function wireCapability(c: Capability | null) {
  return c && {
    spec: wireSpec(c.spec), limits: wireLimits(c.limits),
    temporalBound: { validFromMs: wireTime(c.temporalBound.validFromMs), expiresAtMs: wireTime(c.temporalBound.expiresAtMs),
      expiresAtAuthorityCutMs: wireTime(c.temporalBound.expiresAtAuthorityCutMs) },
    minAuthorityCutMs: checkedUint(c.minAuthorityCutMs), delegationDepth: checkIndex(c.delegationDepth, MAX_DELEGATION_DEPTH),
    lineage: wireIds(c.lineage),
  }
}
function wireOwnership(g: OwnershipGuard) {
  switch (g.kind) {
    case 'immutable': return { kind: g.kind }
    case 'ownedByPrincipal': return { kind: g.kind, principalId: fixedBytes(g.principalId) }
    case 'ownedByPredicate': return { kind: g.kind, predicateRef: wireCas(g.predicateRef), paramsDigest: fixedBytes(g.paramsDigest),
      checkOnInit: g.checkOnInit }
    case 'sharedByPredicate': return { kind: g.kind, domainId: g.domainId, predicateRef: wireCas(g.predicateRef),
      paramsDigest: fixedBytes(g.paramsDigest) }
  }
}
const wireContent = (o: VersionedObject | ProposedObject) => ({
  ownership: wireOwnership(o.ownership), resources: o.resources.map(wireEntry), datum: o.datum, capability: wireCapability(o.capability),
})
function wireTarget(t: PredicateTarget) { return { kind: t.kind, index: checkIndex(t.index) } }
function wireDescriptor(d: ResourceDescriptor) {
  return { ...d, resourceId: fixedBytes(d.resourceId), originLogId: fixedBytes(d.originLogId), issuerPrincipalId: fixedBytes(d.issuerPrincipalId),
    salt: fixedBytes(d.salt), displayDecimals: checkIndex(d.displayDecimals), maxSupply: d.maxSupply === null ? null : wireAmount(d.maxSupply),
    policyPredicateRef: wireCas(d.policyPredicateRef), metadataDigest: fixedBytes(d.metadataDigest) }
}

export const encodeResourceDescriptor = (d: ResourceDescriptor): CborVal => toCbor(wireDescriptor(d))
export const encodeSupplyRecord = (s: SupplyRecord): CborVal => toCbor({ resourceId: fixedBytes(s.resourceId),
  totalMinted: wireAmount(s.totalMinted), totalBurned: wireAmount(s.totalBurned), circulating: wireAmount(s.circulating) })
export const encodeGrantRecord = (g: GrantRecord): CborVal => toCbor({ limits: wireLimits(g.limits), lineage: wireIds(g.lineage),
  revoker: fixedBytes(g.revoker), revoked: g.revoked, used: wireAmount(g.used), period: checkedUint(g.period), usedInPeriod: wireAmount(g.usedInPeriod) })
export const encodeAccountRecord = (a: AccountRecord): CborVal => toCbor({ balance: wireAmount(a.balance) })
export const encodeCapability = (c: Capability): CborVal => toCbor(wireCapability(c))
export const encodeVersionedObject = (o: VersionedObject): CborVal => toCbor({
  ...wireRef(o), domainId: o.domainId, ...wireContent(o),
  provenance: { originLogId: fixedBytes(o.provenance.originLogId), originDomainId: o.provenance.originDomainId,
    createdTxId: fixedBytes(o.provenance.createdTxId) },
})
export function encodeIntentBody(b: IntentBody): CborVal {
  const lim = b.declaredBounds
  return toCbor({
    logId: fixedBytes(b.logId), domainId: b.domainId, authorityCutMs: checkedUint(b.authorityCutMs),
    requiredSigners: wireIds(b.requiredSigners), consumedInputs: b.consumedInputs.map(wireRef),
    withdrawals: b.withdrawals.map(w => ({ principalId: fixedBytes(w.principalId), resourceId: fixedBytes(w.resourceId), amount: wireAmount(w.amount) })),
    readOnlyRefs: b.readOnlyRefs.map(r => r.kind === 'object' ? { kind: r.kind, objectRef: wireRef(r.objectRef) }
      : r.kind === 'statement' ? { kind: r.kind, digest: fixedBytes(r.digest) }
      : { kind: r.kind, importId: fixedBytes(r.importId), target: wireTarget(r.target) }),
    capabilityUses: b.capabilityUses.map(({ capRef, use }) => ({ capRef: wireRef(capRef), use: use.kind === 'spend'
      ? { kind: use.kind, inputIndex: checkIndex(use.inputIndex), resourceId: fixedBytes(use.resourceId) }
      : use.kind === 'withdraw' ? { kind: use.kind, withdrawalIndex: checkIndex(use.withdrawalIndex) }
      : { kind: use.kind, target: wireTarget(use.target), amount: wireAmount(use.amount) } })),
    revocations: wireIds(b.revocations), programs: b.programs, definitions: b.definitions.map(wireDescriptor),
    proposedOutputs: b.proposedOutputs.map(o => ({ ...wireContent(o),
      identity: o.identity.kind === 'successor' ? { kind: 'successor', inputIndex: checkIndex(o.identity.inputIndex) } : { kind: o.identity.kind },
      allocatedTo: o.allocatedTo === null ? null : checkIndex(o.allocatedTo) })),
    resourceDeltas: b.resourceDeltas.map(d => ({ entry: wireEntry(d.entry), direction: d.direction,
      authorizingCapRef: d.authorizingCapRef && wireRef(d.authorizingCapRef) })),
    redeemersByTarget: b.redeemersByTarget.map(r => ({ target: wireTarget(r.target), redeemer: r.redeemer, fuelLimit: checkedUint(r.fuelLimit) })),
    declaredBounds: { maxFuel: checkedUint(lim.maxFuel), maxOutputs: checkIndex(lim.maxOutputs, 65535),
      maxDatumBytes: checkIndex(lim.maxDatumBytes), validFromMs: wireTime(lim.validFromMs), validUntilMs: wireTime(lim.validUntilMs) },
    commandId: wireId(b.commandId),
  })
}
export const encodeTransitionIntent = (i: TransitionIntent): CborVal =>
  record({ body: encodeIntentBody(i.body), signatures: array(i.signatures.map(s => bytes(fixedBytes(s, 3309)))) })
export const encodeStatementCore = (s: StatementCore): CborVal => toCbor({ logId: fixedBytes(s.logId), domainId: s.domainId,
  authorityCutMs: checkedUint(s.authorityCutMs), typeId: fixedBytes(s.typeId), signers: wireIds(s.signers), payload: s.payload })
export const encodeSignedStatement = (s: SignedStatement): CborVal =>
  record({ core: encodeStatementCore(s.core), signatures: array(s.signatures.map(x => bytes(fixedBytes(x, 3309)))) })

export const OBJECT_PRINCIPAL = 'chronolog-ledger/object-principal/v1'
/**
 * The id under which a predicate-guarded object has accounts. Anyone can pay into them; only a
 * withdrawal its predicate accepts takes out of them, and the object need not be consumed. A successor
 * keeps the object's id and with it the accounts. The preimage is one CBOR map, not a prefixed one,
 * so a predicate can compute it (`principalOf` in the kit); it can never be a key's `principalId`.
 */
export const objectPrincipal = (objectId: Bytes32): Bytes32 => sha256(encodeLedgerCbor(record({ [OBJECT_PRINCIPAL]: bytes(fixedBytes(objectId)) })))

export const txId = (body: IntentBody) => prefixedHash('chronolog-ledger/tx/v2', encodeLedgerCbor(encodeIntentBody(body)))
/**
 * The transition without who signs it and what statements it relies on. Someone can therefore agree
 * to exactly this transition in a statement, before it is known who else will. A ledger accepts a
 * plan once, whoever signs it, so what was agreed to in this way happens at most once. Two equal
 * plans that are both meant differ by their `commandId`.
 */
export const planId = (body: IntentBody) => prefixedHash('chronolog-ledger/plan/v1',
  encodeLedgerCbor(encodeIntentBody({ ...body, requiredSigners: [], readOnlyRefs: body.readOnlyRefs.filter(r => r.kind !== 'statement') })))
export const statementType = (name: string) => prefixedHash('chronolog-ledger/statement-type/v1', encodeUtf8LenPrefixed(name))
export const statementDigest = (core: StatementCore) =>
  prefixedHash('chronolog-ledger/statement/v1', encodeLedgerCbor(encodeStatementCore(core)))
export function requestKey(b: IntentBody): Bytes32 | null {
  return b.commandId === null ? null : prefixedHash('chronolog-ledger/request/v1', fixedBytes(b.logId),
    encodeUtf8LenPrefixed(b.domainId), encodeLedgerCbor(array(b.requiredSigners.map(bytes))), fixedBytes(b.commandId))
}

const readRef = fields<ObjectRef>({ objectId: digest, version: u64 })
const readEntry: Reader<ResourceEntry> = v => v.tag === 'map' && v.entries.some(([k]) => k.tag === 'text' && k.value === 'units')
  ? fields<{ resourceId: Bytes32; units: Bytes32[] }>({ resourceId: digest, units: list(digest) })(v)
  : fields<{ resourceId: Bytes32; amount: U256 }>({ resourceId: digest, amount })(v)
const readOwnership = byKind<OwnershipGuard>({
  immutable: fields({ kind: oneOf('immutable') }),
  ownedByPrincipal: fields({ kind: oneOf('ownedByPrincipal'), principalId: digest }),
  ownedByPredicate: fields({ kind: oneOf('ownedByPredicate'), predicateRef: casRef, paramsDigest: digest, checkOnInit: flag }),
  sharedByPredicate: fields({ kind: oneOf('sharedByPredicate'), domainId: str, predicateRef: casRef, paramsDigest: digest }),
})
const readSpec = byKind<CapabilitySpec>({
  MintCap: fields({ kind: oneOf('MintCap'), resourceIds: list(digest) }),
  BurnCap: fields({ kind: oneOf('BurnCap'), resourceIds: list(digest) }),
  SpendCap: fields({ kind: oneOf('SpendCap'), grantor: digest, resourceIds: list(digest), allowedRecipients: nullable(list(digest)) }),
  ActCap: fields({ kind: oneOf('ActCap'), grantor: digest, scope: str, targetObjectId: nullable(digest), boundDigest: nullable(digest) }),
})
const readLimits = fields<CapabilityLimits>({ total: nullable(amount), perTx: nullable(amount),
  period: nullable(fields<{ lengthMs: U64; amount: U256 }>({ lengthMs: u64, amount })) })
const readCapability = fields<Capability>({
  spec: readSpec, limits: readLimits,
  temporalBound: fields<TemporalBound>({ validFromMs: nullable(u64), expiresAtMs: nullable(u64), expiresAtAuthorityCutMs: nullable(u64) }),
  minAuthorityCutMs: u64, delegationDepth: indexUpTo(MAX_DELEGATION_DEPTH), lineage: list(digest),
})
const content = { ownership: readOwnership, resources: list(readEntry), datum: canonical, capability: nullable(readCapability) }
const readTarget = fields<PredicateTarget>({ kind: oneOf('input', 'output', 'resourceDelta', 'withdrawal', 'grant', 'revocation'), index: u32 })
const readDescriptor = fields<ResourceDescriptor>({
  resourceId: digest, kind: oneOf('fungible', 'non-fungible'), originLogId: digest, originDomainId: str,
  issuerPrincipalId: digest, salt: digest, displayDecimals: u32, supplyPolicy: oneOf('fixed', 'capability-controlled', 'capped', 'predicate-controlled'),
  maxSupply: nullable(amount), policyPredicateRef: nullable(casRef), metadataDigest: digest,
})
const readBody = fields<IntentBody>({
  logId: digest, domainId: str, authorityCutMs: u64, commandId: nullable(digest),
  requiredSigners: list(digest), consumedInputs: list(readRef),
  withdrawals: list(fields<Withdrawal>({ principalId: digest, resourceId: digest, amount })),
  readOnlyRefs: list(byKind<ReadOnlyRef>({
    object: fields({ kind: oneOf('object'), objectRef: readRef }),
    import: fields({ kind: oneOf('import'), importId: digest, target: readTarget }),
    statement: fields({ kind: oneOf('statement'), digest }),
  })),
  capabilityUses: list(fields<CapabilityUse>({ capRef: readRef, use: byKind<CapabilityUse['use']>({
    spend: fields({ kind: oneOf('spend'), inputIndex: u32, resourceId: digest }),
    act: fields({ kind: oneOf('act'), target: readTarget, amount }),
    withdraw: fields({ kind: oneOf('withdraw'), withdrawalIndex: u32 }),
  }) })),
  revocations: list(digest), programs: list(canonical), definitions: list(readDescriptor),
  proposedOutputs: list(fields<ProposedObject>({ ...content, allocatedTo: nullable(u32), identity: byKind<ProposedIdentity>({
    fresh: fields({ kind: oneOf('fresh') }), successor: fields({ kind: oneOf('successor'), inputIndex: u32 }), account: fields({ kind: oneOf('account') }),
  }) })),
  resourceDeltas: list(fields<ResourceDelta>({ entry: readEntry, direction: oneOf('mint', 'burn'), authorizingCapRef: nullable(readRef) })),
  redeemersByTarget: list(fields<TargetedRedeemer>({ target: readTarget, redeemer: canonical, fuelLimit: u64 })),
  declaredBounds: fields<IntentBody['declaredBounds']>({
    maxFuel: u64, maxDatumBytes: u32, maxOutputs: indexUpTo(65535), validFromMs: nullable(u64), validUntilMs: nullable(u64),
  }),
})
type Encoded = CborVal | Uint8Array
export const decodeIntentBody = (v: Encoded) => readValue(v, readBody)
export const decodeTransitionIntent = (v: Encoded) =>
  readPart(v, fields<TransitionIntent>({ body: readBody, signatures: list(signature) }))
export const decodeVersionedObject = (v: Encoded) => readValue(v, fields<VersionedObject>({
  ...content, objectId: digest, version: u64, domainId: str,
  provenance: fields<VersionedObject['provenance']>({ originLogId: digest, originDomainId: str, createdTxId: digest }),
}))
export const decodeSignedStatement = (v: Encoded) => readPart(v, fields<SignedStatement>({
  core: fields<StatementCore>({ logId: digest, domainId: str, authorityCutMs: u64, typeId: digest, signers: list(digest), payload: canonical }),
  signatures: list(signature),
}))
export const decodeResourceDescriptor = (v: Encoded) => readValue(v, readDescriptor)
export const decodeSupplyRecord = (v: Encoded) => readValue(v, fields<SupplyRecord>({
  resourceId: digest, totalMinted: amount, totalBurned: amount, circulating: amount,
}))
export const decodeConsumedMarker = (v: Encoded) => readValue(v, fields<ConsumedMarker>({ txId: digest, factId: digest, authorTimeMs: u64, object: digest }))
export const decodeGrantRecord = (v: Encoded) => readValue(v, fields<GrantRecord>({ limits: readLimits, lineage: list(digest),
  revoker: digest, revoked: flag, used: amount, period: u64, usedInPeriod: amount }))
export const decodeAccountRecord = (v: Encoded) => readValue(v, fields<AccountRecord>({ balance: amount }))
export const decodeUnitMarker = (v: Encoded) => readValue(v, fields<UnitMarker>({ mintTxId: digest }))

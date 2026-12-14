import {
  addU256, agreementDigest, array, asRecord, compareBytes, decodeIntentBody, decodeLedgerCbor, encodeIntentBody,
  encodeLedgerCbor, equalBytes, freshObjectId, HostFaultError, principalId, requestKey, sha256, sigPayload, subU256,
  toCbor, toHex, txId, U64_MAX, u256ToBytes, utf8, verifyCertifiedExport,
  type Bytes32, type CasRef, type CborVal, type CertifiedExport, type ClosedAcceptancePolicy, type ExportEnvironment,
  type IntentBody, type ObjectRef, type OwnershipGuard, type PredicateTarget, type ProposedObject, type ResourceDescriptor,
  type ResourceEntry, type SignedBilateralAgreement, type SupplyRecord, type TransitionIntent, type VersionedObject,
} from '@chronolog-ledger/core'
import { decodeDatum, decodeVal, encodeTransitionContext, ExportView, MAX_DATUM_BYTES, MAX_TX_DELTAS, MAX_TX_EXPORTS, MAX_TX_INPUTS, MAX_TX_OUTPUTS, MAX_TX_REFS, MAX_TX_SIGNERS, ObjectView, OutputView, programRef, ResourceDeltaView, runProgram, type Program, type TransitionContext, type Val } from '@chronolog-ledger/crl-ref'
import { decodeEscrowDatum, decodeEscrowRedeemer, ESCROW_ERRORS, ESCROW_V1_REF, escrow_v1 } from './escrow.js'
import { LedgerState, type JsonValue } from './state.js'

/**
 * The ledger's transition kernel, run by the page-log reducer (`reducer.ts`) on every replica.
 * Chronolog orders facts, authenticates their authors, keeps heads, finality and checkpoints; this
 * decides one ledger transition against the ledger topic's state.
 */
const encode = (x: unknown) => encodeLedgerCbor(toCbor(x))
const same = (x: unknown, y: unknown) => equalBytes(encode(x), encode(y))
const hashText = (s: string) => sha256(utf8(s))
const contains = (list: readonly Uint8Array[], id: Uint8Array) => list.some(v => equalBytes(v, id))
export const consumedKey = (r: ObjectRef) => encode([r.objectId, r.version])
const refKey = (r: ObjectRef) => toHex(consumedKey(r))
const isEscrow = (g: OwnershipGuard) => (g.kind === 'sharedByPredicate' || g.kind === 'ownedByPredicate')
  && equalBytes(g.predicateRef[1], ESCROW_V1_REF[1])

/** Transition failures are returned as results. Invalid settlement envelopes throw this error. */
export class Rejection extends Error {
  constructor(readonly code: string) {
    super(code)
    this.name = 'Rejection'
  }
}
function requireRule(condition: unknown, code: string): asserts condition {
  if (!condition) throw new Rejection(code)
}
function guardCodec<T>(fn: () => T, code = 'codec:invalid_cbor'): T {
  try { return fn() } catch (error) {
    if (error instanceof RangeError || error instanceof TypeError) throw new Rejection(code)
    throw error
  }
}
function sum(a: bigint, b: bigint) {
  return guardCodec(() => addU256(a, b), 'conservation:u256_overflow')
}

/**
 * What the ledger's authority supplies a transition. On a page log it is the ledger binding's signed
 * config (`LedgerProgramConfig`): rebinding (a Chronolog authority act) is how it changes. Keys are
 * the transition's own: a principal id is the hash of its ML-DSA-65 key, so a key proves itself.
 */
export interface LedgerAuthority {
  authorityHeight: bigint
  keys: ReadonlyMap<string, Uint8Array>
  revokedPrincipals?: ReadonlySet<string>
  revokedCaps?: ReadonlySet<string>
  caps?: TransitionContext['caps']
}
export interface FactAttachments {
  agreements?: readonly SignedBilateralAgreement[]
  exports?: readonly CertifiedExport[]
}
/** Verify an ML-DSA-65 signature over the text `message` (lowercase hex of the signed digest). */
export type LedgerSignatureVerifier = (publicKey: Uint8Array, message: string, signature: Uint8Array) => boolean
export interface KernelConfig {
  wasmInterpreter?: {
    runProgram(p: Program, ctx: TransitionContext, redeemer: Uint8Array, limit: bigint): ReturnType<typeof runProgram>
  }
  verifySignature: LedgerSignatureVerifier
  programs?: ReadonlyMap<string, Program>
  maxDatumBytes?: number
  exportPolicy?: ClosedAcceptancePolicy
  exportVerifier?: Omit<Extract<ExportEnvironment, { closedEnvironment: true }>, 'targetLogId' | 'targetDomainId'>
}
export interface BatchContext extends KernelConfig, FactAttachments {
  /** The transition's height: accepted ledger transitions before it, plus one. */
  height: bigint
  batchIndex: number
  /** The fact's author time (Chronolog's effective time for the fact). */
  effectiveTimeMs: bigint
  factId: Bytes32
  authority: LedgerAuthority
  remainingStatementFuel: bigint
}

/**
 * The one place the ledger's signature preimage is defined. A required signer signs the UTF-8 bytes
 * of `signedMessage(sigPayload(logId, domainId, txId))`, and each agreement party the UTF-8 bytes of
 * `signedMessage(agreementDigest)`: the 64-character lowercase hex text of the 32-byte digest, with no
 * prefix (ML-DSA-65 under Chronolog's `chronolog/ML-DSA-65/v1` context, as `chronolog:crypto` verifies).
 * The digests themselves (sigPayload, agreementDigest) are unchanged; only the bytes signed over them
 * are their hex text instead of the raw 32 bytes. Lean and the golden vectors pin the digests, which
 * did not change; the Lean-parity fixtures sign raw digest bytes with a SHA-256 test double and verify
 * through `fromHex(message)`, stated where they do it.
 * TODO(upstream: chronolog:crypto verifyMLDSA65 over Uint8Array messages; QuickJS's dump turns a
 * Uint8Array into an object). Then sign the raw digest bytes again: a deliberate preimage change.
 */
export const signedMessage = (digest: Uint8Array) => toHex(digest)
/** Read a live object; a consuming read refuses one already consumed. */
export function readObject(state: LedgerState, ref: ObjectRef, consuming: boolean): VersionedObject {
  if (consuming && state.consumed.has(refKey(ref))) throw new Rejection('object:already_consumed')
  const o = state.objects.get(toHex(ref.objectId))
  requireRule(o && o.version === ref.version, 'object:not_found')
  return o
}

function profile(o: ProposedObject | VersionedObject, domain: string) {
  const cap = o.capability
  if (cap) {
    requireRule(cap.delegationDepth === 0 && String(cap.spec.kind) !== 'DelegateCap', 'capability:delegation_deferred')
    requireRule(['SpendCap', 'ReleaseCap', 'MintCap', 'BurnCap'].includes(cap.spec.kind), 'profile:unsupported_feature')
  }
  requireRule(o.resources.every(r => !('nonFungibleIds' in r)), 'resource:nft_deferred')
  requireRule(o.resources.length <= 16, 'bounds:exceeded')
  const g = o.ownership
  const allowed = {
    immutable: ['kind'], ownedByPrincipal: ['kind', 'principalId'],
    ownedByPredicate: ['kind', 'predicateRef', 'paramsDigest', 'checkOnInit'],
    sharedByPredicate: ['kind', 'domainId', 'predicateRef', 'paramsDigest'],
  }
  requireRule(!('predicateRef' in o) && Object.hasOwn(allowed, g.kind) &&
    same(Object.keys(g).sort(), [...allowed[g.kind]].sort()) &&
    (g.kind !== 'sharedByPredicate' || g.domainId === domain), 'profile:unsupported_feature')
}

function resolveDatum(value: CborVal, refs: readonly ObjectRef[]): CborVal {
  if (value.tag === 'array') return array(value.items.map(x => resolveDatum(x, refs)))
  if (value.tag !== 'map') return value
  const kind = value.entries.find(([k]) => k.tag === 'text' && k.value === 'kind')?.[1]
  if (kind?.tag === 'text' && kind.value === 'existing') {
    const ref = asRecord(asRecord(value).objectRef!)
    requireRule(value.entries.length === 2 && Object.keys(ref).length === 2 &&
      ref.objectId?.tag === 'bytes' && ref.objectId.value.length === 32 && ref.version?.tag === 'uint',
    'intent:malformed_inputs')
    return value
  }
  if (kind?.tag === 'text' && kind.value === 'outputOrdinal') {
    const index = asRecord(value).index
    requireRule(value.entries.length === 2 && index?.tag === 'uint' && index.value < BigInt(refs.length), 'intent:malformed_inputs')
    return toCbor({ kind: 'existing', objectRef: refs[Number(index.value)]! })
  }
  return { tag: 'map', entries: value.entries.map(([k, v]) => [resolveDatum(k, refs), resolveDatum(v, refs)]) }
}
export function materializeOutputs(body: IntentBody, id = txId(body)): VersionedObject[] {
  const used = new Set<number>()
  const refs = body.proposedOutputs.map(({ identity }, j): ObjectRef => {
    if (identity.kind === 'fresh') return { objectId: freshObjectId(id, j), version: 0n }
    const r = body.consumedInputs[identity.inputIndex]
    requireRule(identity.kind === 'successor' && r && !used.has(identity.inputIndex), 'intent:malformed_inputs')
    used.add(identity.inputIndex)
    requireRule(r.version < U64_MAX, 'object:version_overflow')
    return { objectId: r.objectId, version: r.version + 1n }
  })
  return body.proposedOutputs.map((o, j) => ({
    ...refs[j]!, domainId: body.domainId, ownership: o.ownership, resources: o.resources, capability: o.capability,
    datum: encodeLedgerCbor(resolveDatum(decodeLedgerCbor(o.datum), refs)),
    provenance: { originLogId: body.logId, originDomainId: body.domainId, createdTxId: id },
  }))
}

function syntax(state: LedgerState, intent: TransitionIntent, ctx: BatchContext) {
  const b = intent.body
  const id = guardCodec(() => {
    for (const out of b.proposedOutputs) decodeLedgerCbor(out.datum)
    for (const r of b.redeemersByTarget) decodeLedgerCbor(r.redeemer)
    return txId(b)
  })
  for (const out of b.proposedOutputs) profile(out, b.domainId)
  for (const d of b.resourceDeltas) {
    requireRule(!('nonFungibleIds' in d), 'resource:nft_deferred')
    requireRule(d.direction === 'mint' || d.direction === 'burn', 'profile:unsupported_feature')
  }
  guardCodec(() => decodeIntentBody(encodeIntentBody(b)), 'profile:unsupported_feature')
  requireRule(equalBytes(b.logId, state.logId) && b.domainId === state.domainId, 'intent:wrong_domain')
  const limits = b.declaredBounds
  requireRule((limits.validFromHeight === null || ctx.height >= limits.validFromHeight) &&
    (limits.validUntilHeight === null || ctx.height <= limits.validUntilHeight), 'bounds:invalid_window')
  const datumLimit = Math.min(limits.maxDatumBytes, ctx.maxDatumBytes ?? MAX_DATUM_BYTES, MAX_DATUM_BYTES)
  requireRule(b.consumedInputs.length <= MAX_TX_INPUTS && b.readOnlyRefs.length <= MAX_TX_REFS &&
    b.proposedOutputs.length <= Math.min(MAX_TX_OUTPUTS, limits.maxOutputs) && b.resourceDeltas.length <= MAX_TX_DELTAS &&
    b.requiredSigners.length <= MAX_TX_SIGNERS && b.readOnlyRefs.filter(r => r.kind === 'certified-export').length <= MAX_TX_EXPORTS &&
    b.proposedOutputs.every(o => o.datum.length <= datumLimit) &&
    b.redeemersByTarget.reduce((n, r) => n + r.fuelLimit, 0n) <= limits.maxFuel &&
    limits.maxFuel <= ctx.remainingStatementFuel, 'bounds:exceeded')
  requireRule(b.requiredSigners.every((x, i, a) => !i || compareBytes(a[i-1]!, x) < 0) &&
    b.consumedInputs.every((x, i, a) => !i || compareBytes(a[i-1]!.objectId, x.objectId) < 0 ||
      (equalBytes(a[i-1]!.objectId, x.objectId) && a[i-1]!.version < x.version)) &&
    b.requiredSigners.length === intent.signatures.length, 'intent:malformed_inputs')
  const outputs = guardCodec(() => materializeOutputs(b, id), 'intent:malformed_inputs')
  requireRule(outputs.every(o => o.datum.length <= datumLimit), 'bounds:exceeded')
  const key = requestKey(b)
  if (key) {
    const receipt = state.requests[toHex(key)]
    if (receipt) throw new Rejection(receipt.txId === toHex(id) ? 'intent:duplicate_already_committed' : 'intent:command_id_conflict')
  }
  return { id, outputs, key }
}

function resolveKey(id: Bytes32, a: LedgerAuthority) {
  const key = a.keys.get(toHex(id))
  requireRule(key && key.length === 1952 && equalBytes(principalId(key), id), 'auth:unknown_principal')
  requireRule(!a.revokedPrincipals?.has(toHex(id)), 'auth:revoked')
  return key
}
function authenticate(intent: TransitionIntent, id: Bytes32, ctx: BatchContext) {
  const { body: b, signatures } = intent
  requireRule(ctx.authority.authorityHeight === b.authorityHeight, 'auth:authority_height_mismatch')
  const payload = signedMessage(sigPayload(b.logId, b.domainId, id))
  const verify = ctx.verifySignature
  const keys = b.requiredSigners.map(x => resolveKey(x, ctx.authority))
  for (const [i, key] of keys.entries()) {
    const sig = signatures[i]!
    requireRule(sig.length === 3309 && verify(key, payload, sig), 'auth:invalid_signature')
  }
  requireRule((ctx.agreements?.length ?? 0) <= MAX_TX_REFS, 'bounds:exceeded')
  for (const a of ctx.agreements ?? []) {
    const core = a.core
    requireRule(core.authorityHeight === b.authorityHeight && equalBytes(core.targetLogId, b.logId) &&
      core.targetDomainId === b.domainId && equalBytes(guardCodec(() => agreementDigest(core)), a.agreementDigest) &&
      a.buyerSig.length === 3309 && a.sellerSig.length === 3309 &&
      verify(resolveKey(core.buyer, ctx.authority), signedMessage(a.agreementDigest), a.buyerSig) &&
      verify(resolveKey(core.seller, ctx.authority), signedMessage(a.agreementDigest), a.sellerSig), 'escrow:agreement_unverified')
  }
}

function readReferences(state: LedgerState, b: IntentBody, ctx: BatchContext) {
  const refs: VersionedObject[] = [], exports: CertifiedExport[] = []
  for (const r of b.readOnlyRefs) {
    if (r.kind === 'object') {
      requireRule(!b.consumedInputs.some(i => same(i, r.objectRef)), 'intent:malformed_inputs')
      refs.push(readObject(state, r.objectRef, false))
    } else {
      const obj = ctx.exports?.find(x => equalBytes(x.exportId, r.certifiedExportId))
      requireRule(obj && ctx.exportPolicy && ctx.exportVerifier, 'export:invalid_ref')
      if (obj.core.singleUse) {
        requireRule(!state.consumedExports.has(toHex(obj.exportId)), 'export:already_consumed')
        requireRule(!exports.some(x => equalBytes(x.exportId, obj.exportId)), 'export:duplicate_in_tx')
      }
      const result = verifyCertifiedExport(obj, ctx.exportPolicy, {
        ...ctx.exportVerifier, closedEnvironment: true, targetLogId: state.logId, targetDomainId: state.domainId,
        policyContext: { ...ctx.exportVerifier.policyContext, committedHeight: ctx.height, committedTimeMs: ctx.effectiveTimeMs },
      })
      if (!result.ok) throw new Rejection(result.code)
      exports.push(obj)
    }
  }
  return { refs, exports }
}

function authorize(b: IntentBody, inputs: VersionedObject[], refs: VersionedObject[], ctx: BatchContext) {
  const uses = new Map<string, bigint>()
  const activeCaps = [...(ctx.authority.caps ?? [])]
  const caps = [...inputs, ...refs].filter(o => o.capability !== null)
  const held = (o: VersionedObject) => o.ownership.kind === 'ownedByPrincipal' &&
    contains(b.requiredSigners, o.ownership.principalId)
  function exercise(o: VersionedObject, amount: bigint) {
    const c = o.capability!, t = c.temporalBound, a = c.revocationAnchor
    requireRule(held(o), 'capability:scope_violation')
    requireRule((t.validFromHeight === null || ctx.height >= t.validFromHeight) &&
      (t.expiresAtHeight === null || ctx.height <= t.expiresAtHeight) &&
      (t.expiresAtAuthorityHeight === null || b.authorityHeight <= t.expiresAtAuthorityHeight), 'capability:expired')
    requireRule(equalBytes(a.authorityLogId, b.logId) && b.authorityHeight >= a.minAuthorityHeight, 'capability:stale_authority')
    requireRule(!ctx.authority.revokedCaps?.has(toHex(a.revocationKey)), 'capability:revoked')
    const key = toHex(c.capId), used = sum(uses.get(key) ?? 0n, amount)
    uses.set(key, used)
    if (c.quantitativeCap) {
      requireRule(inputs.includes(o), 'capability:missing_consumed_cap')
      requireRule(used <= c.quantitativeCap.maxPerTx && used <= c.quantitativeCap.remaining, 'capability:quantitative_exceeded')
    }
  }
  for (const input of inputs) {
    const owner = input.ownership
    if (owner.kind !== 'ownedByPrincipal' || held(input)) continue
    requireRule(input.resources.length > 0 && !input.capability, 'auth:missing_owner_signature')
    for (const resource of input.resources) {
      const cap = caps.find(o => {
        const s = o.capability!.spec
        if (!held(o) || s.kind !== 'SpendCap' || !equalBytes(s.grantorPrincipalId, owner.principalId) ||
            !contains(s.resourceIds, resource.resourceId)) return false
        const allowed = s.allowedRecipients
        return !allowed || (!b.resourceDeltas.some(d => equalBytes(d.resourceId, resource.resourceId)) &&
          b.proposedOutputs.every(out => !out.resources.some(r => equalBytes(r.resourceId, resource.resourceId)) ||
            (out.ownership.kind === 'ownedByPrincipal' && contains(allowed, out.ownership.principalId))))
      })
      requireRule(cap, 'auth:missing_owner_signature')
      exercise(cap, resource.fungibleAmount)
    }
  }
  for (const d of b.resourceDeltas) {
    const cap = caps.find(o => refKey(o) === refKey(d.authorizingCapRef))
    const spec = cap?.capability?.spec
    requireRule(cap && spec && spec.kind === (d.direction === 'mint' ? 'MintCap' : 'BurnCap') &&
      'resourceIds' in spec && contains(spec.resourceIds, d.resourceId), 'capability:scope_violation')
    exercise(cap, d.fungibleAmount)
  }
  // A scoped ReleaseCap can establish the arbiter capability for this invocation.
  // It cannot supply the arbiter's signature or the bilateral agreement.
  const escrow = inputs[0]
  if (inputs.length === 1 && escrow && isEscrow(escrow.ownership)) {
    const r = b.redeemersByTarget.find(x => x.target.kind === 'input' && x.target.index === 0)
    if (r && guardCodec(() => decodeEscrowRedeemer(r.redeemer), 'predicate:bad_redeemer').kind === 'Release') {
      const d = guardCodec(() => decodeEscrowDatum(escrow.datum), 'predicate:bad_datum')
      const arbiter = d.arbiter, tag = utf8('scope:arbiter')
      if (arbiter && contains(b.requiredSigners, arbiter) && !contains(b.requiredSigners, d.buyer) &&
          !activeCaps.some(([p, t]) => equalBytes(p, arbiter) && equalBytes(t, tag))) {
        const grant = caps.find(o => {
          const s = o.capability!.spec
          return s.kind === 'ReleaseCap' && o.ownership.kind === 'ownedByPrincipal' &&
            equalBytes(o.ownership.principalId, arbiter) &&
            (s.targetObjectId === null || equalBytes(s.targetObjectId, escrow.objectId)) &&
            (s.boundAgreementDigest === null || equalBytes(s.boundAgreementDigest, d.agreementDigest))
        })
        if (grant) {
          exercise(grant, d.amount)
          activeCaps.push([arbiter, tag])
        }
      }
    }
  }
  return { uses, activeCaps }
}

function checkEntries(entries: ResourceEntry[], definitions: { has(key: string): boolean }) {
  let prev: Uint8Array | undefined
  for (const r of entries) {
    requireRule(r.fungibleAmount > 0n, 'conservation:zero_dust')
    if (prev) {
      const cmp = compareBytes(prev, r.resourceId)
      requireRule(cmp !== 0, 'conservation:duplicate_resource')
      requireRule(cmp < 0, 'conservation:unsorted_resources')
    }
    requireRule(definitions.has(toHex(r.resourceId)), 'conservation:unknown_resource')
    prev = r.resourceId
  }
}

/** Stage 4 is independent of every predicate. Returns only the changed supply records. */
export function checkConservation(state: LedgerState, b: IntentBody, inputs: readonly VersionedObject[],
  usage: ReadonlyMap<string, bigint> = new Map()): Map<string, SupplyRecord> {
  const lhs = new Map<string, bigint>(), rhs = new Map<string, bigint>()
  const changes = new Map<string, SupplyRecord>()
  function add(totals: Map<string, bigint>, r: ResourceEntry) {
    const key = toHex(r.resourceId)
    totals.set(key, sum(totals.get(key) ?? 0n, r.fungibleAmount))
  }
  for (const o of [...inputs, ...b.proposedOutputs]) checkEntries(o.resources, state.definitions)
  for (const o of inputs) for (const r of o.resources) add(lhs, r)
  for (const o of b.proposedOutputs) for (const r of o.resources) add(rhs, r)
  for (const d of b.resourceDeltas) {
    checkEntries([d], state.definitions)
    const key = toHex(d.resourceId)
    const def = state.definitions.get(key)!
    requireRule(def.supplyPolicy !== 'fixed-genesis', 'conservation:cap_exceeded')
    const s = changes.get(key) ?? state.supply.get(key)!
    if (d.direction === 'mint') {
      s.totalMinted = sum(s.totalMinted, d.fungibleAmount)
      add(lhs, d)
    } else {
      s.totalBurned = sum(s.totalBurned, d.fungibleAmount)
      add(rhs, d)
    }
    changes.set(key, s)
  }
  for (const [key, s] of changes) {
    requireRule(s.totalMinted >= s.totalBurned, 'conservation:fungible_mismatch')
    s.circulating = subU256(s.totalMinted, s.totalBurned)
    const max = state.definitions.get(key)!.maxSupply
    requireRule(max === null || s.circulating <= max, 'conservation:cap_exceeded')
  }
  for (const key of new Set([...lhs.keys(), ...rhs.keys()])) {
    requireRule(lhs.get(key) === rhs.get(key), 'conservation:fungible_mismatch')
  }
  for (const o of b.proposedOutputs) {
    const c = o.capability
    if (!c) continue
    const parent = o.identity.kind === 'successor' && inputs[o.identity.inputIndex]?.capability
    const mismatch = 'conservation:capability_mismatch'
    requireRule(parent && equalBytes(parent.capId, c.capId) && same(parent.spec, c.spec) &&
      same(parent.temporalBound, c.temporalBound) && same(parent.revocationAnchor, c.revocationAnchor), mismatch)
    const q = c.quantitativeCap, old = parent.quantitativeCap
    if (old) {
      const used = usage.get(toHex(parent.capId)) ?? 0n
      requireRule(q && q.remaining > 0n && q.maxPerTx <= old.maxPerTx && sum(q.remaining, used) <= old.remaining, mismatch)
    } else requireRule(q === null, mismatch)
  }
  return changes
}

export interface RequiredPredicate { target: PredicateTarget; predicateRef: CasRef }
export function requiredPredicates(state: LedgerState, b: IntentBody, inputs: VersionedObject[]): RequiredPredicate[] {
  const list: RequiredPredicate[] = []
  inputs.forEach(({ ownership: g }, index) => {
    if (g.kind === 'ownedByPredicate' || g.kind === 'sharedByPredicate')
      list.push({ target: { kind: 'input', index }, predicateRef: g.predicateRef })
  })
  b.proposedOutputs.forEach(({ ownership: g }, index) => {
    if (g.kind === 'sharedByPredicate' || (g.kind === 'ownedByPredicate' && g.checkOnInit))
      list.push({ target: { kind: 'output', index }, predicateRef: g.predicateRef })
  })
  b.resourceDeltas.forEach((d, index) => {
    const ref = state.definitions.get(toHex(d.resourceId))?.policyPredicateRef
    if (ref) list.push({ target: { kind: 'resourceDelta', index }, predicateRef: ref })
  })
  return list
}

const unit = { _unit: true }
function ownershipView(g: OwnershipGuard) {
  switch (g.kind) {
    case 'immutable': return ['Immutable', unit]
    case 'ownedByPrincipal': return ['OwnedByPrincipal', g.principalId]
    case 'sharedByPredicate': return ['SharedByPredicate', {
      domainIdHash: hashText(g.domainId), paramsDigest: g.paramsDigest, predicateRef: g.predicateRef[1],
    }]
    case 'ownedByPredicate': return ['OwnedByPredicate', {
      checkOnInit: g.checkOnInit, paramsDigest: g.paramsDigest, predicateRef: g.predicateRef[1],
    }]
  }
}
function objectView(o: VersionedObject, output?: ProposedObject, datum = o.datum): Val {
  const common = {
    datumBytes: datum, datumHash: sha256(datum), hasCapability: o.capability !== null,
    objectId: o.objectId, ownership: ownershipView(o.ownership), version: o.version,
    resources: o.resources.map(r => ({ amount: u256ToBytes(r.fungibleAmount), resourceId: r.resourceId })),
  }
  if (output) return decodeVal(OutputView, toCbor({ ...common, identity: output.identity.kind === 'fresh'
    ? ['Fresh', unit] : ['Successor', output.identity.inputIndex] }))
  return decodeVal(ObjectView, toCbor({ ...common, provenance: {
    originLogId: o.provenance.originLogId, createdTxId: o.provenance.createdTxId,
    originDomainIdHash: hashText(o.provenance.originDomainId),
  } }))
}

/** Only verified dual signatures can introduce the two true flags into the CRL view. */
function agreementView(a: SignedBilateralAgreement): Val {
  const c = a.core
  const datum = encode({
    agreementDigest: a.agreementDigest, buyer: c.buyer, seller: c.seller, arbiter: c.arbiter && [1, c.arbiter],
    amount: u256ToBytes(c.amount), resourceId: c.resourceId, deadlineMs: c.deadlineMs, domainIdHash: hashText(c.targetDomainId),
    logId: c.targetLogId, signedByBuyer: true, signedBySeller: true,
  })
  return objectView({
    objectId: a.agreementDigest, version: 0n, domainId: c.targetDomainId, ownership: { kind: 'immutable' },
    resources: [], datum, capability: null,
    provenance: { createdTxId: a.agreementDigest, originDomainId: c.targetDomainId, originLogId: c.targetLogId },
  })
}

/** Construct a CRL view after authenticating the supplied inputs and agreements. */
export function predicateContext(b: IntentBody, ctx: BatchContext, id: Bytes32, inputs: VersionedObject[],
    outputs: VersionedObject[], refs: VersionedObject[], exports: CertifiedExport[], target: PredicateTarget,
    p: Program, redeemer: Uint8Array, escrow: boolean): TransitionContext {
  const datum = target.kind === 'input' ? inputs[target.index]!.datum :
    target.kind === 'output' ? outputs[target.index]!.datum : encode(unit)
  const targetDatumVal = decodeDatum(p.datumTy, datum)
  requireRule(targetDatumVal, 'predicate:bad_datum')
  const redeemerVal = decodeDatum(p.redeemerTy, redeemer)
  requireRule(redeemerVal, 'predicate:bad_redeemer')
  // An arbitrary immutable datum cannot assert its own signature verification.
  const refInputs = escrow ? (ctx.agreements ?? []).map(agreementView) : refs.map(o => objectView(o))
  return {
    target: { tag: target.kind === 'output' ? 'outputInit' : target.kind, idx: BigInt(target.index) },
    targetDatumVal, redeemerVal, txId: id, logId: b.logId, domainIdHash: hashText(b.domainId),
    authorityHeight: b.authorityHeight, effectiveTimeMs: ctx.effectiveTimeMs, caps: ctx.authority.caps ?? [],
    inputs: inputs.map(o => objectView(o)), outputs: outputs.map((o, i) => objectView(o, b.proposedOutputs[i]!)),
    refInputs, signers: b.requiredSigners,
    resourceDeltas: b.resourceDeltas.map(d => decodeVal(ResourceDeltaView, toCbor({
      amount: u256ToBytes(d.fungibleAmount), resourceId: d.resourceId, authorizingCapObjectId: d.authorizingCapRef.objectId,
      direction: [d.direction === 'mint' ? 'Mint' : 'Burn', unit],
    }))),
    certifiedExports: exports.map(x => {
      const f = x.claimBundle.coverage
      requireRule(f.kind === 'settlement-batch', 'export:invalid_ref')
      return decodeVal(ExportView, toCbor({ certifiedHeight: f.height, claimTypeHash: hashText(x.core.claimType),
        exportId: x.exportId, payloadDigest: x.core.payloadDigest, sourceDomainIdHash: hashText(x.core.sourceDomainId),
        sourceLogId: x.core.sourceLogId }))
    }),
  }
}
/**
 * An effect intention a transition writes: `slot` names it within the request (Chronolog derives the
 * effect id from the request identity and the slot, `ctx.effectId`), so a retried request names the
 * same effect. Payload values are JSON (hex digests, decimal amounts).
 */
export interface EffectIntent { slot: string; topic: string; payload: JsonValue }
function payoutEffect(escrow: VersionedObject, payout: VersionedObject, id: Bytes32, release: boolean): EffectIntent {
  const d = decodeEscrowDatum(escrow.datum)
  const beneficiary = release ? d.seller : d.buyer
  requireRule(payout.ownership.kind === 'ownedByPrincipal' && equalBytes(payout.ownership.principalId, beneficiary) &&
    payout.capability === null, 'escrow:encumbered_payout_rejected')
  requireRule(payout.resources.length === 1 && equalBytes(payout.resources[0]!.resourceId, d.resourceId) &&
    payout.resources[0]!.fungibleAmount === d.amount, 'escrow:exact_payout_mismatch')
  const kind = release ? 'escrow.released' : 'escrow.refunded'
  return { slot: 'escrow:' + toHex(escrow.objectId) + ':' + escrow.version, topic: kind, payload: {
    kind, txId: toHex(id), escrowObjectId: toHex(escrow.objectId), agreementDigest: toHex(d.agreementDigest),
    beneficiary: toHex(beneficiary), resourceId: toHex(d.resourceId), amount: d.amount.toString(),
  } }
}

export type TransitionResult =
  | { ok: false; code: string; stage: number; state: LedgerState; fuelUsed: bigint }
  | { ok: true; state: LedgerState; txId: Bytes32; outputs: VersionedObject[]; effects: EffectIntent[]; fuelUsed: bigint }

/** Pure six-stage transition. Infrastructure exceptions always escape the rejection path. */
export function executeTransition(state: LedgerState, intent: TransitionIntent, ctx: BatchContext): TransitionResult {
  let stage = 1, fuelUsed = 0n
  try {
    const b = intent.body
    const { id, outputs, key } = syntax(state, intent, ctx)
    stage = 2
    authenticate(intent, id, ctx)
    stage = 3
    const inputs = b.consumedInputs.map(r => readObject(state, r, true))
    const { refs, exports } = readReferences(state, b, ctx)
    for (const o of inputs) requireRule(o.ownership.kind !== 'immutable', 'object:immutable_consumed')
    for (const o of outputs) {
      requireRule(o.ownership.kind !== 'immutable' || o.version === 0n, 'object:invalid_version')
      requireRule(!state.consumed.has(refKey(o)) && (o.version !== 0n || !state.objects.has(toHex(o.objectId))), 'object:already_exists')
    }
    const { uses, activeCaps } = authorize(b, inputs, refs, ctx)
    const required = requiredPredicates(state, b, inputs)
    stage = 4
    const supply = checkConservation(state, b, inputs, uses)
    stage = 5
    // A locked payout must not cause an unrelated output-init invocation to mask GV-12.
    if (inputs.some(o => isEscrow(o.ownership))) {
      requireRule(inputs.length === 1 && outputs.length === 1 && !b.resourceDeltas.length, 'escrow:restricted_shape_violation')
      requireRule(outputs[0]!.ownership.kind === 'ownedByPrincipal' && !outputs[0]!.capability, 'escrow:encumbered_payout_rejected')
    }
    for (const out of outputs) {
      requireRule(!isEscrow(out.ownership) || out.ownership.kind === 'sharedByPredicate', 'escrow:invalid_escrow_output')
    }
    const redeemers = b.redeemersByTarget
    const targetKeys = new Set(redeemers.map(r => r.target.kind + '/' + r.target.index))
    requireRule(targetKeys.size === redeemers.length, 'predicate:duplicate_redeemer')
    requireRule(redeemers.length >= required.length, 'predicate:missing_redeemer')
    requireRule(redeemers.length === required.length, 'predicate:unexpected_redeemer')
    const effects: EffectIntent[] = []
    for (const [i, { predicateRef, target }] of required.entries()) {
      const r = redeemers[i]!
      requireRule(same(r.target, target), 'predicate:unexpected_redeemer')
      const digest = predicateRef[1], hash = toHex(digest)
      const escrow = equalBytes(digest, ESCROW_V1_REF[1])
      const program = escrow ? escrow_v1 : ctx.programs?.get(hash)
      // The fact carries every program its predicates name; a missing one is the fact's fault.
      requireRule(program, 'predicate:missing_program')
      if (!equalBytes(programRef(program)[1], digest)) throw new HostFaultError('program digest mismatch')
      const invocation = { ...ctx, authority: { ...ctx.authority, caps: activeCaps } }
      const view = guardCodec(() => predicateContext(b, invocation, id, inputs, outputs, refs, exports, target, program, r.redeemer, escrow),
        'bounds:exceeded')
      const { result, steps } = guardCodec(() => {
        if (!ctx.wasmInterpreter) return runProgram(program, view, r.fuelLimit)
        encodeTransitionContext(view)
        return ctx.wasmInterpreter.runProgram(program, view, r.redeemer, r.fuelLimit)
      }, 'bounds:exceeded')
      fuelUsed += steps
      requireRule(result.tag !== 'fuelExhausted', 'predicate:fuel_exhausted')
      if (result.tag !== 'done') throw new HostFaultError('invalid CRL result')
      if (result.outcome.tag === 'reject') {
        const code = result.outcome.code
        throw new Rejection((escrow && ESCROW_ERRORS[code]) || 'predicate:rejected(' + code + ')')
      }
      if (escrow && target.kind === 'input') {
        const action = decodeEscrowRedeemer(r.redeemer)
        effects.push(payoutEffect(inputs[target.index]!, outputs[0]!, id, action.kind === 'Release'))
      }
    }

    stage = 6
    const next = state.fork()
    for (const o of inputs) {
      next.objects.delete(toHex(o.objectId))
      next.consumed.set(refKey(o), { txId: id, factId: ctx.factId, settledHeight: ctx.height, batchIndex: ctx.batchIndex })
    }
    for (const o of outputs) next.objects.set(toHex(o.objectId), structuredClone(o))
    for (const [k, s] of supply) next.supply.set(k, s)
    for (const x of exports) if (x.core.singleUse) {
      next.consumedExports.set(toHex(x.exportId), { consumedTxId: id, settledHeight: ctx.height,
        sourceLogId: x.core.sourceLogId, sourceDomainId: x.core.sourceDomainId })
    }
    if (key) {
      const receipt = { txId: toHex(id), outcomeDigest: toHex(sha256(encode(['accepted', id]))) }
      next.requests[toHex(key)] = receipt
      next.receipts[toHex(id)] = receipt
    }
    next.height = Number(ctx.height)
    return { ok: true, state: next, txId: id, outputs, effects, fuelUsed }
  } catch (error) {
    if (!(error instanceof Rejection)) throw error
    return { ok: false, state, code: error.message, stage, fuelUsed }
  }
}


import {
  addU256, agreementDigest, array, asRecord, CasBackedTable, checkedUint, compareBytes,
  decodeIntentBody, decodeLedgerCbor, decodeVersionedObject, domainStateRoot, effectId, effectPayloadDigest,
  encodeCheckpointHeaderV3, encodeIntentBody, encodeLedgerCbor, encodeOutboxRecord,
  encodeVersionedObject, equalBytes, fixedBytes, FoldInterruptedError,
  freshObjectId, fromHex, HostFaultError, inputFrontierHash, ledgerTopicDigest, principalId, record,
  requestKey, resourceId, sha256, sigPayload, StateTable, subU256, tableRoot, toCbor, toHex,
  txId, U64_MAX, u256ToBytes, utf8, verifyCertifiedExport, verifyInputQC, verifyMLDSA65Sync,
  type BatchInterruptionCursor, type Bytes32, type CasRef, type CborVal,
  type CertifiedExport, type CheckpointHeaderV3, type ClosedAcceptancePolicy, type CommitteeConfig,
  type ConsumedMarker, type DomainHeader, type ExecutionFrontier, type ExportEnvironment,
  type ExportCommitmentOpening, type IntentBody, type LedgerTopicState, type ObjectRef, type OutboxRecord,
  type OwnershipGuard, type PredicateTarget, type ProposedObject, type ReplayResult, type ResourceDescriptor,
  type ResourceEntry, type SettlementBatchInput, type SignatureVerifier, type SignedBilateralAgreement,
  type SupplyRecord, type TransitionIntent, type VerifiedAuthorityCut, type VerifiedDomainInput, type VerifiedFact,
  type VerifiedSettlementBatch, type VersionedObject,
} from '../../core/src/index.js'
import {
  ExportView, MAX_DATUM_BYTES, MAX_TX_DELTAS, MAX_TX_EXPORTS, MAX_TX_INPUTS, MAX_TX_OUTPUTS,
  MAX_TX_REFS, MAX_TX_SIGNERS, ObjectView, OutputView, programRef, ResourceDeltaView, type Program,
} from './ast.js'
import { decodeDatum, decodeVal, encodeTransitionContext, runProgram, type TransitionContext, type Val } from './eval.js'
import {
  decodeEscrowDatum, decodeEscrowRedeemer, ESCROW_ERRORS, ESCROW_V1_REF, escrow_v1,
} from './escrow.js'

const encode = (x: unknown) => encodeLedgerCbor(toCbor(x))
const same = (x: unknown, y: unknown) => equalBytes(encode(x), encode(y))
const hashText = (s: string) => sha256(utf8(s))
const contains = (list: readonly Uint8Array[], id: Uint8Array) => list.some(v => equalBytes(v, id))
export const consumedKey = (r: ObjectRef) => encode([r.objectId, r.version])
const refKey = (r: ObjectRef) => toHex(consumedKey(r))
const objectBytes = (o: VersionedObject) => encodeLedgerCbor(encodeVersionedObject(o))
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

/** Supplied by a verified authority-domain reader, indexed by historical height. */
export interface AuthoritySnapshot extends VerifiedAuthorityCut {
  keys: ReadonlyMap<string, Uint8Array>
  revokedPrincipals?: ReadonlySet<string>
  revokedCaps?: ReadonlySet<string>
  caps?: TransitionContext['caps']
}
export interface FactAttachments {
  agreements?: readonly SignedBilateralAgreement[]
  exports?: readonly CertifiedExport[]
}
export interface KernelConfig {
  wasmInterpreter?: {
    runProgram(p: Program, ctx: TransitionContext, redeemer: Uint8Array, limit: bigint): ReturnType<typeof runProgram>
  }
  verifySignature?: SignatureVerifier
  programs?: ReadonlyMap<string, Program>
  maxDatumBytes?: number
  exportPolicy?: ClosedAcceptancePolicy
  exportVerifier?: Omit<Extract<ExportEnvironment, { closedEnvironment: true }>, 'targetLogId' | 'targetDomainId'>
}
export interface BatchContext extends KernelConfig, FactAttachments {
  height: bigint
  batchIndex: number
  effectiveTimeMs: bigint
  factId: Bytes32
  principalId?: Bytes32
  authorityCut: VerifiedAuthorityCut
  authority: AuthoritySnapshot
  remainingStatementFuel: bigint
  orderingMode: 'settled-sequence' | 'authored-crdt'
}
export interface Genesis {
  logId: Bytes32
  domainId: string
  paramsRoot?: Bytes32 | null
  objects?: readonly VersionedObject[]
  resources?: readonly ResourceDescriptor[]
}
interface Receipt { txId: Bytes32; outcomeDigest: Bytes32 }
interface ExportMarker { consumedTxId: Bytes32; settledHeight: bigint; sourceLogId: Bytes32; sourceDomainId: string }
function makeTable<T>(domain: string, data: ReadonlyMap<string, T>, pack: (x: T) => Uint8Array = encode) {
  const table = new StateTable(domain)
  for (const [k, v] of data) table.set(fromHex(k), pack(v))
  return table
}
function supplyBytes(r: SupplyRecord) {
  return encode({ resourceId: r.resourceId, totalMinted: u256ToBytes(r.totalMinted), totalBurned: u256ToBytes(r.totalBurned),
    circulating: u256ToBytes(r.circulating) })
}
function descriptorBytes(d: ResourceDescriptor) {
  return encode({ ...d, maxSupply: d.maxSupply === null ? null : u256ToBytes(d.maxSupply) })
}
export function headsRoot(topic: Bytes32 | null, author: Bytes32 | null) {
  return topic === null && author === null ? null : sha256(encode([topic, author]))
}

/** Persistent-by-convention state. Execution forks before writing any table. */
export class LedgerState {
  readonly logId: Bytes32
  readonly domainId: string
  readonly paramsRoot: Bytes32 | null
  objects = new Map<string, VersionedObject>()
  consumed = new Map<string, ConsumedMarker>()
  definitions = new Map<string, ResourceDescriptor>()
  supply = new Map<string, SupplyRecord>()
  outbox = new Map<string, OutboxRecord>()
  requests = new Map<string, Receipt>()
  receipts = new Map<string, Receipt>()
  consumedExports = new Map<string, ExportMarker>()
  authorHeads = new Map<string, [Bytes32, bigint]>()
  lastFactId: Bytes32 | null = null
  readonly cas: CasBackedTable

  constructor(genesis: Genesis, cas = new CasBackedTable()) {
    this.logId = new Uint8Array(fixedBytes(genesis.logId))
    this.domainId = genesis.domainId
    this.paramsRoot = genesis.paramsRoot ? new Uint8Array(fixedBytes(genesis.paramsRoot)) : null
    this.cas = cas
    for (const d of genesis.resources ?? []) {
      requireRule(d.kind === 'fungible', 'resource:nft_deferred')
      const id = toHex(d.resourceId)
      requireRule(!this.definitions.has(id) && equalBytes(d.resourceId,
        resourceId(d.originLogId, d.originDomainId, d.issuerPrincipalId, d.salt)), 'resource:invalid_descriptor')
      requireRule((d.maxSupply !== null) === (d.supplyPolicy === 'capped'), 'resource:invalid_descriptor')
      this.definitions.set(id, structuredClone(d))
      this.supply.set(id, { resourceId: new Uint8Array(d.resourceId), totalMinted: 0n, totalBurned: 0n, circulating: 0n })
    }
    const caps = new Set<string>()
    for (const o of genesis.objects ?? []) {
      const key = toHex(fixedBytes(o.objectId))
      requireRule(o.domainId === this.domainId && !this.objects.has(key) && o.version === 0n, 'object:invalid_genesis')
      profile(o, this.domainId)
      decodeLedgerCbor(o.datum, MAX_DATUM_BYTES)
      decodeVersionedObject(objectBytes(o))
      if (o.capability) {
        const capId = toHex(o.capability.capId)
        requireRule(!caps.has(capId), 'conservation:capability_mismatch')
        caps.add(capId)
      }
      checkEntries(o.resources, this.definitions)
      for (const r of o.resources) {
        const id = toHex(r.resourceId)
        const s = this.supply.get(id)!
        s.circulating = s.totalMinted = sum(s.circulating, r.fungibleAmount)
        const max = this.definitions.get(id)!.maxSupply
        requireRule(max === null || s.circulating <= max, 'conservation:cap_exceeded')
      }
      this.objects.set(key, structuredClone(o))
    }
  }

  fork(): LedgerState {
    const next = new LedgerState({ logId: this.logId, domainId: this.domainId, paramsRoot: this.paramsRoot }, this.cas)
    Object.assign(next, snapshotOf(this))
    return next
  }

  get objectsTable() { return makeTable('ledger/objects/v1', this.objects, objectBytes) }
  get consumedTable() { return makeTable('ledger/consumed/v1', this.consumed) }
  get definitionsTable() { return makeTable('ledger/definitions/v1', this.definitions, descriptorBytes) }
  get supplyTable() { return makeTable('ledger/supply/v1', this.supply, supplyBytes) }
  get consumedExportsTable() { return makeTable('ledger/consumed-exports/v1', this.consumedExports) }
  get requestsTable() { return makeTable('domain/requests/v1', this.requests) }
  get receiptsTable() { return makeTable('domain/receipts/v1', this.receipts) }
  get authorHeadsTable() { return makeTable('domain/authors/v1', this.authorHeads) }
  get topicHeadsTable() {
    const table = new StateTable('domain/topic-heads/v1')
    if (this.lastFactId) table.set(utf8('ledger'), encode(this.lastFactId))
    return table
  }
  get outboxTable() { return makeTable('ledger/outbox/v1', this.outbox, r => encodeLedgerCbor(encodeOutboxRecord(r))) }
  get ledgerTopicState(): LedgerTopicState {
    return [this.objectsTable.root, this.consumedTable.root, this.definitionsTable.root,
      this.supplyTable.root, null, null, this.outboxTable.root]
  }
  get topicsTable() {
    const t = new StateTable('domain/topics/v1').set(utf8('ledger'), encode(ledgerTopicDigest(this.ledgerTopicState)))
    const exportsRoot = this.consumedExportsTable.root
    if (exportsRoot) t.set(utf8('consumed-exports'), encode(exportsRoot))
    return t
  }
  get headsDetail() {
    return {
      topicLastOpsRoot: this.topicHeadsTable.root,
      authorLastOpsRoot: this.authorHeadsTable.root,
    }
  }
  get domainHeader(): DomainHeader {
    const heads = this.headsDetail
    return { logId: this.logId, domainId: this.domainId, paramsRoot: this.paramsRoot, topicsRoot: this.topicsTable.root,
      headsRoot: headsRoot(heads.topicLastOpsRoot, heads.authorLastOpsRoot), prefixBindingsRoot: null, sealsRoot: null,
      requestRoot: this.requestsTable.root,
      receiptsRoot: this.receiptsTable.root }
  }
  get domainStateRoot() { return domainStateRoot(this.domainHeader) }
  opening(table: 'objects' | 'outbox', key: Uint8Array): ExportCommitmentOpening {
    return { domainHeader: this.domainHeader, ledgerTopicState: this.ledgerTopicState,
      topicProof: this.topicsTable.prove(utf8('ledger')), stateProof: (table === 'objects' ? this.objectsTable : this.outboxTable).prove(key) }
  }
  read(ref: ObjectRef, consuming: boolean): VersionedObject {
    if (consuming) {
      const root = this.ledgerTopicState[1]
      if (root) this.cas.require(root)
      const marker = this.consumed.get(refKey(ref))
      if (marker) {
        this.cas.require(sha256(encode(marker)))
        throw new Rejection('object:already_consumed')
      }
    }
    const root = this.objectsTable.root
    if (root) this.cas.require(root)
    const o = this.objects.get(toHex(ref.objectId))
    if (o) this.cas.require(sha256(objectBytes(o)))
    requireRule(o && o.version === ref.version, 'object:not_found')
    return o
  }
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
    const receipt = state.requests.get(toHex(key))
    if (receipt) throw new Rejection(equalBytes(receipt.txId, id) ? 'intent:duplicate_already_committed' : 'intent:command_id_conflict')
  }
  return { id, outputs, key }
}

function authorityMatches(a: VerifiedAuthorityCut, cut: VerifiedAuthorityCut) {
  requireRule(a.authorityHeight === cut.authorityHeight && equalBytes(a.authorityStatementHash, cut.authorityStatementHash)
    && a.authorityTimeMs === cut.authorityTimeMs, 'AUTHORITY_EXECUTION_UNVERIFIED')
  requireRule(equalBytes(a.authorityRoot, cut.authorityRoot), 'AUTHORITY_EXECUTION_ROOT_MISMATCH')
}
function resolveKey(id: Bytes32, a: AuthoritySnapshot) {
  const key = a.keys.get(toHex(id))
  requireRule(key && key.length === 1952 && equalBytes(principalId(key), id), 'auth:unknown_principal')
  requireRule(!a.revokedPrincipals?.has(toHex(id)), 'auth:revoked')
  return key
}
function authenticate(state: LedgerState, intent: TransitionIntent, id: Bytes32, ctx: BatchContext) {
  const { body: b, signatures } = intent
  state.cas.require(ctx.authorityCut.authorityRoot)
  authorityMatches(ctx.authority, ctx.authorityCut)
  requireRule(ctx.authorityCut.authorityHeight === b.authorityHeight, 'auth:authority_height_mismatch')
  const payload = sigPayload(b.logId, b.domainId, id)
  const verify = ctx.verifySignature ?? verifyMLDSA65Sync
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
      verify(resolveKey(core.buyer, ctx.authority), a.agreementDigest, a.buyerSig) &&
      verify(resolveKey(core.seller, ctx.authority), a.agreementDigest, a.sellerSig), 'escrow:agreement_unverified')
  }
}

function readReferences(state: LedgerState, b: IntentBody, ctx: BatchContext) {
  const refs: VersionedObject[] = [], exports: CertifiedExport[] = []
  for (const r of b.readOnlyRefs) {
    if (r.kind === 'object') {
      requireRule(!b.consumedInputs.some(i => same(i, r.objectRef)), 'intent:malformed_inputs')
      refs.push(state.read(r.objectRef, false))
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

function checkEntries(entries: ResourceEntry[], definitions: ReadonlyMap<string, ResourceDescriptor>) {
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
    const s = changes.get(key) ?? { ...state.supply.get(key)! }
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
function payoutEffect(escrow: VersionedObject, payout: VersionedObject, id: Bytes32, ctx: BatchContext,
    b: IntentBody, release: boolean): OutboxRecord {
  const d = decodeEscrowDatum(escrow.datum)
  const beneficiary = release ? d.seller : d.buyer
  requireRule(payout.ownership.kind === 'ownedByPrincipal' && equalBytes(payout.ownership.principalId, beneficiary) &&
    payout.capability === null, 'escrow:encumbered_payout_rejected')
  requireRule(payout.resources.length === 1 && equalBytes(payout.resources[0]!.resourceId, d.resourceId) &&
    payout.resources[0]!.fungibleAmount === d.amount, 'escrow:exact_payout_mismatch')
  const payload = encode({ escrowObjectId: escrow.objectId, agreementDigest: d.agreementDigest, beneficiary,
    resourceId: d.resourceId, amount: u256ToBytes(d.amount) })
  return {
    effectId: effectId(id, 0), txId: id, logId: b.logId, domainId: b.domainId,
    settledHeight: ctx.height, batchIndex: ctx.batchIndex, effectiveTimeMs: ctx.effectiveTimeMs,
    effectKind: release ? 'escrow.released' : 'escrow.refunded', payload, payloadDigest: effectPayloadDigest(payload),
  }
}

export type TransitionResult =
  | { ok: false; code: string; stage: number; state: LedgerState; fuelUsed: bigint }
  | { ok: true; state: LedgerState; txId: Bytes32; outputs: VersionedObject[]; effects: OutboxRecord[]; fuelUsed: bigint }

/** Pure six-stage transition. Infrastructure exceptions always escape the rejection path. */
export function executeTransition(state: LedgerState, intent: TransitionIntent, ctx: BatchContext): TransitionResult {
  let stage = 1, fuelUsed = 0n
  try {
    const b = intent.body
    const { id, outputs, key } = syntax(state, intent, ctx)
    stage = 2
    authenticate(state, intent, id, ctx)
    stage = 3
    requireRule(ctx.orderingMode === 'settled-sequence', 'ordering:settled_sequence_required')
    const inputs = b.consumedInputs.map(r => state.read(r, true))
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
    const effects: OutboxRecord[] = []
    for (const [i, { predicateRef, target }] of required.entries()) {
      const r = redeemers[i]!
      requireRule(same(r.target, target), 'predicate:unexpected_redeemer')
      const digest = predicateRef[1], hash = toHex(digest)
      state.cas.require(digest)
      const escrow = equalBytes(digest, ESCROW_V1_REF[1])
      const program = escrow ? escrow_v1 : ctx.programs?.get(hash)
      if (!program) throw new FoldInterruptedError({ reason: 'missing-content', missing: [hash] })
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
        effects.push(payoutEffect(inputs[target.index]!, outputs[0]!, id, ctx, b, action.kind === 'Release'))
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
    for (const effect of effects) next.outbox.set(toHex(effect.effectId), structuredClone(effect))
    for (const x of exports) if (x.core.singleUse) {
      next.consumedExports.set(toHex(x.exportId), { consumedTxId: id, settledHeight: ctx.height,
        sourceLogId: x.core.sourceLogId, sourceDomainId: x.core.sourceDomainId })
    }
    if (key) {
      const receipt = { txId: id, outcomeDigest: sha256(encode(['accepted', id])) }
      next.requests.set(toHex(key), receipt)
      next.receipts.set(toHex(id), receipt)
    }
    next.lastFactId = new Uint8Array(ctx.factId)
    const author = ctx.principalId ?? b.requiredSigners[0]
    if (author) next.authorHeads.set(toHex(author), [next.lastFactId, ctx.effectiveTimeMs])
    return { ok: true, state: next, txId: id, outputs, effects, fuelUsed }
  } catch (error) {
    if (!(error instanceof Rejection)) throw error
    return { ok: false, state, code: error.message, stage, fuelUsed }
  }
}

export type SettlementFact = VerifiedFact & FactAttachments & { intent: TransitionIntent }
export type SettlementBatch = VerifiedSettlementBatch & { readonly orderedFacts: readonly SettlementFact[] }
export interface FoldConfig extends KernelConfig {
  contractHash: Bytes32
  epoch: bigint
  perStatementMaxFuel: bigint
  maxLinkLagMs: bigint
  /** Read an independently verified historical snapshot. Missing content interrupts. */
  authorityAt: (height: bigint) => AuthoritySnapshot | undefined
  /** Local hydration hook. May throw FoldInterruptedError before a fact begins. */
  beforeFact?: (fact: VerifiedFact, offset: number) => void
}

export function settlementInputCommitment(height: bigint, facts: readonly VerifiedFact[]): Bytes32 {
  return sha256(encode(facts.map((f, index) => [checkedUint(height), index, fixedBytes(f.factId)])))
}
export function commitBatch<T extends VerifiedSettlementBatch>(batch: T): T & { inputCommitment: Bytes32 } {
  return { ...batch, inputCommitment: settlementInputCommitment(batch.height, batch.orderedFacts) }
}
export function settlementInputFrontier(batch: VerifiedSettlementBatch, priorCount = 0n): SettlementBatchInput {
  const { logId, domainId, contractHash, epoch, height, statementHash, predecessorHash,
    effectiveTimeMs, dependencies, authorityCut, orderedFacts } = batch
  const { authorityHeight, authorityStatementHash, authorityRoot } = authorityCut
  requireRule(batch.kind === 'settlement-batch', 'ordering:settled_sequence_required')
  requireRule(batch.authoredThroughMs === null, 'SETTLED_SEQUENCE_FORBIDS_THROUGH_MS')
  const inputCommitment = settlementInputCommitment(height, orderedFacts)
  requireRule(batch.inputCommitment && equalBytes(inputCommitment, batch.inputCommitment), 'INPUT_COMMITMENT_MISMATCH')
  return {
    kind: 'settlement-batch', orderingMode: 'settled-sequence', logId, domainId, contractHash, epoch,
    height, statementHash, predecessorHash, inputCommitment, factCount: checkedUint(priorCount + BigInt(orderedFacts.length)),
    effectiveTimeMs, throughMs: null, authorityLink: { authorityHeight, authorityStatementHash, authorityRoot },
    dependencies, closedEnvironment: true,
  }
}
function resolveAuthority(config: FoldConfig, cut: VerifiedAuthorityCut, time: bigint) {
  const a = config.authorityAt(cut.authorityHeight)
  requireRule(a, 'AUTHORITY_EXECUTION_UNVERIFIED')
  authorityMatches(a, cut)
  const lag = time - checkedUint(a.authorityTimeMs)
  requireRule(lag >= 0n && lag <= checkedUint(config.maxLinkLagMs), 'STATEMENT_LINK_STALE')
  return a
}
export interface FactOutcome {
  factId: Bytes32
  batchIndex: number
  effectiveTimeMs: bigint
  fuelUsed: bigint
  ok: boolean
  code?: string
  txId?: Bytes32
  effects?: OutboxRecord[]
}
export interface FoldResult {
  inputFrontier: SettlementBatchInput
  executionFrontier: ExecutionFrontier
  domainHeader: DomainHeader
  outcomes: FactOutcome[]
  computation: 'local-replay' | 'checkpoint-trusted'
}
interface StagedBatch {
  snapshot: LedgerState
  cursor: BatchInterruptionCursor
  priorRoot: Bytes32
  outcomes: FactOutcome[]
}
export interface LedgerCheckpoint {
  header: CheckpointHeaderV3
  /** Plain data, suitable for structured clone. All tables are re-committed on import. */
  snapshot: LedgerSnapshot
}
type LedgerSnapshot = Pick<LedgerState, 'objects' | 'consumed' | 'definitions' | 'supply' | 'outbox' |
  'requests' | 'receipts' | 'consumedExports' | 'authorHeads' | 'lastFactId'>
function snapshotOf(s: LedgerSnapshot): LedgerSnapshot {
  const { objects, consumed, definitions, supply, outbox, requests, receipts, consumedExports, authorHeads, lastFactId } = s
  return structuredClone({ objects, consumed, definitions, supply, outbox, requests, receipts, consumedExports, authorHeads, lastFactId })
}
export const checkpointDigest = (h: CheckpointHeaderV3) => sha256(encodeLedgerCbor(encodeCheckpointHeaderV3(h)))

export class DomainFoldEngine {
  private staged?: StagedBatch
  private current: LedgerState
  private input?: SettlementBatchInput
  private execution?: ExecutionFrontier
  private basis: FoldResult['computation'] = 'local-replay'

  constructor(genesis: Genesis | LedgerState, readonly config: FoldConfig) {
    checkedUint(config.perStatementMaxFuel)
    checkedUint(config.maxLinkLagMs)
    this.current = genesis instanceof LedgerState ? genesis.fork() : new LedgerState(genesis)
  }
  get state(): LedgerState { return this.current.fork() }
  get inputFrontier() { return structuredClone(this.input) }
  get executionFrontier() { return structuredClone(this.execution) }
  get domainHeader() { return structuredClone(this.current.domainHeader) }
  get settledHeight() { return this.input?.height ?? 0n }
  get computation() { return this.basis }
  get cas() { return this.current.cas }
  get cursor() { return structuredClone(this.staged?.cursor) }

  withdraw(_factId: Bytes32): never { throw new Rejection('RETROACTIVE_WITHDRAWAL_FORBIDDEN') }

  fold(input: VerifiedDomainInput): FoldResult {
    requireRule(input.kind === 'settlement-batch', 'ordering:settled_sequence_required')
    return this.foldBatch(input)
  }
  foldBatch(batch: VerifiedSettlementBatch): FoldResult {
    requireRule(!this.staged, 'BATCH_RESUME_REQUIRED')
    return this.process(batch)
  }
  resumeBatch(batch: VerifiedSettlementBatch, cursor: BatchInterruptionCursor): FoldResult {
    const staged = this.staged
    const cutOf = (c: VerifiedAuthorityCut): VerifiedAuthorityCut => ({
      authorityHeight: c.authorityHeight,
      authorityStatementHash: c.authorityStatementHash,
      authorityRoot: c.authorityRoot,
      authorityTimeMs: c.authorityTimeMs,
      authorityAssurance: c.authorityAssurance,
    })
    requireRule(staged && same(cursor, staged.cursor) && equalBytes(this.current.domainStateRoot, staged.priorRoot) &&
      equalBytes(staged.snapshot.domainStateRoot, cursor.preFactExecutionFrontier.domainStateRoot) &&
      equalBytes(batch.statementHash, cursor.statementHash) && same(cutOf(batch.authorityCut), cutOf(cursor.authorityCut)) &&
      cursor.remainingStatementFuel + cursor.statementFuelUsed === this.config.perStatementMaxFuel, 'BATCH_CURSOR_MISMATCH')
    return this.process(batch, staged)
  }
  private process(batch: VerifiedSettlementBatch, staged?: StagedBatch): FoldResult {
    const f = settlementInputFrontier(batch, this.input?.factCount)
    const hash = inputFrontierHash(f)
    requireRule(equalBytes(f.logId, this.current.logId) && f.domainId === this.current.domainId &&
      equalBytes(f.contractHash, this.config.contractHash) && f.epoch === this.config.epoch, 'STATEMENT_CONTEXT_MISMATCH')
    requireRule(f.height === this.settledHeight + 1n && same(f.predecessorHash, this.input?.statementHash ?? null), 'STATEMENT_CHAIN_MISMATCH')
    requireRule(f.effectiveTimeMs >= (this.input?.effectiveTimeMs ?? 0n), 'STATEMENT_TIME_REGRESSION')
    requireRule(f.authorityLink.authorityHeight >= (this.input?.authorityLink.authorityHeight ?? 0n), 'STATEMENT_AUTHORITY_REGRESSION')
    if (staged) requireRule(equalBytes(hash, staged.cursor.preFactExecutionFrontier.inputFrontierHash), 'BATCH_CURSOR_MISMATCH')
    let state = staged?.snapshot ?? this.current
    let used = staged?.cursor.statementFuelUsed ?? 0n
    const outcomes = staged ? [...staged.outcomes] : []
    const frontier = (): ExecutionFrontier => ({ inputFrontierHash: hash, domainStateRoot: state.domainStateRoot, statementFuelUsed: used })
    const start = staged?.cursor.batchOffset ?? 0
    const authority = resolveAuthority(this.config, batch.authorityCut, f.effectiveTimeMs)
    for (let i = start; i < batch.orderedFacts.length; i++) {
      const fact = batch.orderedFacts[i]!
      const remaining = this.config.perStatementMaxFuel - used
      const info = { factId: fact.factId, batchIndex: i, effectiveTimeMs: f.effectiveTimeMs }
      try {
        this.config.beforeFact?.(structuredClone(fact), i)
        this.current.cas.require(fact.factId)
        if (!fact.intent || remaining === 0n) {
          outcomes.push({ ...info, ok: false, code: remaining === 0n ? 'STATEMENT_GAS_LIMIT_EXCEEDED' : 'intent:malformed_inputs', fuelUsed: 0n })
          continue
        }
        // Phase 0 charges one dispatch step per admitted fact plus cumulative CRL work.
        const result = executeTransition(state, fact.intent, {
          ...this.config, ...info, authority, authorityCut: batch.authorityCut, orderingMode: 'settled-sequence',
          height: f.height, principalId: fact.principalId, remainingStatementFuel: remaining - 1n,
          agreements: fact.agreements, exports: fact.exports,
        })
        const fuelUsed = result.fuelUsed + 1n
        used += fuelUsed
        state = result.state
        outcomes.push(result.ok ? { ...info, ok: true, txId: result.txId, effects: result.effects, fuelUsed }
          : { ...info, ok: false, code: result.code, fuelUsed })
      } catch (error) {
        if (!(error instanceof FoldInterruptedError)) throw error
        const authorityCut: VerifiedAuthorityCut = {
          authorityHeight: batch.authorityCut.authorityHeight,
          authorityStatementHash: batch.authorityCut.authorityStatementHash,
          authorityRoot: batch.authorityCut.authorityRoot,
          authorityTimeMs: batch.authorityCut.authorityTimeMs,
          authorityAssurance: batch.authorityCut.authorityAssurance,
        }
        const cursor: BatchInterruptionCursor = {
          logId: f.logId, domainId: f.domainId, statementHash: f.statementHash, epoch: f.epoch, height: f.height,
          batchOffset: i, remainingStatementFuel: remaining, statementFuelUsed: used,
          authorityCut, preFactExecutionFrontier: frontier(),
        }
        this.staged = { snapshot: state, cursor: structuredClone(cursor), priorRoot: this.current.domainStateRoot, outcomes }
        throw new FoldInterruptedError({ reason: 'missing-content', missing: error.missing, cursor })
      }
    }
    const completed = frontier()
    // Detach returned receipts and fact buffers from the published state.
    this.current = state.fork()
    if (authority.authorityAssurance === 'checkpoint-trusted') this.basis = 'checkpoint-trusted'
    this.execution = structuredClone(completed)
    this.input = structuredClone(f)
    this.staged = undefined
    return { inputFrontier: f, executionFrontier: completed, domainHeader: this.domainHeader, outcomes, computation: this.basis }
  }

  exportCheckpoint(): LedgerCheckpoint {
    const input = this.input
    requireRule(input && this.execution, 'CHECKPOINT_NO_SETTLED_BASE')
    const h = this.current.domainHeader
    const header: CheckpointHeaderV3 = {
      format: 'chronolog-checkpoint/v3', logId: h.logId, domainId: h.domainId, orderingMode: 'settled-sequence',
      inputFrontier: input, executionFrontier: this.execution, domainHeader: h, headsDetail: this.current.headsDetail,
      entryCount: input.factCount, withdrawnCount: 0n, withdrawnRoot: null,
      trackerSnapshot: { height: input.height, epoch: input.epoch, statementHash: input.statementHash,
        recoveryFence: 0n, halted: false, prefixProtection: 'all-certified-prefixes' },
      nodes: [],
    }
    return { header: structuredClone(header), snapshot: snapshotOf(this.current) }
  }

  /** The trusted digest must come from an independent checkpoint approval. */
  static fromCheckpoint(checkpoint: LedgerCheckpoint, config: FoldConfig, trustedDigest: Bytes32): DomainFoldEngine {
    const h = checkpoint.header, f = h.inputFrontier, e = h.executionFrontier
    requireRule(h.format === 'chronolog-checkpoint/v3' && equalBytes(checkpointDigest(h), trustedDigest), 'CHECKPOINT_UNTRUSTED')
    requireRule(f.kind === 'settlement-batch' && f.orderingMode === 'settled-sequence' && h.orderingMode === f.orderingMode &&
      h.lastAuthorKey === undefined && f.factCount === h.entryCount && f.domainId === h.domainId && equalBytes(f.logId, h.logId) &&
      equalBytes(f.contractHash, config.contractHash) && config.epoch === f.epoch && !h.trackerSnapshot.halted &&
      h.trackerSnapshot.prefixProtection === 'all-certified-prefixes' && h.trackerSnapshot.height === f.height &&
      h.trackerSnapshot.epoch === f.epoch && equalBytes(h.trackerSnapshot.statementHash, f.statementHash) &&
      h.withdrawnCount === 0n && h.withdrawnRoot === null && e.statementFuelUsed <= config.perStatementMaxFuel &&
      equalBytes(inputFrontierHash(f), e.inputFrontierHash) && equalBytes(domainStateRoot(h.domainHeader), e.domainStateRoot),
    'CHECKPOINT_INVALID')
    const a = config.authorityAt(f.authorityLink.authorityHeight)
    requireRule(a, 'CHECKPOINT_AUTHORITY_AHEAD')
    resolveAuthority(config, { ...a, ...f.authorityLink }, f.effectiveTimeMs)
    const engine = new DomainFoldEngine({ logId: h.logId, domainId: h.domainId, paramsRoot: h.domainHeader.paramsRoot }, config)
    Object.assign(engine.current, snapshotOf(checkpoint.snapshot))
    requireRule(same(h.headsDetail, engine.current.headsDetail) &&
      equalBytes(engine.current.domainStateRoot, e.domainStateRoot), 'CHECKPOINT_ROOT_MISMATCH')
    engine.input = structuredClone(f)
    engine.execution = structuredClone(e)
    engine.basis = 'checkpoint-trusted'
    return engine
  }
}

export interface AuthoredFact {
  effectiveTimeMs: bigint
  principalId: Bytes32
  factId: Bytes32
  payload?: Uint8Array
}
/** Chronolog's authored order: author time, then fact id. The author plays no part. */
export function compareAuthoredFacts(a: AuthoredFact, b: AuthoredFact): number {
  return a.effectiveTimeMs < b.effectiveTimeMs ? -1 : a.effectiveTimeMs > b.effectiveTimeMs ? 1 :
    compareBytes(a.factId, b.factId)
}
export function orderAuthoredFacts<T extends AuthoredFact>(facts: readonly T[]): T[] {
  return [...facts].sort(compareAuthoredFacts)
}
export function authoredFacts(input: VerifiedDomainInput): AuthoredFact[] {
  // A fact with a hidden author time takes the time at which its input became known.
  const fallback = input.kind === 'provisional-overlay' ? input.provisionalObservedAtMs :
    input.kind === 'final-prefix' ? input.finalThroughMs : input.effectiveTimeMs
  const facts = input.kind === 'provisional-overlay' ? input.overlayFacts : input.orderedFacts
  return orderAuthoredFacts(facts.map(f => ({
    principalId: fixedBytes(f.principalId), factId: fixedBytes(f.factId),
    effectiveTimeMs: checkedUint(f.authorTime ?? fallback), payload: f.payload,
  })))
}

/** Independent per-domain histories. A collaborative edit only rebuilds its own ordered view. */
export class MultiDomainLog {
  private readonly ledgers = new Map<string, DomainFoldEngine>()
  private readonly collaborative = new Map<string, { facts: AuthoredFact[]; finalThroughMs: bigint | null; root: Bytes32 }>()
  constructor(readonly logId: Bytes32) {}
  addLedger(engine: DomainFoldEngine): void {
    const h = engine.domainHeader
    requireRule(equalBytes(h.logId, this.logId) && !this.collaborative.has(h.domainId) && !this.ledgers.has(h.domainId), 'DOMAIN_MISMATCH')
    this.ledgers.set(h.domainId, engine)
  }
  fold(input: VerifiedDomainInput): FoldResult | AuthoredFact[] {
    requireRule(equalBytes(input.logId, this.logId), 'DOMAIN_MISMATCH')
    const ledger = this.ledgers.get(input.domainId)
    if (ledger) return ledger.fold(input)
    requireRule(input.kind !== 'settlement-batch', 'ORDERING_MISMATCH')
    const prior = this.collaborative.get(input.domainId)
    const horizon = prior?.finalThroughMs ?? null
    const next = new Map(prior?.facts.map(f => [toHex(f.factId), f] as const))
    for (const fact of authoredFacts(input)) {
      const key = toHex(fact.factId)
      if (next.has(key)) continue
      // Chronolog refuses a fact authored at or before a closed window as `late`.
      requireRule(horizon === null || fact.effectiveTimeMs > horizon, 'late')
      next.set(key, fact)
    }
    const facts = orderAuthoredFacts([...next.values()])
    if (input.kind === 'provisional-overlay') return structuredClone(facts)
    requireRule(horizon === null || input.finalThroughMs >= horizon, 'FINAL_CUT_REGRESSION')
    requireRule(authoredFacts(input).every(f => f.effectiveTimeMs <= input.finalThroughMs), 'FACT_BEYOND_CUT')
    const state = encode(facts.map(f => [f.effectiveTimeMs, f.principalId, f.factId, f.payload ?? null]))
    const root = domainStateRoot({
      logId: this.logId, domainId: input.domainId, paramsRoot: null,
      topicsRoot: tableRoot([[utf8('document'), state]]), prefixBindingsRoot: null, headsRoot: null,
      sealsRoot: null, requestRoot: null, receiptsRoot: null,
    })
    this.collaborative.set(input.domainId, { facts: structuredClone(facts), finalThroughMs: input.finalThroughMs, root })
    return facts
  }
  domainStateRoot(id: string): Bytes32 {
    const root = this.ledgers.get(id)?.executionFrontier?.domainStateRoot ??
      this.ledgers.get(id)?.state.domainStateRoot ?? this.collaborative.get(id)?.root
    if (!root) throw new RangeError('unknown domain')
    return new Uint8Array(root)
  }
  executionFrontier(id: string) { return this.ledgers.get(id)?.executionFrontier }
}

/** Option A replay adapter. The caller pins genesis, roster, authority history and runtime configuration. */
export interface ReplayBatch {
  batch: VerifiedSettlementBatch
  commitQC: Uint8Array
}
export function replaySettlementHistory(genesis: Genesis, config: FoldConfig, committee: CommitteeConfig,
    history: readonly ReplayBatch[], verifyFact: (fact: VerifiedFact) => boolean): ReplayResult | null {
  const engine = new DomainFoldEngine(genesis, config)
  const genesisRoot = engine.state.domainStateRoot
  try {
    for (const { batch, commitQC } of history) {
      const input = settlementInputFrontier(batch, engine.inputFrontier?.factCount)
      if (!batch.orderedFacts.every(verifyFact) || !verifyInputQC(input, commitQC, committee, config.verifySignature).ok) return null
      engine.foldBatch(batch)
    }
    const executionFrontier = engine.executionFrontier
    return executionFrontier && engine.computation === 'local-replay'
      ? { genesisRoot, executionFrontier, computation: 'local-replay' } : null
  } catch (error) {
    if (error instanceof Rejection) return null
    throw error
  }
}

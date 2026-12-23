import {
  array, asRecord, decodeIntentBody, decodeLedgerCbor, encodeIntentBody, encodeLedgerCbor, equalBytes, FINDING, freshObjectId, HostFaultError, importIdOf, planId,
  isUnits, principalId, quantity, requestKey, sha256, sigPayload, statementDigest, toCbor, toHex, txId, U64_MAX,
  type Bytes32, type CborVal, type ImportSource, type IntentBody, type LedgerImport,
  type ObjectRef, type PredicateTarget, type ProposedObject, type SignedStatement, type StatementCore, type TransitionIntent, type VersionedObject,
} from '@chronolog-ledger/core'
import {
  decodeProgram, encodeTransitionContext, MAX_DATUM_BYTES, MAX_TX_DELTAS, MAX_TX_IMPORTS, MAX_TX_INPUTS, MAX_TX_OUTPUTS, MAX_TX_REFS,
  MAX_TX_SIGNERS, MAX_TX_STATEMENTS, MAX_TX_WITHDRAWALS, MAX_TX_ACCOUNTS, programRef, runProgram, type Program, type TransitionContext,
} from '@chronolog-ledger/crl-ref'
import { checkAccountShapes, isGuarded, isPayment, settleAccounts, touchedAccounts, objectsByPrincipal, type Touched } from './accounts.js'
import { authorize, checkCapabilityOutputs, checkCapabilityShape, grantingObject, Grants, revokingObject } from './capabilities.js'
import { checkConservation, checkDescriptor } from './conservation.js'
import { checkImport, isConfigured } from './imports.js'
import { encode, guardCodec, refKey, Rejection, requireRule, sameRef, strictlySorted } from './rules.js'
import { importKey, objectBytes, type EffectIntention, type EffectValue, type LedgerState } from './state.js'
import { predicateContext, type Checked } from './view.js'
import { stepsAllowed, workOf } from './work.js'

/**
 * The ledger's transition kernel, run by the page-log reducer (`reducer.ts`) on every replica.
 * Chronolog orders facts, authenticates their authors, keeps heads, finality and checkpoints; this
 * decides one ledger transition against the ledger topic's state. It knows no module: escrow, votes
 * and every other feature are predicates over the mechanisms here (`docs/specs/03`).
 */

/**
 * What the ledger's authority supplies a transition. On a page log it is the ledger binding's signed
 * config (`LedgerProgramConfig`): rebinding (a Chronolog authority act) is how it changes. Keys are
 * the transition's own: a principal id is the hash of its ML-DSA-65 key, so a key proves itself.
 */
export interface LedgerAuthority {
  authorityCutMs: bigint
  keys: readonly Uint8Array[]
  revokedPrincipals?: ReadonlySet<string>
  /** Roles predicates see (`ctxHasCap`). */
  caps?: TransitionContext['caps']
  /** Whether transitions may add programs, or the ledger runs only those of its genesis. */
  programs: 'open' | 'genesis'
  /** The ledgers and committees whose imports count as `configured`; none when absent. */
  sources?: readonly ImportSource[]
}
/**
 * Verify an ML-DSA-65 signature over `message`, always a 32-byte domain-separated digest: a required
 * signer signs `sigPayload(logId, domainId, txId)`, a statement's signer its `statementDigest`.
 */
export type LedgerSignatureVerifier = (publicKey: Uint8Array, message: Uint8Array, signature: Uint8Array) => boolean
export interface PredicateRunner {
  runProgram(p: Program, ctx: TransitionContext, redeemer: Uint8Array, limit: bigint): ReturnType<typeof runProgram>
}
export interface BatchContext {
  /** The fact's author time (Chronolog's effective time for the fact); every time bound is inclusive against it. */
  effectiveTimeMs: bigint
  factId: Bytes32
  authority: LedgerAuthority
  remainingStatementFuel: bigint
  verifySignature: LedgerSignatureVerifier
  /** Chronolog's effect id for a slot of this request (`ctx.effectId`), hex. */
  effectId(slot: string): string
  /** The pinned CRL interpreter; the reference evaluator when absent. */
  wasmInterpreter?: PredicateRunner
  /** Signed statements the fact carries; the intent names each by digest. */
  statements?: readonly SignedStatement[]
  /** What the fact carries of other ledgers; the intent names each by `importId`, in order. */
  imports?: readonly LedgerImport[]
  /** Checks findings (`Finding`, Spec 07 §3) on the evidence the fact carries, in the order of the statements that say them. Without it, none stands. */
  findings?: { readonly evidence: readonly Uint8Array[]; readonly holds: (finding: Uint8Array, evidence: Uint8Array, state: LedgerState) => boolean }
  /** Another word on what an import shows, for a ledger that can tell by itself. */
  vouches?: (x: LedgerImport) => boolean
  /** How many bytes the fact brings beside evidence: the intent, the keys, the statements and the imports (`bytesBrought`). */
  bytes: number
}

/** State no kernel wrote: a fault on a replica's own tables, and no evidence when a witness brings it. */
export class StateFault extends HostFaultError {}

const MAX_TX_USES = 32, MAX_TX_REVOCATIONS = 32, MAX_TX_DEFINITIONS = 8, MAX_TX_PROGRAMS = 4
/** What one object may hold: as many entries as a predicate can be shown. */
export const MAX_OBJECT_RESOURCES = 16
const guardProgram = (o: VersionedObject | ProposedObject) =>
  o.ownership.kind === 'ownedByPredicate' || o.ownership.kind === 'sharedByPredicate' ? o.ownership.predicateRef[1] : null

/** Read a live object; a consuming read refuses one already consumed. */
export function readObject(state: LedgerState, ref: ObjectRef, consuming: boolean): VersionedObject {
  requireRule(!consuming || !state.consumed.has(refKey(ref)), 'object:already_consumed')
  const o = state.objects.get(toHex(ref.objectId))
  requireRule(o && o.version === ref.version, 'object:not_found')
  return o
}

function resolveDatum(value: CborVal, refs: readonly (ObjectRef | null)[]): CborVal {
  if (value.tag === 'array') return array(value.items.map(x => resolveDatum(x, refs)))
  if (value.tag !== 'map') return value
  const kind = value.entries.find(([k]) => k.tag === 'text' && k.value === 'kind')?.[1]
  if (kind?.tag === 'text' && kind.value === 'outputOrdinal') {
    const index = asRecord(value).index
    requireRule(value.entries.length === 2 && index?.tag === 'uint' && index.value < BigInt(refs.length), 'intent:malformed_inputs')
    const objectRef = refs[Number(index.value)]
    requireRule(objectRef, 'intent:malformed_inputs')
    return toCbor({ kind: 'existing', objectRef })
  }
  return { tag: 'map', entries: value.entries.map(([k, v]) => [resolveDatum(k, refs), resolveDatum(v, refs)]) }
}
/** The outputs as objects. A payment into accounts is shown to predicates like a fresh object, but no object is kept of it. */
export function materializeOutputs(body: IntentBody, id = txId(body)): VersionedObject[] {
  const used = new Set<number>()
  const refs = body.proposedOutputs.map(({ identity }, j): ObjectRef => {
    if (identity.kind !== 'successor') return { objectId: freshObjectId(id, j), version: 0n }
    const r = body.consumedInputs[identity.inputIndex]
    requireRule(r && !used.has(identity.inputIndex), 'intent:malformed_inputs')
    used.add(identity.inputIndex)
    requireRule(r.version < U64_MAX, 'object:version_overflow')
    return { objectId: r.objectId, version: r.version + 1n }
  })
  const named = refs.map((r, j) => isPayment(body.proposedOutputs[j]!) ? null : r)
  return body.proposedOutputs.map((o, j) => ({
    ...refs[j]!, domainId: body.domainId, ownership: o.ownership, resources: o.resources, capability: o.capability,
    datum: encodeLedgerCbor(resolveDatum(decodeLedgerCbor(o.datum), named)),
    provenance: { originLogId: body.logId, originDomainId: body.domainId, createdTxId: id },
  }))
}

/** Stage 1: the intent is well formed, for this ledger, in its window and bounds, and not a repeat. */
function syntax(state: LedgerState, intent: TransitionIntent, ctx: BatchContext, work: bigint) {
  const b = intent.body, lim = b.declaredBounds
  const id = guardCodec(() => {
    // Every reader of a stored transition decodes what was signed, exactly
    decodeIntentBody(encodeIntentBody(b))
    return txId(b)
  })
  requireRule(equalBytes(b.logId, state.logId) && b.domainId === state.domainId, 'intent:wrong_domain')
  requireRule((lim.validFromMs === null || ctx.effectiveTimeMs >= lim.validFromMs) &&
    (lim.validUntilMs === null || ctx.effectiveTimeMs <= lim.validUntilMs), 'bounds:invalid_window')
  const datumLimit = Math.min(lim.maxDatumBytes, MAX_DATUM_BYTES)
  const count = (kind: string) => b.readOnlyRefs.filter(r => r.kind === kind).length
  requireRule(b.consumedInputs.length <= MAX_TX_INPUTS && b.withdrawals.length <= MAX_TX_WITHDRAWALS && b.readOnlyRefs.length <= MAX_TX_REFS && b.resourceDeltas.length <= MAX_TX_DELTAS &&
    b.proposedOutputs.length <= Math.min(MAX_TX_OUTPUTS, lim.maxOutputs) && b.requiredSigners.length <= MAX_TX_SIGNERS &&
    count('import') <= MAX_TX_IMPORTS && count('statement') <= MAX_TX_STATEMENTS && b.capabilityUses.length <= MAX_TX_USES && b.revocations.length <= MAX_TX_REVOCATIONS &&
    b.definitions.length <= MAX_TX_DEFINITIONS && b.programs.length <= MAX_TX_PROGRAMS &&
    b.proposedOutputs.every(o => o.datum.length <= datumLimit && o.resources.length <= MAX_OBJECT_RESOURCES) &&
    stepsAllowed(b) <= lim.maxFuel && lim.maxFuel <= ctx.remainingStatementFuel && work + stepsAllowed(b) <= ctx.remainingStatementFuel, 'bounds:exceeded')
  // A transition with neither signer nor input would be anyone's, and repeatable
  requireRule(b.requiredSigners.length + b.consumedInputs.length > 0 && strictlySorted(b.requiredSigners) && strictlySorted(b.revocations) &&
    b.requiredSigners.length === intent.signatures.length && strictlySorted(b.consumedInputs.map(r => r.objectId)) &&
    b.readOnlyRefs.every((r, i, all) => r.kind === 'object' || !all.some((x, j) => j < i &&
      (r.kind === 'statement' ? x.kind === r.kind && equalBytes(x.digest, r.digest) : x.kind === r.kind && equalBytes(x.importId, r.importId)))),
  'intent:malformed_inputs')
  checkAccountShapes(b)
  for (const o of b.proposedOutputs) {
    requireRule(o.ownership.kind !== 'sharedByPredicate' || o.ownership.domainId === b.domainId, 'intent:wrong_domain')
    if (!o.capability) continue
    checkCapabilityShape(o.capability)
    requireRule(o.resources.length === 0, 'capability:carries_value')
  }
  const outputs = guardCodec(() => materializeOutputs(b, id), 'intent:malformed_inputs')
  requireRule(outputs.every(o => o.datum.length <= datumLimit), 'bounds:exceeded')
  // A plan happens once, whoever signs it and whatever statements it relies on. What consumes nothing could
  // otherwise be replayed: a payment under an allowance, a mint, or one that approvals of the plan let anyone carry out
  const plan = planId(b)
  requireRule(!state.receipts.has(toHex(plan)), 'intent:duplicate_already_committed')
  const key = requestKey(b)
  const receipt = key && state.requests.get(toHex(key))
  requireRule(!receipt, 'intent:command_id_conflict')
  return { id, plan, outputs, key }
}

const isFinding = (core: StatementCore) => equalBytes(core.typeId, FINDING)
/**
 * The last check: what the transition says this ledger found itself. It comes after the predicates, so
 * that nobody has every replica run a step that no contract asked about.
 */
function checkFindings(state: LedgerState, statements: Checked['statements'], ctx: BatchContext): void {
  const said = statements.flatMap(({ statement: { core } }) => isFinding(core) ? [core.payload] : []), evidence = ctx.findings?.evidence ?? []
  requireRule(said.length === evidence.length, 'finding:mismatch')
  said.forEach((payload, i) => requireRule(ctx.findings!.holds(payload, evidence[i]!, state), 'finding:not_found'))
}

/** Stage 2: every signature the transition relies on, its own and those of the statements it names. */
function authenticate(intent: TransitionIntent, id: Bytes32, ctx: BatchContext): Checked['statements'] {
  const { body: b, signatures } = intent, a = ctx.authority
  requireRule(a.authorityCutMs === b.authorityCutMs, 'auth:authority_cut_mismatch')
  const keys = new Map(a.keys.flatMap(k => k.length === 1952 ? [[toHex(principalId(k)), k]] : []))
  function check(who: Bytes32, message: Uint8Array, sig: Uint8Array) {
    const key = keys.get(toHex(who))
    requireRule(key, 'auth:unknown_principal')
    requireRule(!a.revokedPrincipals?.has(toHex(who)), 'auth:revoked')
    requireRule(sig.length === 3309 && ctx.verifySignature(key, message, sig), 'auth:invalid_signature')
  }
  const payload = sigPayload(b.logId, b.domainId, id)
  b.requiredSigners.forEach((who, i) => check(who, payload, signatures[i]!))
  const carried = ctx.statements ?? []
  const named = b.readOnlyRefs.flatMap(r => r.kind === 'statement' ? [r.digest] : [])
  requireRule(carried.length === named.length, 'statement:mismatch')
  return named.map((digest, i) => {
    const statement = carried[i]!, { core } = statement
    requireRule(equalBytes(guardCodec(() => statementDigest(core)), digest), 'statement:mismatch')
    requireRule(equalBytes(core.logId, b.logId) && core.domainId === b.domainId, 'statement:wrong_domain')
    requireRule(core.authorityCutMs <= b.authorityCutMs, 'statement:future_authority')
    // Someone signs every statement but a finding, which nobody does: whatever a contract reads as one, the last stage has checked
    requireRule((isFinding(core) ? core.signers.length === 0 && ctx.findings : core.signers.length > 0) && core.signers.length <= MAX_TX_SIGNERS && strictlySorted(core.signers) &&
      core.signers.length === statement.signatures.length && core.payload.length <= MAX_DATUM_BYTES, 'statement:malformed')
    core.signers.forEach((who, j) => check(who, digest, statement.signatures[j]!))
    return { digest, statement }
  })
}

/** Stage 3: what the transition reads and consumes. */
function readReferences(state: LedgerState, b: IntentBody, ctx: BatchContext) {
  const refs: VersionedObject[] = [], carried = ctx.imports ?? [], imports: Checked['imports'][number][] = []
  for (const r of b.readOnlyRefs) {
    if (r.kind === 'object') {
      requireRule(!b.consumedInputs.some(i => sameRef(i, r.objectRef)) && !refs.some(o => sameRef(o, r.objectRef)), 'intent:malformed_inputs')
      refs.push(readObject(state, r.objectRef, false))
    } else if (r.kind === 'import') {
      const x = carried[imports.length]
      requireRule(x && equalBytes(guardCodec(() => importIdOf(x)), r.importId), 'import:mismatch')
      checkImport(x, ctx.verifySignature)
      requireRule(!ctx.vouches || ctx.vouches(x), 'import:not_so')
      imports.push({ importId: r.importId, target: r.target, from: x, configured: isConfigured(x, ctx.authority.sources ?? []) })
    }
  }
  requireRule(imports.length === carried.length, 'import:mismatch')
  return { refs, imports }
}

/**
 * Who acts on an import: the object, the owner of its accounts, or the resource, whose predicate runs
 * for the import's target. It is used up for them alone, so nobody can use up what is meant for
 * someone else, and it works once for each. An output cannot act on one: every new object would be
 * someone new.
 */
function importActor(target: PredicateTarget, b: IntentBody, inputs: readonly VersionedObject[], accounts: readonly Touched[],
  policyOf: (id: string) => Uint8Array | null): Bytes32 {
  const { kind, index } = target
  const o = kind === 'input' ? inputs[index] : kind === 'withdrawal' && index < b.withdrawals.length ? accounts[index]!.object : null
  if (o && isGuarded(o)) return kind === 'input' ? o.objectId : accounts[index]!.owner
  const resource = kind === 'resourceDelta' ? b.resourceDeltas[index]?.entry.resourceId : undefined
  requireRule(resource && policyOf(toHex(resource)), 'import:bad_target')
  return resource
}

export interface RequiredPredicate { target: PredicateTarget; predicate: Uint8Array }
/** The predicates a transition must satisfy, from state and outputs alone: inputs, outputs, deltas, then what is done in objects' names: withdrawals, grants and revocations. */
function requiredPredicates(b: IntentBody, inputs: readonly VersionedObject[], accounts: readonly Touched[],
  grantors: readonly (VersionedObject | null)[], revokers: readonly (VersionedObject | null)[], policyOf: (id: string) => Uint8Array | null): RequiredPredicate[] {
  const list: RequiredPredicate[] = []
  const add = (kind: PredicateTarget['kind'], index: number, predicate: Uint8Array | null) => {
    if (predicate) list.push({ target: { kind, index }, predicate })
  }
  inputs.forEach((o, i) => add('input', i, guardProgram(o)))
  b.proposedOutputs.forEach((o, i) => {
    if (o.ownership.kind !== 'ownedByPredicate' || o.ownership.checkOnInit) add('output', i, guardProgram(o))
  })
  b.resourceDeltas.forEach((d, i) => add('resourceDelta', i, policyOf(toHex(d.entry.resourceId))))
  b.withdrawals.forEach((_, i) => { const o = accounts[i]!.object; if (o) add('withdrawal', i, guardProgram(o)) })
  grantors.forEach((o, i) => { if (o) add('grant', i, guardProgram(o)) })
  revokers.forEach((o, i) => { if (o) add('revocation', i, guardProgram(o)) })
  return list
}

/** The slot of the effect a guarded consumption writes. */
export const consumptionSlot = (r: ObjectRef) => toHex(r.objectId) + ':' + r.version
/** The topic of the effect every consumption of a predicate-guarded object writes. */
export const CONSUMED_TOPIC = 'ledger.consumed'
/**
 * What a guarded consumption did, from the accepted transition itself, so it is true whoever reads
 * it. A module's kit decodes `datum` and `redeemer` into its own terms.
 */
function consumption(b: IntentBody, id: Bytes32, input: VersionedObject, index: number, redeemer: Uint8Array, outputs: readonly VersionedObject[],
  ctx: BatchContext): EffectIntention {
  const objectId = toHex(input.objectId), version = input.version.toString()
  const payload: EffectValue = {
    txId: toHex(id), objectId, version, predicate: toHex(guardProgram(input)!), datum: toHex(input.datum), redeemer: toHex(redeemer),
    outputs: outputs.flatMap((o, j) => b.proposedOutputs[j]!.allocatedTo !== index ? [] : [{
      // A payment into an account left no object
      ...(isPayment(b.proposedOutputs[j]!) ? { objectId: '', version: '' } : { objectId: toHex(o.objectId), version: o.version.toString() }),
      owner: o.ownership.kind === 'ownedByPrincipal' ? toHex(o.ownership.principalId) : '',
      resources: o.resources.map(r => ({ resourceId: toHex(r.resourceId), quantity: quantity(r).toString(), units: isUnits(r) ? r.units.map(toHex) : [] })),
    }]),
  }
  return { id: ctx.effectId(consumptionSlot(input)), topic: CONSUMED_TOPIC, payload }
}

export type TransitionResult =
  | { ok: false; code: string; stage: number; state: LedgerState; fuelUsed: bigint }
  /** `outputs` follow the intent's; those paid into accounts are not objects of the ledger. */
  | { ok: true; state: LedgerState; txId: Bytes32; outputs: VersionedObject[]; effects: EffectIntention[]; fuelUsed: bigint }

/** Pure six-stage transition. Host faults always escape the rejection path. `fuelUsed` is what it counted beforehand (`work.ts`) and the steps of its predicates, also of one refused. */
export function executeTransition(state: LedgerState, intent: TransitionIntent, ctx: BatchContext): TransitionResult {
  let stage = 1, fuelUsed = workOf(intent.body, ctx.bytes, ctx.findings?.evidence)
  try {
    const b = intent.body
    const { id, plan, outputs, key } = syntax(state, intent, ctx, fuelUsed)
    stage = 2
    const statements = authenticate(intent, id, ctx)
    stage = 3
    const inputs = b.consumedInputs.map(r => readObject(state, r, true))
    const { refs, imports } = readReferences(state, b, ctx)
    const objectOf = objectsByPrincipal([...inputs, ...refs]), accounts = touchedAccounts(state, b, objectOf)
    requireRule(accounts.length <= MAX_TX_ACCOUNTS, 'bounds:exceeded')
    const definitions = (r: string) => b.definitions.find(d => toHex(d.resourceId) === r) ?? state.definitions.get(r)
    const policyOf = (r: string) => definitions(r)?.policyPredicateRef?.[1] ?? null
    const usedImports = imports.map(x => {
      const key = importKey(importActor(x.target, b, inputs, accounts, policyOf), x.importId)
      requireRule(!state.imports.has(key), 'import:already_used')
      return key
    })
    requireRule(inputs.every(o => o.ownership.kind !== 'immutable'), 'object:immutable_consumed')
    for (const o of outputs) {
      requireRule(o.ownership.kind !== 'immutable' || o.version === 0n, 'object:invalid_version')
      requireRule(o.version !== 0n || !state.objects.has(toHex(o.objectId)) && !state.consumed.has(refKey(o)), 'object:already_exists')
    }
    const published = new Map(b.programs.map(raw => {
      requireRule(ctx.authority.programs === 'open', 'predicate:programs_closed')
      const p = guardCodec(() => decodeProgram(raw), 'predicate:invalid_program')
      return [toHex(programRef(p)[1]), p] as const
    }))
    const programOf = (ref: Uint8Array) => published.get(toHex(ref)) ?? state.programs.get(toHex(ref))
    const known = (ref: Uint8Array) => published.has(toHex(ref)) || state.programs.has(toHex(ref))
    b.definitions.forEach((d, i) => {
      requireRule(equalBytes(d.originLogId, b.logId) && d.originDomainId === b.domainId, 'resource:invalid_descriptor')
      checkDescriptor(d)
      requireRule(b.requiredSigners.some(x => equalBytes(x, d.issuerPrincipalId)), 'resource:issuer_unsigned')
      requireRule(!state.definitions.has(toHex(d.resourceId)) && !b.definitions.some((x, j) => j < i && equalBytes(x.resourceId, d.resourceId)),
        'resource:already_defined')
      requireRule(!d.policyPredicateRef || known(d.policyPredicateRef[1]), 'predicate:unknown_program')
    })
    b.proposedOutputs.forEach(o => {
      const guard = guardProgram(o)
      // An output guarded by a program the ledger lacks could never be spent
      requireRule(!guard || known(guard), 'predicate:unknown_program')
      requireRule(o.allocatedTo === null || (inputs[o.allocatedTo] && guardProgram(inputs[o.allocatedTo]!)), 'intent:bad_allocation')
    })
    const grants = new Grants(state.grants, ctx.effectiveTimeMs)
    const acts = authorize(b, inputs, refs, outputs, definitions, accounts, objectOf, grants, ctx.effectiveTimeMs)
    stage = 4
    const conserved = checkConservation(state, b, inputs, definitions)
    const balances = settleAccounts(accounts)
    checkCapabilityOutputs(b, inputs, refs, outputs, objectOf, grants, ctx.effectiveTimeMs)
    stage = 5
    const grantors = b.proposedOutputs.map(o => grantingObject(o, objectOf)), revokers = b.revocations.map(id => revokingObject(state.grants, id, b.requiredSigners, objectOf))
    const required = requiredPredicates(b, inputs, accounts, grantors, revokers, policyOf)
    const redeemers = b.redeemersByTarget
    requireRule(redeemers.length >= required.length, 'predicate:missing_redeemer')
    requireRule(redeemers.length === required.length && required.every(({ target: t }, i) =>
      redeemers[i]!.target.kind === t.kind && redeemers[i]!.target.index === t.index), 'predicate:unexpected_redeemer')
    const view: Checked = { body: b, txId: id, planId: plan, effectiveTimeMs: ctx.effectiveTimeMs, inputs, outputs, refs, statements, imports, acts, accounts,
      caps: ctx.authority.caps ?? [], grantors, revokers }
    const effects: EffectIntention[] = []
    for (const [i, { target, predicate }] of required.entries()) {
      const { redeemer, fuelLimit } = redeemers[i]!
      const program = programOf(predicate)
      requireRule(program, 'predicate:unknown_program')
      if (!equalBytes(programRef(program)[1], predicate)) throw new StateFault('program digest mismatch')
      const { result, steps } = guardCodec(() => {
        const context = predicateContext(view, target, program, predicate, redeemer)
        encodeTransitionContext(context)
        return ctx.wasmInterpreter ? ctx.wasmInterpreter.runProgram(program, context, redeemer, fuelLimit) : runProgram(program, context, fuelLimit)
      }, 'bounds:exceeded')
      fuelUsed += steps
      requireRule(result.tag !== 'fuelExhausted', 'predicate:fuel_exhausted')
      if (result.tag !== 'done') throw new HostFaultError('invalid CRL result')
      if (result.outcome.tag === 'reject') throw new Rejection('predicate:rejected(' + result.outcome.code + ')')
      if (target.kind === 'input') effects.push(consumption(b, id, inputs[target.index]!, target.index, redeemer, outputs, ctx))
    }
    checkFindings(state, statements, ctx)

    stage = 6
    const next = state.fork()
    for (const o of inputs) {
      next.objects.delete(toHex(o.objectId))
      next.consumed.set(refKey(o), { txId: id, factId: ctx.factId, authorTimeMs: ctx.effectiveTimeMs, object: sha256(objectBytes(o)) })
    }
    outputs.forEach((o, j) => { if (!isPayment(b.proposedOutputs[j]!)) next.objects.set(toHex(o.objectId), o) })
    for (const [k, a] of balances) if (a.balance > 0n) next.accounts.set(k, a); else next.accounts.delete(k)
    for (const [ref, p] of published) next.programs.set(ref, p)
    for (const d of b.definitions) next.definitions.set(toHex(d.resourceId), d)
    for (const [k, s] of conserved.supply) next.supply.set(k, s)
    for (const u of conserved.mintedUnits) next.units.set(u, { mintTxId: id })
    for (const [k, g] of grants.changed) next.grants.set(k, g)
    for (const e of effects) next.intentions.set(e.id, e)
    for (const [i, { from: { attestation: a } }] of imports.entries())
      next.imports.set(usedImports[i]!, { txId: id, atMs: ctx.effectiveTimeMs, sourceLogId: a.logId, sourceDomainId: a.domainId })
    const receipt = { txId: toHex(id), outcomeDigest: toHex(sha256(encode(['accepted', id]))) }
    next.receipts.set(toHex(plan), receipt)
    if (key) next.requests.set(toHex(key), receipt)
    return { ok: true, state: next, txId: id, outputs, effects, fuelUsed }
  } catch (error) {
    if (!(error instanceof Rejection)) throw error
    return { ok: false, state, code: error.code, stage, fuelUsed }
  }
}

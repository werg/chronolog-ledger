import {
  asRecord, decodeLedgerCbor, decodeResourceDescriptor, decodeSupplyRecord, decodeVersionedObject, encodeLedgerCbor,
  equalBytes, expectTag, fixedBytes, fromHex, MAX_CBOR_BYTES, prefixedHash, requestKey, toCbor, toHex, txId,
  updateTableRoot, verifyProllyProof,
  type Bytes32, type CborVal, type ObjectRef, type ProllyProof, type ProllyRoot, type StateTable, type TransitionIntent,
  type VersionedObject,
} from '@chronolog-ledger/core'
import { decodeProgram, encodeProgram, programRef, type Program } from '@chronolog-ledger/crl-ref'
import { escrow_v1, ESCROW_V1_REF } from '@chronolog-ledger/ledger-program'
import {
  consumedKey, executeTransition, LEDGER_STATE_FORMAT, LedgerState, ledgerTables, materializeOutputs, Rejection,
  requiredPredicates, type BatchContext, type EffectIntent, type LedgerStateJson, type Receipt,
} from '@chronolog-ledger/ledger-program'

/**
 * Stateless verification of one ledger transition over the ledger's authenticated tables.
 *
 * A witness opens, against the seven table roots `ledgerStateDigest` commits to, exactly the
 * entries the kernel reads and writes. A verifier holding only the pre-state digest re-executes the
 * kernel on that sparse state and recomputes the post-state digest. Chronolog owns heads, order,
 * finality and the log's state root, so none of them is part of a witness; the caller supplies the
 * fact's context (`BatchContext`) as every replica derives it. Effect intentions are not in the
 * seven tables (the reducer keys them by Chronolog's `ctx.effectId`); verification returns them in
 * the clear as the kernel decided them.
 */
const encode = (x: unknown) => encodeLedgerCbor(toCbor(x))
const format = 'chronolog-ledger-witness/v2'
const STATE_DIGEST = 'chronolog-ledger/state/v2'

/**
 * The seven ledger table roots in `ledgerStateDigest` order: objects, consumed, definitions,
 * supply, consumedExports, requests, receipts.
 */
export type LedgerStateRoots = readonly ProllyRoot[]

export interface TransitionWitness {
  format: typeof format
  roots: LedgerStateRoots
  consumedInputs: { objectProof: ProllyProof; consumedProof: ProllyProof }[]
  readOnlyObjects: ProllyProof[]
  definitions: ProllyProof[]
  supply: ProllyProof[]
  existingOutputs: { objectProof?: ProllyProof; consumedProof: ProllyProof }[]
  requestProof?: ProllyProof
  receiptProof?: ProllyProof
  consumedExportProofs?: ProllyProof[]
  /** Encoded programs of the predicates the transition requires, by sorted digest. */
  programs: Uint8Array[]
}

/** The pre-state a verifier trusts: the ledger's identity (not committed by the tables) and digest. */
export interface LedgerPreState {
  readonly logId: Bytes32
  readonly domainId: string
  readonly stateDigest: Bytes32
}

export type VerifyStepResult =
  | { ok: false; code: string; stage: number }
  | { ok: true; postStateDigest: Bytes32; txId: Bytes32; effects: EffectIntent[]; programRefs: Bytes32[]
      fuelUsed: bigint; witnessBytes: number }

/** The table roots of a ledger state, in `ledgerStateDigest` order. */
export function ledgerStateRoots(state: LedgerState): ProllyRoot[] {
  const t = ledgerTables(state)
  return [t.objects.root, t.consumed.root, t.definitions.root, t.supply.root, t.consumedExports.root,
    t.requests.root, t.receipts.root]
}

/** `ledgerStateDigest` from the seven roots alone. */
export function stateDigestOfRoots(roots: LedgerStateRoots): Bytes32 {
  if (!Array.isArray(roots) || roots.length !== 7) throw new TypeError('ledger state roots')
  for (const r of roots) if (r !== null) fixedBytes(r)
  return prefixedHash(STATE_DIGEST, encode(roots))
}

/** The pre-state digest a witness claims to open. */
export const witnessStateDigest = (w: TransitionWitness) => stateDigestOfRoots(w.roots)

/** Digest of a transition's effect intentions in kernel order (`chronolog-ledger/effects/v1`). */
export function effectsDigest(effects: readonly EffectIntent[]): Bytes32 {
  return prefixedHash('chronolog-ledger/effects/v1', encode(effects.map(e => [e.slot, e.topic, e.payload])))
}

export function encodeTransitionWitness(witness: TransitionWitness): Uint8Array {
  return encode(witness)
}

function unpack(v: CborVal): unknown {
  switch (v.tag) {
    case 'null': return null
    case 'array': return v.items.map(unpack)
    case 'map': return Object.fromEntries(Object.entries(asRecord(v)).map(([k, x]) => [k, unpack(x)]))
    default: return v.value
  }
}

/** Structural decoding only: `verifyStep` authenticates every opening. The bytes must be canonical. */
export function decodeTransitionWitness(raw: Uint8Array): TransitionWitness {
  const w = unpack(decodeLedgerCbor(raw)) as TransitionWitness
  if (w === null || typeof w !== 'object' || w.format !== format || !Array.isArray(w.roots) || w.roots.length !== 7 ||
      !Array.isArray(w.consumedInputs) || !Array.isArray(w.readOnlyObjects) || !Array.isArray(w.definitions) ||
      !Array.isArray(w.supply) || !Array.isArray(w.existingOutputs) || !Array.isArray(w.programs) ||
      !w.programs.every(p => p instanceof Uint8Array) || !equalBytes(encodeTransitionWitness(w), raw))
    throw new TypeError('invalid transition witness')
  return w
}

function access(intent: TransitionIntent) {
  const b = intent.body, id = txId(b)
  const refs = b.readOnlyRefs.flatMap(r => r.kind === 'object' ? [r.objectRef] : [])
  const exportIds = b.readOnlyRefs.flatMap(r => r.kind === 'certified-export' ? [r.certifiedExportId] : [])
  // Invalid successor indices and malformed output data fail during syntax
  // checking, before there is an output key to open. Preserve that rejection.
  let outputs: VersionedObject[] | undefined
  try { outputs = materializeOutputs(b, id) } catch (error) {
    if (!(error instanceof Rejection || error instanceof TypeError || error instanceof RangeError)) throw error
  }
  return { id, refs, exportIds, outputs: outputs ?? [], key: requestKey(b) }
}

function resourceKeys(intent: TransitionIntent, objects: readonly VersionedObject[]) {
  const { proposedOutputs, resourceDeltas } = intent.body
  const entries = [...objects, ...proposedOutputs].flatMap(o => o.resources)
  return [...new Set([...entries, ...resourceDeltas].map(r => toHex(r.resourceId)))].sort().map(fromHex)
}

function predicates(state: LedgerState, intent: TransitionIntent) {
  const inputs = intent.body.consumedInputs.flatMap(r => state.objects.get(toHex(r.objectId)) ?? [])
  const refs = requiredPredicates(state, intent.body, inputs)
  return [...new Set(refs.map(r => toHex(r.predicateRef[1])))].sort()
}

/** Open every entry the kernel reads or writes for `intent`, keyed by the intent and the objects it names. */
export function generateTransitionWitness(state: LedgerState, intent: TransitionIntent, ctx: BatchContext): TransitionWitness {
  const { id, refs, exportIds, outputs, key } = access(intent)
  const t = ledgerTables(state)
  const inputs = intent.body.consumedInputs
  const keys = resourceKeys(intent, [...inputs, ...refs].flatMap(r => state.objects.get(toHex(r.objectId)) ?? []))
  const programs = predicates(state, intent).flatMap(hash => {
    const p = hash === toHex(ESCROW_V1_REF[1]) ? escrow_v1 : ctx.programs?.get(hash)
    return p ? [encodeProgram(p)] : []
  })
  return structuredClone<TransitionWitness>({
    format, roots: ledgerStateRoots(state),
    consumedInputs: inputs.map(r => ({
      objectProof: t.objects.prove(r.objectId), consumedProof: t.consumed.prove(consumedKey(r)),
    })),
    readOnlyObjects: refs.map(r => t.objects.prove(r.objectId)),
    definitions: keys.map(k => t.definitions.prove(k)), supply: keys.map(k => t.supply.prove(k)),
    existingOutputs: outputs.map(o => ({
      ...(o.version === 0n && { objectProof: t.objects.prove(o.objectId) }),
      consumedProof: t.consumed.prove(consumedKey(o)),
    })),
    ...(key && { requestProof: t.requests.prove(key), receiptProof: t.receipts.prove(id) }),
    ...(exportIds.length && { consumedExportProofs: exportIds.map(k => t.consumedExports.prove(k)) }),
    programs,
  })
}

function check(condition: unknown, code = 'WITNESS_INCOMPLETE'): asserts condition {
  if (!condition) throw new Rejection(code)
}

/** A missing opening never means absent. Only keys opened here can be written. */
class OpenTable {
  private readonly proofs = new Map<string, ProllyProof>()
  constructor(readonly root: ProllyRoot, readonly domain: string) {}
  open(key: Uint8Array, proof?: ProllyProof) {
    check(proof && verifyProllyProof(this.root, proof, { expectedKey: key, expectedDomain: this.domain }))
    this.proofs.set(toHex(key), proof)
    return proof.valueBytes
  }
  update(table: StateTable, keys: readonly Uint8Array[]) {
    check(table.domain === this.domain)
    const unique = [...new Set(keys.map(k => toHex(k)))].map(fromHex)
    return updateTableRoot(this.root, this.domain, unique.map(key => {
      const proof = this.proofs.get(toHex(key))
      check(proof)
      return { proof, key, value: table.get(key) ?? null }
    }))
  }
}

function receiptOf(raw: Uint8Array): Receipt {
  const r = asRecord(decodeLedgerCbor(raw))
  return { txId: toHex(fixedBytes(expectTag(r.txId, 'bytes').value)),
    outcomeDigest: toHex(fixedBytes(expectTag(r.outcomeDigest, 'bytes').value)) }
}

let tableDomains: ReturnType<typeof ledgerTables> | undefined
const domainsOf = () => tableDomains ??= ledgerTables(new LedgerState(new Uint8Array(32), ''))

function verify(pre: LedgerPreState, w: TransitionWitness, intent: TransitionIntent,
    ctx: BatchContext & { maxWitnessBytes?: number }): VerifyStepResult {
  let witnessBytes: number
  try { witnessBytes = encodeTransitionWitness(w).length }
  catch (error) {
    if (error instanceof RangeError && error.message === 'CBOR byte cap') throw new Rejection('WITNESS_BUDGET_EXCEEDED')
    throw error
  }
  check(witnessBytes <= (ctx.maxWitnessBytes ?? MAX_CBOR_BYTES), 'WITNESS_BUDGET_EXCEEDED')
  check(w.format === format && equalBytes(stateDigestOfRoots(w.roots), fixedBytes(pre.stateDigest)),
    'ERR_PRESTATE_HEADER_MISMATCH')
  const b = intent.body, d = domainsOf()
  const [objRoot, consumedRoot, defRoot, supplyRoot, exportsRoot, requestRoot, receiptRoot] = w.roots as ProllyRoot[]
  const objects = new OpenTable(objRoot!, d.objects.domain)
  const consumed = new OpenTable(consumedRoot!, d.consumed.domain)
  const definitions = new OpenTable(defRoot!, d.definitions.domain)
  const supply = new OpenTable(supplyRoot!, d.supply.domain)
  const exportsTable = new OpenTable(exportsRoot!, d.consumedExports.domain)
  const requests = new OpenTable(requestRoot!, d.requests.domain)
  const receipts = new OpenTable(receiptRoot!, d.receipts.domain)
  const { id, refs, exportIds, outputs, key } = access(intent)

  // The sparse topic state the kernel runs on: authenticated table values, as stored.
  const sparse = {
    objects: {} as Record<string, string>, consumed: {} as Record<string, string>,
    definitions: {} as Record<string, string>, supply: {} as Record<string, string>,
    consumedExports: {} as Record<string, string>,
    requests: {} as Record<string, Receipt>, receipts: {} as Record<string, Receipt>,
  }
  if (key) {
    const raw = requests.open(key, w.requestProof)
    if (raw) sparse.requests[toHex(key)] = receiptOf(raw)
    const receipt = receipts.open(id, w.receiptProof)
    if (receipt) sparse.receipts[toHex(id)] = receiptOf(receipt)
  } else check(!w.requestProof && !w.receiptProof)

  // Genuine absence, stale versions and spent markers are passed to the kernel
  // so its rejection precedence is identical even on duplicate spends.
  const read: VersionedObject[] = []
  function readObject(ref: ObjectRef, proof: ProllyProof | undefined) {
    const raw = objects.open(ref.objectId, proof)
    if (raw) {
      const obj = decodeVersionedObject(raw)
      check(equalBytes(obj.objectId, ref.objectId) && obj.domainId === pre.domainId)
      sparse.objects[toHex(ref.objectId)] = toHex(raw)
      return obj
    }
  }
  function readMarker(ref: ObjectRef, proof: ProllyProof | undefined) {
    const k = consumedKey(ref), raw = consumed.open(k, proof)
    if (raw) sparse.consumed[toHex(k)] = toHex(raw)
  }
  check(w.consumedInputs.length === b.consumedInputs.length && w.readOnlyObjects.length === refs.length &&
    w.existingOutputs.length === outputs.length)
  for (const [i, r] of b.consumedInputs.entries()) {
    const p = w.consumedInputs[i]!
    const o = readObject(r, p.objectProof)
    if (o) read.push(o)
    readMarker(r, p.consumedProof)
  }
  refs.forEach((r, i) => {
    const o = readObject(r, w.readOnlyObjects[i])
    if (o) read.push(o)
  })
  const keys = resourceKeys(intent, read)
  let unknownResource = false
  check(keys.length === w.definitions.length && keys.length === w.supply.length)
  for (const [i, k] of keys.entries()) {
    const def = definitions.open(k, w.definitions[i]), bal = supply.open(k, w.supply[i])
    if (def === null && bal === null) {
      // Only a proved absence may drive a kernel unknown-resource rejection.
      unknownResource = true
      continue
    }
    check(def && bal)
    check(equalBytes(decodeResourceDescriptor(def).resourceId, k) && equalBytes(decodeSupplyRecord(bal).resourceId, k))
    sparse.definitions[toHex(k)] = toHex(def)
    sparse.supply[toHex(k)] = toHex(bal)
  }
  for (const [i, o] of outputs.entries()) {
    const p = w.existingOutputs[i]!
    if (o.version === 0n) readObject(o, p.objectProof)
    else check(!p.objectProof)
    readMarker(o, p.consumedProof)
  }
  if (exportIds.length) {
    check(w.consumedExportProofs && w.consumedExportProofs.length === exportIds.length)
    for (const [i, k] of exportIds.entries()) {
      const raw = exportsTable.open(k, w.consumedExportProofs[i])
      if (raw) sparse.consumedExports[toHex(k)] = toHex(raw)
    }
  } else check(!w.consumedExportProofs)

  // Height is not part of the digest; the kernel takes the transition's height from `ctx`.
  const json: LedgerStateJson = { format: LEDGER_STATE_FORMAT, height: 0, ...sparse, intentions: {} }
  const state = new LedgerState(fixedBytes(pre.logId), pre.domainId, json)
  const programs = new Map<string, Program>()
  const required = predicates(state, intent)
  check(w.programs.length === required.length)
  for (const [i, raw] of w.programs.entries()) {
    let p: Program
    try { p = decodeProgram(raw) } catch { throw new Rejection('CAS_HASH_MISMATCH') }
    const hash = toHex(programRef(p)[1])
    check(hash === required[i], 'CAS_HASH_MISMATCH')
    programs.set(hash, p)
  }
  const result = executeTransition(state, intent, { ...ctx, programs })
  if (!result.ok) return { ok: false, code: result.code, stage: result.stage }
  check(!unknownResource && outputs.length === result.outputs.length)

  // Coalesce predecessor deletion and successor creation into one final value.
  const t = ledgerTables(result.state)
  const objectKeys = [...b.consumedInputs.map(r => r.objectId), ...outputs.filter(o => o.version === 0n).map(o => o.objectId)]
  const supplyKeys = [...new Set(b.resourceDeltas.map(d => toHex(d.resourceId)))].map(fromHex)
  const exportWrites = exportIds.filter(k => !state.consumedExports.has(toHex(k)) && result.state.consumedExports.has(toHex(k)))
  const postStateDigest = stateDigestOfRoots([
    objects.update(t.objects, objectKeys), consumed.update(t.consumed, b.consumedInputs.map(consumedKey)), defRoot!,
    supply.update(t.supply, supplyKeys), exportsTable.update(t.consumedExports, exportWrites),
    requests.update(t.requests, key ? [key] : []), receipts.update(t.receipts, key ? [id] : []),
  ])
  return { ok: true, postStateDigest, txId: result.txId, effects: result.effects, programRefs: [...programs.keys()].map(fromHex),
    fuelUsed: result.fuelUsed, witnessBytes }
}

/**
 * Verify one transition against a trusted pre-state digest. The fact's context (height, time, fact
 * id, authority, attachments) comes from the caller, as every replica derives it from the Chronolog
 * fact. No ambient store, network, or clock is consulted. Stage 0 is proof failure.
 */
export function verifyStep(pre: LedgerPreState, witness: TransitionWitness, intent: TransitionIntent,
    ctx: BatchContext & { maxWitnessBytes?: number }): VerifyStepResult {
  try {
    return verify(pre, witness, intent, ctx)
  } catch (error) {
    if (error instanceof Rejection) return { ok: false, code: error.code, stage: 0 }
    if (error instanceof TypeError || error instanceof RangeError) return { ok: false, code: 'WITNESS_INCOMPLETE', stage: 0 }
    throw error
  }
}


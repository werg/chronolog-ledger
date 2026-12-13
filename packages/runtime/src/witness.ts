import {
  asRecord, decodeConsumedMarker, decodeLedgerCbor, decodeResourceDescriptor, decodeSupplyRecord,
  decodeVersionedObject, domainStateRoot, encodeDomainHeader, encodeLedgerCbor, encodeLedgerTopicState,
  equalBytes, expectTag, fixedBytes, FoldInterruptedError, fromHex, ledgerTopicDigest, MAX_CBOR_BYTES,
  record, requestKey, toCbor, toHex, txId, updateTableRoot, utf8, verifyProllyProof,
  type Bytes32, type CheckpointHeadsDetail, type DomainHeader, type LedgerTopicState, type ObjectRef,
  type OutboxRecord, type ProllyProof, type ProllyRoot, type StateTable, type TransitionIntent,
  type VersionedObject,
} from '@chronolog-ledger/core'
import {
  consumedKey, decodeProgram, encodeProgram, escrow_v1, ESCROW_V1_REF, executeTransition, headsRoot, LedgerState,
  materializeOutputs, programRef, Rejection, requiredPredicates, type BatchContext, type Program,
} from '@chronolog-ledger/crl-ref'

const ledger = utf8('ledger'), consumedExports = utf8('consumed-exports')
const encode = (x: unknown) => encodeLedgerCbor(toCbor(x))
const format = 'chronolog-ledger-witness/v1'

export interface TransitionWitness {
  format: typeof format
  domainHeader: DomainHeader
  headsDetail: CheckpointHeadsDetail
  ledgerTopicProof: ProllyProof
  ledgerTopicState: LedgerTopicState
  consumedExportsTopicProof?: ProllyProof
  consumedInputs: { objectProof: ProllyProof; consumedProof: ProllyProof }[]
  readOnlyObjects: ProllyProof[]
  definitions: ProllyProof[]
  supply: ProllyProof[]
  existingOutputs: { objectProof?: ProllyProof; consumedProof: ProllyProof }[]
  requestProof?: ProllyProof
  receiptProof?: ProllyProof
  consumedExportProofs?: ProllyProof[]
  topicHeadProof: ProllyProof
  authorHeadProof?: ProllyProof
  outboxProofs: ProllyProof[]
  programs: Uint8Array[]
}

export type VerifyStepResult =
  | { ok: false; code: string; stage: number }
  | { ok: true; postDomainStateRoot: Bytes32; txId: Bytes32; effects: OutboxRecord[]
      fuelUsed: bigint; witnessBytes: number }

export function encodeTransitionWitness(witness: TransitionWitness): Uint8Array {
  const { domainHeader, ledgerTopicState, ...fields } = witness
  return encodeLedgerCbor(record({
    ...asRecord(toCbor(fields)), domainHeader: encodeDomainHeader(domainHeader),
    ledgerTopicState: encodeLedgerTopicState(ledgerTopicState),
  }))
}

function access(intent: TransitionIntent, ctx: BatchContext) {
  const b = intent.body, id = txId(b)
  const refs = b.readOnlyRefs.flatMap(r => r.kind === 'object' ? [r.objectRef] : [])
  const exportIds = b.readOnlyRefs.flatMap(r => r.kind === 'certified-export' ? [r.certifiedExportId] : [])
  // Invalid successor indices and malformed output data fail during syntax
  // checking, before there is an output key to open. Preserve that rejection.
  let outputs: VersionedObject[] | undefined
  try { outputs = materializeOutputs(b, id) } catch (error) {
    if (!(error instanceof Rejection || error instanceof TypeError || error instanceof RangeError)) throw error
  }
  return { id, refs, exportIds, outputs: outputs ?? [], key: requestKey(b),
    author: ctx.principalId ?? b.requiredSigners[0] }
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

/** Dry-run the authoritative kernel on a fork. Reads are keyed by intent and
 * authenticated objects, and the actual effects determine the outbox writes. */
export function generateTransitionWitness(state: LedgerState, intent: TransitionIntent, ctx: BatchContext): TransitionWitness {
  const result = executeTransition(state, intent, ctx)
  const { id, refs, exportIds, outputs, key, author } = access(intent, ctx)
  const objects = state.objectsTable, consumed = state.consumedTable
  const definitions = state.definitionsTable, supply = state.supplyTable, topics = state.topicsTable
  const inputs = intent.body.consumedInputs
  const keys = resourceKeys(intent, [...inputs, ...refs].flatMap(r => state.objects.get(toHex(r.objectId)) ?? []))
  const programs = predicates(state, intent).flatMap(hash => {
    const p = hash === toHex(ESCROW_V1_REF[1]) ? escrow_v1 : ctx.programs?.get(hash)
    return p ? [encodeProgram(p)] : []
  })
  const exportsTable = state.consumedExportsTable
  return structuredClone<TransitionWitness>({
    format, domainHeader: state.domainHeader, headsDetail: state.headsDetail,
    ledgerTopicState: state.ledgerTopicState, ledgerTopicProof: topics.prove(ledger),
    consumedInputs: inputs.map(r => ({
      objectProof: objects.prove(r.objectId), consumedProof: consumed.prove(consumedKey(r)),
    })),
    readOnlyObjects: refs.map(r => objects.prove(r.objectId)),
    definitions: keys.map(k => definitions.prove(k)), supply: keys.map(k => supply.prove(k)),
    existingOutputs: outputs.map(o => ({
      ...(o.version === 0n && { objectProof: objects.prove(o.objectId) }),
      consumedProof: consumed.prove(consumedKey(o)),
    })),
    ...(key && { requestProof: state.requestsTable.prove(key), receiptProof: state.receiptsTable.prove(id) }),
    ...(exportIds.length && { consumedExportsTopicProof: topics.prove(consumedExports),
      consumedExportProofs: exportIds.map(k => exportsTable.prove(k)) }),
    topicHeadProof: state.topicHeadsTable.prove(ledger),
    ...(author && { authorHeadProof: state.authorHeadsTable.prove(author) }),
    outboxProofs: result.ok ? result.effects.map(e => state.outboxTable.prove(e.effectId)) : [],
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
    return this.commit(keys.map(key => [key, table.get(key) ?? null]))
  }
  commit(entries: [Uint8Array, Uint8Array | null][]) {
    return updateTableRoot(this.root, this.domain, entries.map(([key, value]) => {
      const proof = this.proofs.get(toHex(key))
      check(proof)
      return { proof, key, value }
    }))
  }
}

function verify(pre: Bytes32, w: TransitionWitness, intent: TransitionIntent,
    ctx: BatchContext & { maxWitnessBytes?: number }): VerifyStepResult {
  let witnessBytes: number
  try { witnessBytes = encodeTransitionWitness(w).length }
  catch (error) {
    if (error instanceof RangeError && error.message === 'CBOR byte cap') throw new Rejection('WITNESS_BUDGET_EXCEEDED')
    throw error
  }
  check(witnessBytes <= (ctx.maxWitnessBytes ?? MAX_CBOR_BYTES), 'WITNESS_BUDGET_EXCEEDED')
  const h = w.domainHeader, heads = w.headsDetail, b = intent.body
  check(w.format === format && equalBytes(domainStateRoot(h), fixedBytes(pre)), 'ERR_PRESTATE_HEADER_MISMATCH')
  check(equalBytes(encode(headsRoot(heads.topicLastOpsRoot, heads.authorLastOpsRoot)), encode(h.headsRoot)),
    'ERR_PRESTATE_HEADER_MISMATCH')
  const topics = new OpenTable(h.topicsRoot, 'domain/topics/v1')
  const digest = topics.open(ledger, w.ledgerTopicProof)
  check(digest && equalBytes(digest, encode(ledgerTopicDigest(w.ledgerTopicState))))
  const [objRoot, consumedRoot, defRoot, supplyRoot, allowances, nfts, outboxRoot] = w.ledgerTopicState
  const { id, refs, exportIds, outputs, key, author } = access(intent, ctx)
  const sparse = new LedgerState({ logId: h.logId, domainId: h.domainId, paramsRoot: h.paramsRoot })
  const objects = new OpenTable(objRoot, sparse.objectsTable.domain)
  const consumed = new OpenTable(consumedRoot, sparse.consumedTable.domain)
  const definitions = new OpenTable(defRoot, sparse.definitionsTable.domain)
  const supply = new OpenTable(supplyRoot, sparse.supplyTable.domain)
  const outbox = new OpenTable(outboxRoot, sparse.outboxTable.domain)
  const requests = new OpenTable(h.requestRoot, sparse.requestsTable.domain)
  const receipts = new OpenTable(h.receiptsRoot, sparse.receiptsTable.domain)
  const authors = new OpenTable(heads.authorLastOpsRoot, sparse.authorHeadsTable.domain)
  const topicHeads = new OpenTable(heads.topicLastOpsRoot, sparse.topicHeadsTable.domain)
  topicHeads.open(ledger, w.topicHeadProof)
  if (author) authors.open(author, w.authorHeadProof)
  else check(!w.authorHeadProof)
  if (key) {
    const raw = requests.open(key, w.requestProof)
    receipts.open(id, w.receiptProof)
    if (raw) {
      const r = asRecord(decodeLedgerCbor(raw))
      sparse.requests.set(toHex(key), { txId: fixedBytes(expectTag(r.txId, 'bytes').value),
        outcomeDigest: fixedBytes(expectTag(r.outcomeDigest, 'bytes').value) })
    }
  } else check(!w.requestProof && !w.receiptProof)

  // Genuine absence, stale versions and spent markers are passed to the kernel
  // so its rejection precedence is identical even on duplicate spends.
  function readObject(ref: ObjectRef, proof: ProllyProof) {
    const raw = objects.open(ref.objectId, proof)
    if (raw) {
      const obj = decodeVersionedObject(raw)
      check(equalBytes(obj.objectId, ref.objectId) && obj.domainId === h.domainId)
      sparse.objects.set(toHex(ref.objectId), obj)
    }
  }
  function readMarker(ref: ObjectRef, proof: ProllyProof) {
    const k = consumedKey(ref), raw = consumed.open(k, proof)
    if (raw) sparse.consumed.set(toHex(k), decodeConsumedMarker(raw))
  }
  check(w.consumedInputs.length === b.consumedInputs.length && w.readOnlyObjects.length === refs.length &&
    w.existingOutputs.length === outputs.length)
  for (const [i, r] of b.consumedInputs.entries()) {
    const p = w.consumedInputs[i]!
    readObject(r, p.objectProof)
    readMarker(r, p.consumedProof)
  }
  refs.forEach((r, i) => readObject(r, w.readOnlyObjects[i]!))
  const keys = resourceKeys(intent, [...sparse.objects.values()])
  let unknownResource = false
  check(keys.length === w.definitions.length && keys.length === w.supply.length)
  for (const [i, k] of keys.entries()) {
    const d = definitions.open(k, w.definitions[i]), s = supply.open(k, w.supply[i])
    if (d === null && s === null) {
      // Only a proved absence may drive a kernel unknown-resource rejection.
      unknownResource = true
      continue
    }
    check(d && s)
    const desc = decodeResourceDescriptor(d), balance = decodeSupplyRecord(s)
    check(equalBytes(desc.resourceId, k) && equalBytes(balance.resourceId, k))
    sparse.definitions.set(toHex(k), desc)
    sparse.supply.set(toHex(k), balance)
  }
  for (const [i, o] of outputs.entries()) {
    const p = w.existingOutputs[i]!
    if (o.version === 0n) readObject(o, p.objectProof!)
    else check(!p.objectProof)
    readMarker(o, p.consumedProof)
  }

  let exportsTable: OpenTable | undefined
  if (exportIds.length) {
    const raw = topics.open(consumedExports, w.consumedExportsTopicProof)
    const root = raw ? fixedBytes(expectTag(decodeLedgerCbor(raw), 'bytes').value) : null
    exportsTable = new OpenTable(root, sparse.consumedExportsTable.domain)
    check(w.consumedExportProofs && w.consumedExportProofs.length === exportIds.length)
    for (const [i, k] of exportIds.entries()) {
      const data = exportsTable.open(k, w.consumedExportProofs[i])
      if (data) {
        const r = asRecord(decodeLedgerCbor(data))
        sparse.consumedExports.set(toHex(k), {
          consumedTxId: fixedBytes(expectTag(r.consumedTxId, 'bytes').value),
          settledHeight: expectTag(r.settledHeight, 'uint').value,
          sourceLogId: fixedBytes(expectTag(r.sourceLogId, 'bytes').value),
          sourceDomainId: expectTag(r.sourceDomainId, 'text').value,
        })
      }
    }
  } else check(!w.consumedExportsTopicProof && !w.consumedExportProofs)

  const programs = new Map<string, Program>()
  const required = predicates(sparse, intent)
  check(w.programs.length === required.length)
  for (const [i, raw] of w.programs.entries()) {
    let p: Program
    try { p = decodeProgram(raw) } catch { throw new Rejection('CAS_HASH_MISMATCH') }
    const hash = toHex(programRef(p)[1])
    check(hash === required[i], 'CAS_HASH_MISMATCH')
    programs.set(hash, p)
  }
  const result = executeTransition(sparse, intent, { ...ctx, programs })
  if (!result.ok) {
    check(w.outboxProofs.length === 0)
    return { ok: false, code: result.code, stage: result.stage }
  }
  const next = result.state
  check(!unknownResource && outputs.length === result.outputs.length && w.outboxProofs.length === result.effects.length)
  result.effects.forEach((e, i) => outbox.open(e.effectId, w.outboxProofs[i]))

  // Coalesce predecessor deletion and successor creation into one final value.
  const objectKeys = [...b.consumedInputs.map(r => r.objectId),
    ...outputs.filter(o => o.version === 0n).map(o => o.objectId)]
  const supplyKeys = [...new Set(b.resourceDeltas.map(d => toHex(d.resourceId)))].map(fromHex)
  const ledgerState: LedgerTopicState = [
    objects.update(next.objectsTable, objectKeys),
    consumed.update(next.consumedTable, b.consumedInputs.map(consumedKey)), defRoot,
    supply.update(next.supplyTable, supplyKeys), allowances, nfts,
    outbox.update(next.outboxTable, result.effects.map(e => e.effectId)),
  ]
  const topicUpdates: [Uint8Array, Uint8Array][] = [[ledger, encode(ledgerTopicDigest(ledgerState))]]
  if (exportsTable) {
    const writes = exportIds.filter(k => !sparse.consumedExports.has(toHex(k)) && next.consumedExports.has(toHex(k)))
    if (writes.length) topicUpdates.push([consumedExports, encode(exportsTable.update(next.consumedExportsTable, writes))])
  }
  const postDomainStateRoot = domainStateRoot({
    ...h, topicsRoot: topics.commit(topicUpdates),
    headsRoot: headsRoot(topicHeads.update(next.topicHeadsTable, [ledger]),
      authors.update(next.authorHeadsTable, author ? [author] : [])),
    requestRoot: requests.update(next.requestsTable, key ? [key] : []),
    receiptsRoot: receipts.update(next.receiptsTable, key ? [id] : []),
  })
  return { ok: true, postDomainStateRoot, txId: result.txId, effects: result.effects,
    fuelUsed: result.fuelUsed, witnessBytes }
}

/** Authority and settlement metadata come from the verified BatchContext.
 * No ambient store, network, or clock is consulted. Stage 0 is proof failure. */
export function verifyStep(preDomainStateRoot: Bytes32, witness: TransitionWitness, intent: TransitionIntent,
    ctx: BatchContext & { maxWitnessBytes?: number }): VerifyStepResult {
  try {
    return verify(preDomainStateRoot, witness, intent, ctx)
  } catch (error) {
    if (error instanceof Rejection) return { ok: false, code: error.code, stage: 0 }
    if (error instanceof TypeError || error instanceof RangeError || error instanceof FoldInterruptedError)
      return { ok: false, code: 'WITNESS_INCOMPLETE', stage: 0 }
    throw error
  }
}

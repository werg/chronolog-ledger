import {
  asRecord, checkedUint, decodeLedgerCbor, decodeSettlementQC, encodeClaimBundle, encodeDomainHeader,
  encodeExecutionFrontier, encodeInputFrontier, encodeLedgerCbor, encodeLedgerTopicState, equalBytes,
  fixedBytes, record, text, toCbor, type CborVal, type CertifiedExport, type ClaimBundle,
  type CommitSignable, type DomainHeader, type ExecutionFrontier, type ExecutionSignable,
  type ReadinessSignable, type SettlementQC,
} from '@chronolog-ledger/core'
import { encode } from './certificates.js'
import { encodeTransitionWitness, type TransitionWitness } from './witness.js'

export type SettlementCborFrame =
  | { kind: 'commit-qc'; signable: CommitSignable; qc: SettlementQC }
  | { kind: 'readiness-qc'; signable: ReadinessSignable; qc: SettlementQC }
  | { kind: 'execution-qc'; signable: ExecutionSignable; qc: SettlementQC }
  | { kind: 'certified-export'; certifiedExport: CertifiedExport }

function check(condition: unknown): asserts condition {
  if (!condition) throw new TypeError('invalid settlement frame')
}

// A portable claim cannot carry verifier-local observations or policy context.
function portable(b: ClaimBundle, depth = 0) {
  check(depth <= 32 && b.schema === 'chronolog-claim-bundle/v1-draft' && Object.keys(b).length === (b.execution ? 7 : 6) &&
    Array.isArray(b.requiredDependencies) && Array.isArray(b.dependencyCommitments) &&
    b.requiredDependencies.length === b.dependencyCommitments.length)
  const { subject: s, artifacts: a } = b
  const cf = a.certifiedFrontier
  for (const dep of a.dependencyBundles ?? []) portable(dep, depth + 1)
  check(typeof s.domainId === 'string' && typeof s.bindingSealed === 'boolean' &&
    typeof s.stateOrValueRef.kind === 'string' && Object.keys(a).every(k => [
      'certifiedFrontier', 'stateWitnessCbor', 'proofReceipts', 'retentionAttestationsCbor',
      'daAnchorsCbor', 'conflictEvidenceCbor', 'dependencyBundles',
    ].includes(k)))
  for (const id of [s.logId, s.programHash, s.configHash, s.authorityRoot,
    s.stateOrValueRef.domainStateRoot, s.stateOrValueRef.claimedOutputDigest]) fixedBytes(id)
  if (s.contractHash !== null) fixedBytes(s.contractHash)
  checkedUint(s.epoch)
  checkedUint(s.authorityHeight)
  for (const f of [b.coverage, cf.inputFrontier, cf.execution?.executedInputFrontier]) {
    if (!f) continue
    check(!('signerBitmap' in f))
    encodeInputFrontier(f)
  }
  for (const input of [cf.inputCert, cf.execution?.executedInputCert]) {
    if (input?.kind === 'committee-quorum') {
      check(input.statementCbor instanceof Uint8Array && decodeSettlementQC(input.quorumCertCbor).qcKind === 'commit')
    }
  }
  if (a.proofReceipts !== undefined) {
    check(Array.isArray(a.proofReceipts))
    for (const receipt of a.proofReceipts) {
      check(Object.keys(receipt).length === 5 && typeof receipt.backendId === 'string' &&
        receipt.receiptCbor instanceof Uint8Array)
      fixedBytes(receipt.relationId)
      fixedBytes(receipt.publicJournalDigest)
      fixedBytes(receipt.receiptDigest)
    }
  }
  const cert = cf.execution?.executionCert
  if (cert?.kind === 'committee-exec-cert') {
    checkedUint(cert.atInputHeight)
    checkedUint(cert.signedAtHeight)
    check(decodeSettlementQC(cert.quorumCertCbor).qcKind === 'execution')
  } else if (cert?.kind === 'validity-proof') {
    check(Object.keys(cert).length === 6 && typeof cert.backendId === 'string' && cert.receiptCbor instanceof Uint8Array)
    fixedBytes(cert.relationId)
    fixedBytes(cert.verifierDigest)
    fixedBytes(cert.imageDigest)
  }
}

// Reject extra fields (in particular participation) even on structurally
// assignable TypeScript objects, before hashing or sending a statement.
const fields = {
  'commit-qc': ['contractHash', 'committeeConfigHash', 'epoch', 'height', 'statementHash',
    'inputFrontierHash', 'predecessorHash'],
  'readiness-qc': ['predecessorContractHash', 'successorContractHash', 'successorCommitteeConfigHash',
    'successorEpoch', 'activationHeight', 'transitionStatementHash'],
  'execution-qc': ['contractHash', 'committeeConfigHash', 'epoch', 'atInputHeight', 'signedAtHeight',
    'executedInputFrontierHash', 'executionFrontierHash', 'domainStateRoot'],
}
const integers = new Set(['epoch', 'height', 'successorEpoch', 'activationHeight', 'atInputHeight', 'signedAtHeight'])

function validate(frame: SettlementCborFrame) {
  if (frame.kind === 'certified-export') {
    const { core, exportId, payload, opening, claimBundle } = frame.certifiedExport
    check(Object.keys(frame).length === 2 && Object.keys(frame.certifiedExport).length === 5 &&
      Object.keys(opening).length === 4 && Object.keys(core).length === 13 && core.format === 'chronolog-certified-export/v1' &&
      (core.sourceTable === 'outbox' || core.sourceTable === 'objects') &&
      typeof core.sourceDomainId === 'string' && typeof core.sourceTopic === 'string' &&
      typeof core.claimType === 'string' && typeof core.singleUse === 'boolean' &&
      core.stateKey instanceof Uint8Array && (payload === null || payload instanceof Uint8Array))
    fixedBytes(exportId)
    fixedBytes(core.sourceLogId)
    fixedBytes(core.payloadDigest)
    if (core.documentDigest !== null) fixedBytes(core.documentDigest)
    if (core.documentRef !== null) {
      check(core.documentRef.length === 2 && core.documentRef[0] === 'cas')
      fixedBytes(core.documentRef[1])
    }
    if (core.targetAudience !== null) {
      const { targetLogId, targetDomainId } = core.targetAudience
      if (targetLogId !== null) fixedBytes(targetLogId)
      check(targetDomainId === null || typeof targetDomainId === 'string')
    }
    if (core.expiresAtMs !== null) checkedUint(core.expiresAtMs)
    if (payload) decodeLedgerCbor(payload, 16384)
    for (const proof of [opening.topicProof, opening.stateProof]) {
      check(proof.keyMode === 'hash-keyed' && typeof proof.domain === 'string' &&
        proof.key instanceof Uint8Array && Array.isArray(proof.leaves) &&
        (proof.kind === 'inclusion' ? proof.valueBytes instanceof Uint8Array :
          proof.kind === 'absence' && proof.valueBytes === null))
      for (const [k, d] of proof.leaves) {
        check(k instanceof Uint8Array)
        fixedBytes(d)
      }
    }
    check(!!claimBundle.execution &&
      claimBundle.coverage.kind === 'settlement-batch' && !!claimBundle.artifacts.certifiedFrontier.execution &&
      claimBundle.subject.stateOrValueRef.kind === 'certified-export')
    fixedBytes(claimBundle.subject.stateOrValueRef.exportId)
    portable(claimBundle)
    return
  }
  check(Object.hasOwn(fields, frame.kind) && Object.keys(frame).length === 3)
  const { signable: s, qc } = frame
  const keys = fields[frame.kind]
  check(typeof s.domainId === 'string' && Object.keys(s).length === keys.length + 2)
  fixedBytes(s.logId)
  for (const k of keys) {
    const value = Reflect.get(s, k)
    if (integers.has(k)) checkedUint(value)
    else if (k !== 'predecessorHash' || value !== null) fixedBytes(value)
  }
  const parsed = decodeSettlementQC(encode(qc))
  check(frame.kind === parsed.qcKind + '-qc' &&
    equalBytes(parsed.committeeConfigHash, 'successorEpoch' in s ? s.successorCommitteeConfigHash : s.committeeConfigHash))
  let count = 0
  for (let b of parsed.signerBitmap) for (; b; b &= b - 1) count++
  check(count > 0 && count === parsed.signatures.length && parsed.signatures.every(sig => sig.length === 3309))
}

/** Dedicated binary attachment. Committee-dependent checks belong to the recipient. */
export function encodeSettlementCborFrame(frame: SettlementCborFrame): Uint8Array {
  validate(frame)
  if (frame.kind !== 'certified-export') return encode(frame)
  const { core, exportId, payload, opening: o, claimBundle } = frame.certifiedExport
  return encodeLedgerCbor(record({ kind: text(frame.kind), certifiedExport: record({
    core: toCbor(core), exportId: toCbor(exportId), payload: toCbor(payload), claimBundle: encodeClaimBundle(claimBundle),
    opening: record({ domainHeader: encodeDomainHeader(o.domainHeader), ledgerTopicState: encodeLedgerTopicState(o.ledgerTopicState),
      topicProof: toCbor(o.topicProof), stateProof: toCbor(o.stateProof) }),
  }) }))
}

function unpack(v: CborVal): unknown {
  switch (v.tag) {
    case 'null': return null
    case 'array': return v.items.map(unpack)
    case 'map': return Object.fromEntries(Object.entries(asRecord(v)).map(([k, x]) => [k, unpack(x)]))
    default: return v.value
  }
}

function execution(tuple: unknown): ExecutionFrontier {
  check(Array.isArray(tuple) && tuple.length === 3)
  const [inputFrontierHash, domainStateRoot, statementFuelUsed] = tuple
  const e = { inputFrontierHash, domainStateRoot, statementFuelUsed }
  encodeExecutionFrontier(e)
  return e
}

function restoreBundle(b: ClaimBundle): ClaimBundle {
  const { artifacts: a } = b, cf = a.certifiedFrontier, x = cf.execution
  return { ...b, ...(b.execution && { execution: execution(b.execution) }), artifacts: { ...a,
    ...(a.dependencyBundles && { dependencyBundles: a.dependencyBundles.map(restoreBundle) }),
    certifiedFrontier: { ...cf, ...(x && { execution: { ...x, executionFrontier: execution(x.executionFrontier) } }) },
  } }
}

function header(tuple: unknown): DomainHeader {
  check(Array.isArray(tuple) && tuple.length === 9 && typeof tuple[1] === 'string')
  const [logId, domainId, paramsRoot, topicsRoot, prefixBindingsRoot, headsRoot, sealsRoot, requestRoot, receiptsRoot] = tuple
  return { logId, domainId, paramsRoot, topicsRoot, prefixBindingsRoot, headsRoot, sealsRoot, requestRoot, receiptsRoot }
}

/** Restore the fixed header tuple. Only verifyStep authenticates the openings. */
export function decodeTransitionWitness(raw: Uint8Array): TransitionWitness {
  const witness = unpack(decodeLedgerCbor(raw)) as TransitionWitness
  const restored = { ...witness, domainHeader: header(witness.domainHeader) }
  check(equalBytes(encodeTransitionWitness(restored), raw))
  return restored
}

/** Structural decoding only. A decoded export is still untrusted portable evidence. */
export function decodeSettlementCborFrame(raw: Uint8Array): SettlementCborFrame {
  const frame = unpack(decodeLedgerCbor(raw)) as SettlementCborFrame
  if (frame.kind === 'certified-export') {
    const obj = frame.certifiedExport
    frame.certifiedExport = { ...obj, claimBundle: restoreBundle(obj.claimBundle),
      opening: { ...obj.opening, domainHeader: header(obj.opening.domainHeader) } }
  }
  check(equalBytes(encodeSettlementCborFrame(frame), raw))
  return frame
}

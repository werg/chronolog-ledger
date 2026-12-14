import {
  committeeConfigHash, decodeSettlementQC, encodeLedgerCbor, encodeSignedBilateralAgreement,
  encodeTransitionIntent, equalBytes, executionAttestationPreimage, executionFrontierHash,
  checkedUint, fixedBytes, inputFrontierHash, settlementCommitPreimage, sha256, toCbor, verifyInputQC,
  validateCommitteeConfig, verifySettlementQC, type Bytes32, type CommitteeConfig, type ExecutionCertification,
  type CommitSignable, type ExecutionSignable, type ReadinessSignable,
  type ExecutionFrontier, type InputCertification, type SettlementBatchInput, type SettlementQC,
  type SignatureVerifier, type VerifiedFact,
} from '@chronolog-ledger/core'
import { Rejection } from '@chronolog-ledger/crl-ref'

export const encode = (value: unknown) => encodeLedgerCbor(toCbor(value))
export const digest = (value: unknown) => sha256(encode(value))

export function requireRule(condition: unknown, code: string): asserts condition {
  if (!condition) throw new Rejection(code)
}

/** The QC commits to fact IDs. Bind all execution-relevant attachments before folding or replay. */
export function ledgerFactId(fact: Omit<VerifiedFact, 'factId'>): Bytes32 {
  return digest([
    fixedBytes(fact.principalId), fact.authorTime, fact.payload ?? null,
    fact.intent ? encodeLedgerCbor(encodeTransitionIntent(fact.intent)) : null,
    (fact.agreements ?? []).map(a => encodeLedgerCbor(encodeSignedBilateralAgreement(a))),
    fact.exports ?? [],
  ])
}

export function ledgerFact(fact: Omit<VerifiedFact, 'factId'>): VerifiedFact {
  return structuredClone({ ...fact, factId: ledgerFactId(fact) })
}

export function verifyLedgerFact(fact: VerifiedFact): boolean {
  return equalBytes(fact.factId, ledgerFactId(fact))
}

/** A decision service may supply encoded QCs directly or sign the exact post-decision transcript. */
export type QuorumSigner = (kind: 'commit' | 'execution', preimage: Bytes32) => Uint8Array
export type CertificateSource = Uint8Array | QuorumSigner

export function encodeQuorumCertificate(committee: CommitteeConfig, qcKind: SettlementQC['qcKind'],
    sign: (principal: Bytes32) => Uint8Array | undefined): Uint8Array {
  const signerBitmap = new Uint8Array(Math.ceil(committee.members.length / 8))
  const signatures: Uint8Array[] = []
  committee.members.forEach(({ principalId }, i) => {
    const signature = sign(new Uint8Array(principalId))
    if (signature) {
      signerBitmap[i >> 3] = signerBitmap[i >> 3]! | (1 << (i & 7))
      signatures.push(fixedBytes(signature, 3309))
    }
  })
  return encode({ format: 'chronolog-settlement-qc/v1', qcKind, committeeConfigHash: committeeConfigHash(committee),
    signerBitmap, signatures } satisfies SettlementQC)
}

export interface CommitteeBinding {
  committee: CommitteeConfig
  verifySignature: SignatureVerifier
}

export function commitSignable(f: SettlementBatchInput, committee: CommitteeConfig): CommitSignable {
  const { logId, domainId, contractHash, epoch, height, statementHash, predecessorHash } = f
  return { logId, domainId, contractHash, epoch, height, statementHash,
    predecessorHash, committeeConfigHash: committeeConfigHash(committee), inputFrontierHash: inputFrontierHash(f) }
}

export function certifyInput(f: SettlementBatchInput, source: CertificateSource, binding: CommitteeBinding) {
  const { committee, verifySignature } = binding
  const preimage = settlementCommitPreimage(commitSignable(f, committee))
  const raw = new Uint8Array(typeof source === 'function' ? source('commit', preimage) : source)
  const result = verifyInputQC(f, raw, committee, verifySignature)
  if (!result.ok) throw new Rejection(result.code)
  const inputCert = { kind: 'committee-quorum', statementCbor: encode(f), quorumCertCbor: raw } satisfies InputCertification
  const faultModel = { kind: 'bft-qc' as const, committeeConfigHash: committeeConfigHash(committee),
    quorumWeight: result.signedWeight, totalWeight: result.totalWeight }
  return { inputCert, faultModel }
}

export interface ExportOptions {
  executionQC?: CertificateSource
  signedAtHeight?: bigint
}

export function executionSignable(f: SettlementBatchInput, e: ExecutionFrontier, committee: CommitteeConfig,
    signedAtHeight = f.height): ExecutionSignable {
  const { logId, domainId, contractHash, epoch, height } = f
  return { logId, domainId, contractHash, epoch, committeeConfigHash: committeeConfigHash(committee),
    atInputHeight: height, signedAtHeight, executedInputFrontierHash: e.inputFrontierHash,
    executionFrontierHash: executionFrontierHash(e), domainStateRoot: e.domainStateRoot }
}

export function certifyExecution(f: SettlementBatchInput, e: ExecutionFrontier, opts: ExportOptions,
    binding: CommitteeBinding): ExecutionCertification {
  const source = opts.executionQC
  if (!source) return { kind: 'none' }
  const { logId, domainId, contractHash, epoch, height } = f
  const { committee, verifySignature } = binding
  const signable = executionSignable(f, e, committee, opts.signedAtHeight)
  const { signedAtHeight } = signable
  const raw = new Uint8Array(typeof source === 'function' ? source('execution', executionAttestationPreimage(signable)) : source)
  const result = verifySettlementQC(signable, decodeSettlementQC(raw), committee,
    { logId, domainId, contractHash, epoch, height, signedAtHeight, verifySignature })
  if (!result.ok) throw new Rejection(result.code)
  return { kind: 'committee-exec-cert', atInputHeight: height, signedAtHeight, quorumCertCbor: raw }
}

export interface EpochRollover {
  successor: CommitteeConfig
  readinessQC: Uint8Array
}

/** The simulator changes only the roster. All economic rules are inherited
 * from the sealed predecessor contract. Activation is the very next height. */
export function successorContract(contractHash: Bytes32, epoch: bigint, height: bigint, successor: CommitteeConfig) {
  const valid = validateCommitteeConfig(successor)
  if (!valid.ok) throw new Rejection(valid.code)
  return {
    predecessorContractHash: fixedBytes(contractHash), successorEpoch: checkedUint(epoch + 1n),
    activationHeight: checkedUint(height + 1n), successorCommitteeConfigHash: committeeConfigHash(successor),
    committee: successor, orderingMode: 'settled-sequence', closedEnvironment: true,
    prefixProtection: 'all-certified-prefixes',
  } as const
}

export function readinessSignable(f: SettlementBatchInput, successor: CommitteeConfig): ReadinessSignable {
  const contract = successorContract(f.contractHash, f.epoch, f.height, successor)
  return { logId: f.logId, domainId: f.domainId, predecessorContractHash: f.contractHash,
    successorContractHash: digest(contract), successorCommitteeConfigHash: contract.successorCommitteeConfigHash,
    successorEpoch: contract.successorEpoch, activationHeight: contract.activationHeight,
    transitionStatementHash: f.statementHash }
}

export function verifyReadiness(f: SettlementBatchInput, rollover: EpochRollover, verifySignature: SignatureVerifier) {
  const s = readinessSignable(f, rollover.successor)
  const result = verifySettlementQC(s, decodeSettlementQC(rollover.readinessQC), rollover.successor, {
    logId: f.logId, domainId: f.domainId, contractHash: s.successorContractHash,
    epoch: s.successorEpoch, height: s.activationHeight, verifySignature,
  })
  if (!result.ok) throw new Rejection(result.code)
  return s
}

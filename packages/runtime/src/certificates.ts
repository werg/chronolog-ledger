import {
  committeeConfigHash, decodeSettlementQC, encodeLedgerCbor, encodeSignedBilateralAgreement,
  encodeTransitionIntent, equalBytes, executionAttestationPreimage, executionFrontierHash,
  fixedBytes, inputFrontierHash, settlementCommitPreimage, sha256, toCbor, verifyInputQC,
  verifySettlementQC, type Bytes32, type CommitteeConfig, type ExecutionCertification,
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

export function certifyInput(f: SettlementBatchInput, source: CertificateSource, binding: CommitteeBinding) {
  const { logId, domainId, contractHash, epoch, height, statementHash, predecessorHash } = f
  const { committee, verifySignature } = binding
  const preimage = settlementCommitPreimage({ logId, domainId, contractHash, epoch, height, statementHash,
    predecessorHash, committeeConfigHash: committeeConfigHash(committee), inputFrontierHash: inputFrontierHash(f) })
  const raw = new Uint8Array(typeof source === 'function' ? source('commit', preimage) : source)
  const result = verifyInputQC(f, raw, committee, verifySignature)
  if (!result.ok) throw new Rejection(result.code)
  const inputCert = { kind: 'committee-quorum', statementCbor: encode(f), quorumCertCbor: raw } satisfies InputCertification
  const faultModel = { kind: 'tendermint-bft' as const, quorumWeight: result.signedWeight, totalWeight: result.totalWeight }
  return { inputCert, faultModel }
}

export interface ExportOptions {
  executionQC?: CertificateSource
  signedAtHeight?: bigint
}

export function certifyExecution(f: SettlementBatchInput, e: ExecutionFrontier, opts: ExportOptions,
    binding: CommitteeBinding): ExecutionCertification {
  const source = opts.executionQC
  if (!source) return { kind: 'none' }
  const { logId, domainId, contractHash, epoch, height } = f
  const { committee, verifySignature } = binding
  const signedAtHeight = opts.signedAtHeight ?? height
  const signable = { logId, domainId, contractHash, epoch, committeeConfigHash: committeeConfigHash(committee),
    atInputHeight: height, signedAtHeight, executedInputFrontierHash: e.inputFrontierHash,
    executionFrontierHash: executionFrontierHash(e), domainStateRoot: e.domainStateRoot }
  const raw = new Uint8Array(typeof source === 'function' ? source('execution', executionAttestationPreimage(signable)) : source)
  const result = verifySettlementQC(signable, decodeSettlementQC(raw), committee,
    { logId, domainId, contractHash, epoch, height, signedAtHeight, verifySignature })
  if (!result.ok) throw new Rejection(result.code)
  return { kind: 'committee-exec-cert', atInputHeight: height, signedAtHeight, quorumCertCbor: raw }
}

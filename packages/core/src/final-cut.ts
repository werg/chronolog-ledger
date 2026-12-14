import {
  computeGenesisLogId, decodeKernelCbor, hexToBytes, parseCasRef, type DomainLogGenesis,
} from '@chronolog/peer-session'
import type { ContentAddressedStore } from '@chronolog/peer-session/kernel'
import {
  finalityCertificateRef, readFinalityCertificate, verifyFinalityCertificate,
  type FinalityCertificate, type FinalityVerdict,
} from './chronolog-finality/finality-certificate.js'
import type { Bytes32, FinalCutInput } from './types.js'

/**
 * What a `FinalCutInput` states, every value derived from its Chronolog finality certificate and
 * stored nowhere else (Spec 02). Only the authored-order lane is a final cut here: a certificate of
 * another lane throws `TypeError('final-cut:lane')`.
 */
export interface FinalCut {
  /** `certificate.cut.finalThroughMs`. */
  readonly finalThroughMs: bigint
  /** `finalityCertificateRef(certificate)`, as 32 bytes. */
  readonly statementHash: Bytes32
  /** `certificate.start.verifierStateRoot` (the previous certificate's end), or null from the genesis. */
  readonly predecessorHash: Bytes32 | null
  /** The accepted set's root (`certificate.decided.accepted`). */
  readonly inputCommitment: Bytes32
  /** `certificate.decided.count.accepted`. */
  readonly factCount: bigint
  /** The authority domain's certificate ref (`certificate.authority`), or null for the authority domain. */
  readonly authorityStatementHash: Bytes32 | null
}

const refBytes = (ref: string): Bytes32 => hexToBytes(parseCasRef(ref))

export function certificateRefBytes(certificate: FinalityCertificate): Bytes32 {
  return refBytes(finalityCertificateRef(certificate))
}

export function finalCutOf(f: FinalCutInput): FinalCut {
  const c = f.certificate
  if (c.cut.lane !== 'authored-order') throw new TypeError('final-cut:lane')
  return {
    finalThroughMs: BigInt(c.cut.finalThroughMs),
    statementHash: certificateRefBytes(c),
    predecessorHash: c.start === null ? null : refBytes(c.start.verifierStateRoot),
    inputCommitment: refBytes(c.decided.accepted),
    factCount: BigInt(c.decided.count.accepted),
    authorityStatementHash: c.authority === null ? null : refBytes(c.authority),
  }
}

/** A certificate Chronolog's verifier accepted, with the log its genesis names and its authority cut. */
export interface VerifiedFinalCut {
  readonly logId: Bytes32
  readonly domainId: string
  readonly verdict: FinalityVerdict
  /** The authority certificate's cut (author-time ms), or null when the certificate is the authority domain's. */
  readonly authorityCutMs: bigint | null
}
/** Verified certificates by ref (`finalityCertificateRef`), as `verifyFinalCuts` returns them. */
export type VerifiedFinalCuts = ReadonlyMap<string, VerifiedFinalCut>

/**
 * Run Chronolog's finality verifier (`verifyFinalityCertificate`, async over the CAS holding the
 * certificate's genesis, facts, evidence and decided sets) on every input, keyed by certificate ref.
 * A certificate that does not verify throws `FINALITY_CERTIFICATE_*`. The synchronous evidence path
 * (`verifyCertifiedExport`) takes the result as `env.finalCuts` and refuses any final-cut input whose
 * certificate is not in it.
 */
export async function verifyFinalCuts(inputs: Iterable<FinalCutInput>, cas: ContentAddressedStore): Promise<Map<string, VerifiedFinalCut>> {
  const out = new Map<string, VerifiedFinalCut>()
  for (const f of inputs) {
    const ref = finalityCertificateRef(f.certificate)
    if (out.has(ref)) continue
    const verdict = await verifyFinalityCertificate(f.certificate, cas)
    const genesis = await cas.get(parseCasRef(f.certificate.genesis), 'any')
    if (genesis === null) throw new Error('FINALITY_CERTIFICATE_INVALID:missing-genesis')
    const logId = hexToBytes(computeGenesisLogId(decodeKernelCbor(genesis.bytes) as DomainLogGenesis))
    let authorityCutMs: bigint | null = null
    if (f.certificate.authority !== null) {
      const cut = (await readFinalityCertificate(cas, f.certificate.authority)).cut
      if (cut.lane !== 'authored-order') throw new Error('FINALITY_CERTIFICATE_UNSUPPORTED:settled-sequence')
      authorityCutMs = BigInt(cut.finalThroughMs)
    }
    out.set(ref, { logId, domainId: f.certificate.domain, verdict, authorityCutMs })
  }
  return out
}

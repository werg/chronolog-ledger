import {
  computeGenesisLogId, decodeKernelCbor, finalityCertificateRef, hexToBytes, parseCasRef, readFinalityCertificate, verifyFinalityCertificate,
  type DomainLogGenesis, type FinalityCertificate, type FinalityVerdict, type SequenceCertificate,
} from '@chronolog/peer-session'
import type { ContentAddressedStore } from '@chronolog/peer-session/kernel'
import type { Bytes32, FinalCutInput } from './types.js'

/**
 * What a `FinalCutInput` states, every value derived from its Chronolog finality certificate and
 * stored nowhere else (Spec 02), except the time of a `settled-sequence` cut (`settledAtMs`). An input
 * whose ordering mode is not its certificate's lane, or that states such a time where none belongs,
 * throws `TypeError('final-cut:lane')`.
 */
export interface FinalCut {
  /** `certificate.cut.finalThroughMs`, or on the `settled-sequence` lane the last settled batch's time. */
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
  const c = f.certificate, sequence = c.cut.lane === 'settled-sequence'
  if (f.orderingMode !== (sequence ? 'settled-sequence' : 'authored-crdt') || (f.settledAtMs !== undefined) !== sequence) throw new TypeError('final-cut:lane')
  return {
    finalThroughMs: c.cut.lane === 'authored-order' ? BigInt(c.cut.finalThroughMs) : f.settledAtMs!,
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
  /** The cut's time: `finalThroughMs`, or on the `settled-sequence` lane the last settled batch's. */
  readonly throughMs: bigint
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
    out.set(ref, { logId, domainId: f.certificate.domain, verdict, throughMs: await cutTime(f.certificate, cas), authorityCutMs })
  }
  return out
}

/** The time of a verified certificate's cut. */
async function cutTime({ cut, evidence }: FinalityCertificate, cas: ContentAddressedStore): Promise<bigint> {
  if (cut.lane === 'authored-order') return BigInt(cut.finalThroughMs)
  for (const ref of [...evidence].reverse()) {
    const node = await cas.get(parseCasRef(ref), 'any')
    const batch = node && (decodeKernelCbor(node.bytes) as SequenceCertificate).batch
    if (batch?.height === cut.height) return BigInt(batch.atMs)
  }
  throw new Error('FINALITY_CERTIFICATE_INVALID:missing-evidence')
}

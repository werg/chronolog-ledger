import { type FinalityCertificate, type FinalityVerdict } from '@chronolog/peer-session';
import type { ContentAddressedStore } from '@chronolog/peer-session/kernel';
import type { Bytes32, FinalCutInput } from './types.js';
/**
 * What a `FinalCutInput` states, every value derived from its Chronolog finality certificate and
 * stored nowhere else (Spec 02), except the time of a `settled-sequence` cut (`settledAtMs`). An input
 * whose ordering mode is not its certificate's lane, or that states such a time where none belongs,
 * throws `TypeError('final-cut:lane')`.
 */
export interface FinalCut {
    /** `certificate.cut.finalThroughMs`, or on the `settled-sequence` lane the last settled batch's time. */
    readonly finalThroughMs: bigint;
    /** `finalityCertificateRef(certificate)`, as 32 bytes. */
    readonly statementHash: Bytes32;
    /** `certificate.start.verifierStateRoot` (the previous certificate's end), or null from the genesis. */
    readonly predecessorHash: Bytes32 | null;
    /** The accepted set's root (`certificate.decided.accepted`). */
    readonly inputCommitment: Bytes32;
    /** `certificate.decided.count.accepted`. */
    readonly factCount: bigint;
    /** The authority domain's certificate ref (`certificate.authority`), or null for the authority domain. */
    readonly authorityStatementHash: Bytes32 | null;
}
export declare function certificateRefBytes(certificate: FinalityCertificate): Bytes32;
export declare function finalCutOf(f: FinalCutInput): FinalCut;
/** A certificate Chronolog's verifier accepted, with the log its genesis names and its authority cut. */
export interface VerifiedFinalCut {
    readonly logId: Bytes32;
    readonly domainId: string;
    readonly verdict: FinalityVerdict;
    /** The cut's time: `finalThroughMs`, or on the `settled-sequence` lane the last settled batch's. */
    readonly throughMs: bigint;
    /** The authority certificate's cut (author-time ms), or null when the certificate is the authority domain's. */
    readonly authorityCutMs: bigint | null;
}
/** Verified certificates by ref (`finalityCertificateRef`), as `verifyFinalCuts` returns them. */
export type VerifiedFinalCuts = ReadonlyMap<string, VerifiedFinalCut>;
/**
 * Run Chronolog's finality verifier (`verifyFinalityCertificate`, async over the CAS holding the
 * certificate's genesis, facts, evidence and decided sets) on every input, keyed by certificate ref.
 * A certificate that does not verify throws `FINALITY_CERTIFICATE_*`. The synchronous evidence path
 * (`verifyCertifiedExport`) takes the result as `env.finalCuts` and refuses any final-cut input whose
 * certificate is not in it.
 */
export declare function verifyFinalCuts(inputs: Iterable<FinalCutInput>, cas: ContentAddressedStore): Promise<Map<string, VerifiedFinalCut>>;

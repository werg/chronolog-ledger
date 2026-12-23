import { type AnchorPolicy, type Bytes32, type CommitteeConfig, type ExecutionSignable } from '../../core/src/index.js';
import { type CertifiedState, type LedgerState } from '../../ledger-program/src/index.js';
import { type SequencePolicy } from '@chronolog/peer-session';
import { type LedgerSession } from './ledger-session.js';
/** A fact of the final cut as anchors list it. */
export interface CutFact {
    readonly id: string;
    readonly authorTime: number;
}
/** The final cut as one hash: log, domain, cut time and the accepted facts at or before it, in authored order. */
export declare function cutHash(logId: string, domain: string, throughMs: number, facts: readonly CutFact[]): Bytes32;
/** The members who order a `settled-sequence` domain, as the committee that attests its states. */
export declare const sequenceCommittee: (policy: SequencePolicy) => CommitteeConfig;
/** What a committee member may sign about its ledger, and what it derived that from. */
export interface FinalState {
    readonly attestation: ExecutionSignable;
    /** The tables at the cut. */
    readonly state: LedgerState;
    readonly checkpoint: Uint8Array;
    /** The facts at the cut; on the `settled-sequence` lane empty, since the batch certificates name them. */
    readonly facts: readonly CutFact[];
}
/**
 * The final state of `replica`'s ledger as `committee` attests it, from the member's own fold alone,
 * or null while there is none. Members at the same final cut derive the same attestation, so each
 * compares what it is asked to sign with its own.
 *
 * A domain final by anchors is decided again under `policy`; its cut is hashed (`cutHash`). On the
 * `settled-sequence` lane the certificates already say what is settled: the attestation names the last
 * batch's digest, which commits to every batch before it, and that batch's time.
 */
export declare function finalState(replica: LedgerSession, committee: CommitteeConfig, policy?: AnchorPolicy): Promise<FinalState | null>;
export interface AttestationSignature {
    readonly signer: Uint8Array;
    readonly signature: Uint8Array;
}
export declare const signAttestation: (key: {
    readonly publicKey: Uint8Array;
    readonly signingSeed: Uint8Array;
}, attestation: ExecutionSignable) => AttestationSignature;
/** The attestation with the signatures collected so far; whoever relies on it checks that their weight suffices. */
export declare const certifyState: (committee: CommitteeConfig, attestation: ExecutionSignable, signatures: readonly AttestationSignature[]) => CertifiedState;

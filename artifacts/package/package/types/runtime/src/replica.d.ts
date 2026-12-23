/**
 * Ledgers on replicas this process holds itself, without an app session or a log service: new logs,
 * hostless replicas and starting one from a checkpoint.
 */
import { buildLogGenesis, LogSession, type AuthorityAssertion, type DomainLogGenesis, type DomainOptions, type SequencePolicy, type SettlementPolicy } from '@chronolog/peer-session';
import { type BytesStore } from '@chronolog/peer-session/kernel';
import { LedgerSession, type LedgerContent } from './ledger-session.js';
export { admitAs, checkpointStateRoot, createLogIdentity, decodeCheckpointBundle, encodeCheckpointBundle, reconcilePeerSessions, signCheckpointClaim, verifyCheckpointClaim, type AnchorStatement, type DomainLogGenesis, type DomainOptions, type LogCheckpointBundle, type SequencePolicy, type SettlementPolicy, } from '@chronolog/peer-session';
type LogIdentity = ConstructorParameters<typeof LogSession>[0]['identity'];
export interface LedgerLogOptions {
    readonly creator: LogIdentity;
    readonly createdAtMs: number;
    /** Who makes every domain final that names no `finality` of its own: owners or a committee, a notary as one option. */
    readonly finality: SettlementPolicy;
    readonly domain?: string;
    /**
     * Who makes the ledger domain final when it is not `finality`. A `SequencePolicy` (`sequencerPolicy`,
     * `bftPolicy`, `crashQuorumPolicy`) also puts the domain on the `settled-sequence` lane: its order is
     * then the one its members certify and no longer the order of the facts' own times.
     */
    readonly ledgerFinality?: SettlementPolicy | SequencePolicy;
    /**
     * Who makes the log's authority domain final when it is not `finality`. Nothing settles on the
     * `settled-sequence` lane before the authority is final past it, so there these should be the
     * ledger's members, with a short window (`slackMs`).
     */
    readonly authorityFinality?: SettlementPolicy;
    /**
     * Devices (public keys, hex) that govern the log together once the ledger is bound (`bind`): from
     * then on more than two thirds of them, counted by person, must agree to another committee, another
     * program, other rules, more or fewer voters, and to who enters the log, writes or leaves (`GATED`). The
     * owner alone can do none of it. Default: the owner governs. They act by `propose` and `endorse`.
     */
    readonly voters?: readonly string[];
    /** Most fuel one ledger fact may spend (default `LEDGER_FACT_FUEL`). */
    readonly factFuel?: number;
    /** More domains of the same page log, such as an authored-order document domain. */
    readonly domains?: readonly DomainOptions[];
    readonly initialAuthority?: readonly AuthorityAssertion[];
    /** What the page grants from its start besides the creator's ownership (default: nothing, by invitation only). */
    readonly grants?: Parameters<typeof buildLogGenesis>[0]['grants'];
    /** Seal the interpreter entry and the ledger domain's `uses` at genesis (default true). */
    readonly seal?: boolean;
}
/** A page log with one ledger domain holding the `ledger` and `effects` topics, and `domains`. */
export declare function createLedgerLog(options: LedgerLogOptions): {
    readonly genesis: DomainLogGenesis;
    readonly facts: readonly import("@chronolog/peer-session").SignedFact[];
};
export interface LedgerSessionOptions {
    readonly genesis: DomainLogGenesis;
    readonly identity: LogIdentity;
    readonly now?: () => number;
    readonly domain?: string;
    /** Default: `loadLedgerContent()`. */
    readonly content?: LedgerContent;
    /** Where the replica keeps what it holds, to go on from there when it is opened again (default: only in memory). */
    readonly store?: BytesStore;
}
/**
 * Open a replica. Its CAS is seeded with the program, interpreter and effects program: the peer
 * fact protocol carries no CAS content.
 * TODO(upstream: peer CAS fetch over the fact protocol; then fetch declared content from peers).
 */
export declare function openLedger(options: LedgerSessionOptions): Promise<LedgerSession>;
/**
 * Start a fresh replica of the ledger domain from `source`'s checkpoint instead of its history:
 * `source` exports the domain's final fold (`exportCheckpoint`), `signer` (an owner or admin of the
 * log) signs the claim over its root (`signCheckpointClaim`), and the bundle (`encodeCheckpointBundle`)
 * goes to the new replica peer to peer, with the authority domain's facts and anchors it checks the
 * claim against. The new replica verifies the claim and the signer's role at the cut and installs
 * the base (`installCheckpoints`); later facts reach it by `reconcilePeerSessions` as usual.
 *
 * A public checkpoint names the content its state references (the ledger tables, the effects
 * program's SQLite pages) by root, for a reader to fetch from a host or a linked peer when it reads
 * it. Replicas here have neither, so the closure comes along once the claim is accepted, every node
 * checked against its hash.
 */
export declare function installLedgerCheckpoint(source: LedgerSession, target: LedgerSession, signer: {
    readonly publicKey: Uint8Array;
    readonly signingSeed: Uint8Array;
}): Promise<{
    claim: import("@chronolog/peer-session").LogCheckpointClaim;
    bundle: Uint8Array<ArrayBufferLike>;
    installed: readonly string[];
    refused: readonly {
        readonly domain: string;
        readonly reason: string;
    }[];
}>;

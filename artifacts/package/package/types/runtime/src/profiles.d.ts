import type { LedgerLogOptions } from './replica.js';
/**
 * Presets for who makes a ledger final. Each is plain `createLedgerLog` settings to spread, and any
 * one of them can be replaced: `createLedgerLog({ creator, createdAtMs, ...market(members) })`.
 * Writes show at once under every preset; these decide only what turns them final.
 *
 * `personal`, `team` and `market` keep the ledger in the order of its facts' own times and wait out a
 * window for facts that are late. `ordered`, `replicated` and `consensus` put it on Chronolog's
 * `settled-sequence` lane: its members order it themselves, so a payment is final about a second after
 * they have it, and nothing that comes later goes before it. The same members then make the log's
 * authority final, so the ledger waits for no one else; the page's other domains stay with its owners.
 */
export type LedgerProfile = Pick<LedgerLogOptions, 'finality' | 'ledgerFinality' | 'authorityFinality' | 'voters'>;
/** One service or device everyone trusts (its public key, hex) makes everything final. */
export declare const personal: (notary: string) => LedgerProfile;
/** Most of the log's owners and admins make everything final: people who know each other. */
export declare const team: () => LedgerProfile;
export interface CommitteeMember {
    readonly key: string;
    readonly weight?: number;
}
/**
 * The ledger is made final by members holding more than two thirds of the committee's weight;
 * members weighing less than a third in all may show different replicas different things without two
 * replicas deciding differently. The page's other domains stay with its owners. This is the preset
 * for value shared by people who do not trust one another. It refuses a committee that a single
 * member could break: fewer than four members, or one weighing a third or more. Nobody governs such a
 * ledger alone, its owner included (`LedgerLogOptions.voters`).
 */
export declare function market(members: readonly CommitteeMember[]): LedgerProfile;
/** How long the members of an ordered ledger wait, in ms. */
export interface OrderingTimes {
    /**
     * How late a change of the log's authority (a role, a grant) may reach the members and still count.
     * Every payment waits this long too, since it settles only under an authority that can no longer change.
     */
    readonly slackMs?: number;
    /** The least time between two batches. */
    readonly intervalMs?: number;
}
/** One service or device everyone trusts orders the ledger. While it is away nothing turns final. */
export declare function ordered(orderer: string, options?: OrderingTimes): LedgerProfile;
/**
 * Several machines of people who trust one another order the ledger, and it goes on while most of them
 * run. A member that lies can break it. Members count alike: this order knows no weights.
 */
export declare function replicated(members: readonly string[], options?: OrderingTimes): LedgerProfile;
/**
 * Members who need not trust one another order the ledger: `market`'s committee, on the ordered lane.
 * It takes more than two thirds of the weight to settle anything, and members weighing less than a
 * third in all can neither stop it nor have two replicas settle different things. The members also
 * govern it, as in `market`.
 */
export declare function consensus(members: readonly CommitteeMember[], options?: OrderingTimes): LedgerProfile;

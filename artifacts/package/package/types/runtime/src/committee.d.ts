import { type CommitteeMember as Seat, type CommitteeMemberOptions } from '@chronolog/peer-session';
import type { LedgerSession } from './ledger-session.js';
export type SeatOptions = Omit<CommitteeMemberOptions, 'domain' | 'engine'>;
export type { Seat };
/**
 * Take this replica's seat in the committee that orders its ledger (`replicated`, `consensus`), and in
 * every later one its key is in. `store` keeps what the member voted for: it must outlast the process,
 * because a member that forgets could vote twice at one height. `create` starts it, once per key.
 * A single orderer has no seat: it settles by `runMember` alone. Node only.
 */
export declare const takeSeat: (ledger: LedgerSession, options: SeatOptions) => Promise<Seat>;
/**
 * Do what this replica owes as a signer or orderer whenever it falls due: list and close facts
 * (anchors), and settle batches as the one orderer. For replicas this process holds itself; an app's
 * session does it on its own. Returns the way to stop.
 */
export declare function runMember(ledger: LedgerSession, options?: {
    readonly now?: () => number;
    readonly onError?: (error: unknown) => void;
}): () => Promise<void>;

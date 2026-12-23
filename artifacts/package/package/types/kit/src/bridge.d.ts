import { type LedgerImport, type ObjectRef, type ResourceDescriptor, type SignedStatement, type VersionedObject } from '../../core/src/index.js';
import { type Program, type Ty } from '../../crl-ref/src/index.js';
import { type Guarding } from './codec.js';
import type { IntentPlan, NewOutput } from './intent.js';
/**
 * An asset of one ledger used on another, such as a public ledger's money on a private one (an L2).
 * At `home`, where the asset is issued, a vault object keeps in its account what people deposit; a
 * deposit leaves a message saying how much and for whom. On the `away` ledger that message, imported
 * with its proof, mints as much of a claim. Burning claims leaves an exit message there, and
 * importing that at home pays out of the vault. Claims that circulate away are thus never more than
 * the vault holds, and a vault never holds more than its `limit`. Anyone may carry a message; it pays
 * only whom it names, once. Deposits and payouts only read the vault, so they do not wait for each other.
 *
 * Each side keeps what it knows of the other ledger (`Peer`): at home in the vault, away in an object
 * of its own. That names the one committee it believes. A committee that signs a false state can take
 * what is in the vaults that trust it, and nothing else.
 *
 * A committee is followed by another when more than two thirds of its weight sign so, for each contract
 * that knows the ledger (`signHandover`). Anyone carries that there (`followHandover`). From then on the
 * contract believes the new committee, and of the old one's word it keeps a single state, the last one
 * the handover names (`base`). So nothing else the old committee ever signed or will sign counts, even
 * with its keys leaked: exits it had proven are proven again, from that state or by the new committee,
 * and none is paid twice. Handovers are numbered, so one that was passed over cannot be used later. If
 * the new committee never signs anything, `base` is what the way out goes by.
 * - The old committee should sign no state after the one it names, and it is believed until the
 *   handover is carried over: do so at once.
 * - A committee that has lost its keys cannot hand over. Nobody else can for it, so that no one else can
 *   take the vault either; the last state it signed is what the way out goes by.
 *
 * The way out. When the away ledger goes silent, whoever has a claim there, or made a deposit, can
 * start closing the vault with the last state they know. For `waitMs` anyone may show a later one. A
 * state from after closing began shows the ledger is alive and opens the vault again; without one, the
 * state shown last is final. A handover meanwhile shows the state it names. Then the owners of claims in it are paid, so are the exits it holds, and
 * deposits it had not minted go back. Nobody needs the other ledger for that, only a copy of its last
 * signed state. What this asks for:
 * - someone who keeps that state must look at home once every `waitMs`, or an outdated one can win;
 * - claims held by contracts away, not by people, cannot be taken out this way;
 * - it is for a ledger that stopped. A committee that goes on signing can keep the vault open while it
 *   leaves someone's exit out.
 */
export interface Side {
    readonly logId: Uint8Array;
    readonly domainId: string;
}
/** Where claims are issued, by whom and under what name. The issuer has no power over their supply. */
export interface AwaySide extends Side {
    readonly issuer: Uint8Array;
    readonly name: string;
    readonly decimals?: number;
}
export interface BridgeTerms {
    /** The asset, the ledger it is issued on, and the vault there. Amounts only, no units. */
    readonly home: Side & {
        readonly resourceId: Uint8Array;
        readonly vault: Uint8Array;
    };
    readonly away: AwaySide;
    /** The hash of the committee the away ledger believes about home at first. */
    readonly trust: Uint8Array;
    /** How many handovers led to that committee; 0 when left out. */
    readonly era?: bigint;
}
/** A signed state of another ledger. */
export interface ShownState {
    readonly root: Uint8Array;
    readonly throughMs: bigint;
}
/** What a contract knows of another ledger. */
export interface Peer {
    readonly logId: Uint8Array;
    readonly domainIdHash: Uint8Array;
    /** The hash of the committee it believes. */
    readonly trust: Uint8Array;
    /** How many handovers led to that committee: the number of the next one. */
    readonly era: bigint;
    /** The state the last handover named; null before the first. The committee is believed about later states only. */
    readonly base: ShownState | null;
}
export interface VaultTerms {
    /** The asset the vault keeps, and the claim on it that the away ledger issues. */
    readonly resourceId: Uint8Array;
    readonly claim: Uint8Array;
    readonly away: Peer;
    readonly limit: bigint;
    readonly waitMs: bigint;
    /** Null while open. `state` is the latest shown, null when none was. */
    readonly closing: {
        readonly sinceMs: bigint;
        readonly state: ShownState | null;
    } | null;
}
export type Message = {
    readonly kind: 'deposit';
    readonly vault: Uint8Array;
    readonly from: Uint8Array;
    readonly to: Uint8Array;
    readonly amount: bigint;
} | {
    readonly kind: 'exit';
    readonly vault: Uint8Array;
    readonly claim: Uint8Array;
    readonly to: Uint8Array;
    readonly amount: bigint;
};
export declare const BRIDGE_ERRORS: Readonly<Record<number, string>>;
/** How far the time closing began may be from that of the transition that begins it. */
export declare const CLOSING_SLACK_MS = 600000n;
export declare const BridgeDatumTy: Ty;
/** Guards vaults, peers and messages; the same program on every ledger, whatever the terms. */
export declare const vault: Program, VAULT_REF: import("../../core/src/index.js").CasRef;
/** The messages of one kind of vault: which program guards them, and how they are written and read. */
export interface MessageKind {
    readonly ref: typeof VAULT_REF;
    readonly datumTy: Ty;
    readonly deposit: (m: {
        vault: Uint8Array;
        from: Uint8Array;
        to: Uint8Array;
        amount: bigint;
    }) => NewOutput;
    readonly exit: (m: {
        vault: Uint8Array;
        claim: Uint8Array;
        to: Payee;
        amount: bigint;
    }) => NewOutput;
    readonly readDeposit: (o: Guarding) => {
        readonly to: Uint8Array;
        readonly amount: bigint;
    } | null;
}
/** Whom an exit is paid to: an account, or, from a checked vault, whoever holds a ticket (`openTicket`). */
export type Payee = Uint8Array | {
    readonly ticket: Uint8Array;
};
/** What an object other than a vault knows of another ledger; null for any other object. */
export declare function readPeer(o: Guarding): Peer | null;
/** The terms of a vault; null for any other object. What is in it is the balance of its account. */
export declare function readVault(o: Guarding): VaultTerms | null;
/** What a message says; null for any other object. */
export declare function readMessage(o: Guarding): Message | null;
export declare const claimAsset: (away: AwaySide) => ResourceDescriptor;
/**
 * Open a vault at home, for claims on a ledger that need not exist yet: only its log's id has to be
 * known. Output 0 is the vault; its id goes into the `Bridge` that ledger is then bound with. A
 * deposit is only as good as that ledger's genesis, so depositors check it has the bridge's policy and
 * its peer. `era` is how many handovers led to the committee `trust`, 0 when left out.
 */
export declare function openVault(t: {
    resourceId: Uint8Array;
    away: AwaySide;
    trust: Uint8Array;
    era?: bigint;
    limit: bigint;
    waitMs: bigint;
}, by: Uint8Array, commandId?: Uint8Array<ArrayBuffer>): IntentPlan;
/** Pay what an exit message of the away ledger announces, out of the vault, to whom it names. `by` only carries it. */
export declare function payExit(object: VersionedObject, x: LedgerImport, by: Uint8Array): IntentPlan;
/** Start closing: `by` holds a claim that `shows` proves (`proveBalance`), or made the deposit of a message and goes by what the vault has noted, which may be nothing. */
export declare function startClosing(object: VersionedObject, shows: LedgerImport | {
    deposit: ObjectRef;
}, by: Uint8Array, nowMs: bigint): IntentPlan;
/** Have a vault, or a bridge's peer, believe the committee that the one it believes hands over to (`signHandover`). `by` only carries it. While a vault is closing this shows it a state too. */
export declare function followHandover(object: VersionedObject, statements: readonly SignedStatement[], by: Uint8Array): IntentPlan;
/** Show a later state of the away ledger while a vault is closing, by anything proven from it (`proveRow`). */
export declare function showState(object: VersionedObject, x: LedgerImport, by: Uint8Array): IntentPlan;
/** From a closed vault: take what `owner` holds of the claim in its final state, in an account or an object. */
export declare function takeClaim(object: VersionedObject, x: LedgerImport, owner: Uint8Array): IntentPlan;
/** From a closed vault: return a deposit that its final state had not minted, as `proof` shows (`unminted`); null when no state was ever shown. */
export declare function returnDeposit(object: VersionedObject, deposit: VersionedObject, proof: LedgerImport | null, by: Uint8Array): IntentPlan;
/** What the away ledger needs of one bridge, from its terms alone: everyone who knows them gets the same policy and the same claim. */
export declare class Bridge {
    readonly terms: BridgeTerms;
    readonly messages: MessageKind;
    /** Decides the claim's supply; the away ledger must know it, and `vault`. */
    readonly policy: {
        readonly program: Program;
        readonly ref: readonly ['cas', Uint8Array];
    };
    /** The claim, to define on the away ledger. */
    readonly claim: ResourceDescriptor;
    /** What the away ledger knows of home, to put in its genesis. It is one object, so it changes for everyone at once, and no other can take its place. */
    readonly peer: VersionedObject;
    constructor(terms: BridgeTerms, messages?: MessageKind);
    /** Whether a vault is this bridge's: its object, what it keeps, and whose claims it answers for. */
    matches(object: VersionedObject): boolean;
    /** At home: pay from an account into the vault, for `to` on the other ledger. Output 0 is the message to import there. */
    deposit(object: VersionedObject, p: {
        from: Uint8Array;
        to: Uint8Array;
        amount: bigint;
    }, commandId?: Uint8Array<ArrayBuffer>): IntentPlan;
    /** Away: mint what a deposit announces, into the account of whom it names. `known` is the peer as it is now; `by` only carries the message. */
    receive(known: VersionedObject, x: LedgerImport, by: Uint8Array): IntentPlan;
    /** Away: burn claims from an account, for `to` to be paid at home. Output 0 is the message to import there (`payExit`). */
    exit(p: {
        from: Uint8Array;
        to: Payee;
        amount: bigint;
    }, commandId?: Uint8Array<ArrayBuffer>): IntentPlan;
    /** The row that is missing from the away ledger's state while a deposit is not minted there. Prove it with `proveRow` for `returnDeposit`. */
    unminted(deposit: ObjectRef & Partial<VersionedObject>): {
        kind: "unused";
        actor: Uint8Array<ArrayBufferLike>;
        importId: import("../../core/src/index.js").Bytes32;
    };
}

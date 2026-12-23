import { type Capability, type IntentBody, type ObjectRef, type OwnershipGuard, type ResourceEntry, type VersionedObject } from '../../core/src/index.js';
import { readHold } from './accounts.js';
import { readMessage, readPeer, readVault } from './bridge.js';
import type { Guarding } from './codec.js';
/**
 * What an intent does to one person, to show before their key signs it. A page has no signing prompt
 * of its own, so an app must call this on the intent it is about to sign, not on the plan it built
 * it from. It reads the intent and the objects it names; whether the ledger accepts it is the
 * kernel's to say. An app should not offer to sign while there are `concerns` it cannot explain.
 */
declare const readers: {
    escrow: (object: Guarding) => (import("./escrow.js").EscrowTerms & {
        agreement: Uint8Array;
    }) | null;
    hold: typeof readHold;
    vesting: (object: Guarding) => import("./vesting.js").VestingTerms | null;
    treasury: (object: Guarding) => import("./treasury.js").Group | null;
    motion: (object: Guarding) => import("./treasury.js").MotionTerms | null;
    office: (object: Guarding) => import("./office.js").OfficeTerms | null;
    person: (object: Guarding) => import("./person.js").PersonTerms | null;
    offer: (object: Guarding) => import("./offers.js").OfferTerms | null;
    order: (object: Guarding) => import("./offers.js").OrderTerms | null;
    /** A bridge's vault, what it knows of the other ledger away from there, and deposits and exits. */
    vault: typeof readVault;
    peer: typeof readPeer;
    message: typeof readMessage;
};
export type ModuleTerms = {
    [K in keyof typeof readers]: {
        readonly module: K;
        readonly terms: NonNullable<ReturnType<(typeof readers)[K]>>;
    };
}[keyof typeof readers];
/** The kit module that guards an object or output and its terms; null when the kit knows neither. */
export declare function recognize(object: Guarding): ModuleTerms | null;
export type Concern = 
/** An object the intent consumes, or an account it takes from, is not known here, so this review is missing something. */
{
    readonly kind: 'unknown-input';
    readonly objectId: string;
}
/** Value goes under rules the kit cannot read. */
 | {
    readonly kind: 'unknown-guard';
    readonly output: number;
}
/** Value goes where nobody can ever spend it. */
 | {
    readonly kind: 'frozen';
    readonly output: number;
}
/** Someone gets to spend the assets of this person or of an object in `settles`, or act for them, without a limit on how much. */
 | {
    readonly kind: 'unlimited-power';
    readonly output: number;
};
export interface GuardedPart {
    readonly resources: readonly ResourceEntry[];
    readonly rules: ModuleTerms | null;
    /** What the transition takes out of the object's own accounts; absent when nothing. */
    readonly draws?: readonly ResourceEntry[];
}
export interface IntentReview {
    /** What leaves this person, net of what returns to them, from objects and accounts. */
    readonly gives: readonly ResourceEntry[];
    readonly receives: readonly ResourceEntry[];
    /** What others get, one entry an output, whoever it comes from. An account may be a contract's (`accountOf`). */
    readonly pays: readonly {
        readonly to: Uint8Array;
        readonly resources: readonly ResourceEntry[];
    }[];
    /** Guarded objects the transition spends, takes from the accounts of, or grants a power over; their signature may be deciding that. */
    readonly settles: readonly GuardedPart[];
    /** What the transition puts under a module's rules. */
    readonly locks: readonly GuardedPart[];
    /** Capabilities the transition issues, and to whom. */
    readonly powers: readonly {
        readonly capability: Capability;
        readonly holder: OwnershipGuard;
    }[];
    /** Ids (hex) of capabilities it revokes, and digests (hex) of statements it relies on. */
    readonly revokes: readonly string[];
    readonly statements: readonly string[];
    /** Ids (hex) of what it uses of other ledgers. */
    readonly imports: readonly string[];
    readonly concerns: readonly Concern[];
}
/** `who` is the person: their key, and any other principal that is theirs, such as the account of a `person` they are a device of. */
export declare function reviewIntent(body: IntentBody, who: Uint8Array | readonly Uint8Array[], find: (ref: ObjectRef) => VersionedObject | null | undefined): IntentReview;
export {};

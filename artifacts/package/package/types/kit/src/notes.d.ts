import { type ObjectRef, type Transaction, type VersionedObject } from '../../core/src/index.js';
import { type Term } from './dsl.js';
import { type Guarding } from './codec.js';
import type { IntentPlan, NewOutput } from './intent.js';
/**
 * Two small things people leave at home about an away ledger (Spec 07), for `posts.ts` and `checked.ts` to read.
 * - A *request* puts a transaction for the away ledger where nobody can say they never saw it.
 * - A *ticket* is what an exit may name instead of a person: the vault pays whoever holds it by then.
 *   So an exit can be sold before it is paid: the ticket for a payment, in one transition at home.
 */
export declare const ClaimTy: import("../../crl-ref/src/index.js").Ty;
/** `Finding`, as `encodeFinding` writes it. */
export declare const FindingTy: import("../../crl-ref/src/index.js").Ty;
/** The ledger found this itself: a statement nobody signed. */
export declare const found: (kind: string, test: (x: Term) => Term) => Term;
/** How far a time that someone writes down may be from that of their transaction. */
export declare const NEAR_MS = 600000n;
export declare const near: (at: Term) => Term;
/** Whether `ms` have gone by since `at`. */
export declare const passed: (at: Term, ms: Term) => Term;
export declare const guardedIn: (o: Term, guard: Term) => Term;
export declare const isFresh: (o: Term) => Term;
export declare const bare: (o: Term) => Term;
export declare const NotesDatumTy: import("../../crl-ref/src/index.js").Ty;
/** Guards requests and tickets. A request stays. */
export declare const notes: import("../../crl-ref/src/index.js").Program, NOTES_REF: import("../../core/src/index.js").CasRef;
export declare const isRequest: (o: Term, test: (m: Term) => Term) => Term;
export type Note = {
    readonly kind: 'request';
    readonly vault: Uint8Array;
    readonly input: Uint8Array;
    readonly atMs: bigint;
} | {
    readonly kind: 'ticket';
    readonly vault: Uint8Array;
    readonly holder: Uint8Array;
};
/** What a request or ticket says; null for any other object. */
export declare function readNote(o: Guarding): Note | null;
/**
 * At home: ask for a transaction to be carried out on the ledger of the vault `vaultId`. A post made
 * `includeMs` later can be asked what became of it (`askAbout`), and falls if its state would still take
 * it. That is a promise only for what nobody but its signers can make refusable: paying from their own
 * accounts or objects, such as an exit. It must have no time limits of its own. Output 0 is the request.
 */
export declare function request(vaultId: Uint8Array, t: Transaction, by: Uint8Array, nowMs: bigint): IntentPlan;
/** At home: a ticket for exits of the vault `vaultId`. Whoever holds it is paid every exit made out to it. Output 0 is the ticket. */
export declare const openTicket: (vaultId: Uint8Array, holder: Uint8Array, by: Uint8Array) => IntentPlan;
/** What a transition needs to hand a ticket on, or, to the same holder, to be paid by it. A sale adds the payment and the buyer's signature. */
export declare function ticketTo(ticket: VersionedObject, holder?: Uint8Array): {
    input: {
        object: ObjectRef;
        redeemer: Uint8Array;
    };
    output: NewOutput;
    holder: Uint8Array;
};
/**
 * Sell a ticket, and with it the exits made out to it that are not paid yet: `to` pays `price` to whoever
 * holds it, all at once or not at all. The buyer first checks for themselves that the exit is in a state
 * a post here claims, that this post is the first in line, and its steps; nothing is left to trust then.
 */
export declare function sellTicket(ticket: VersionedObject, to: Uint8Array, price: {
    resourceId: Uint8Array;
    amount: bigint;
}): IntentPlan;

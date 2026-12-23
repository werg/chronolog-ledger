import { type IntentBody, type LedgerImport, type SignedStatement, type TransitionIntent, type VersionedObject } from '../../core/src/index.js';
import { type IntentPlan, type LedgerRef, type Principal, type Signer } from './intent.js';
import { type IntentReview } from './review.js';
/** What a wallet needs of a ledger; a `LedgerSession` has it. */
export interface WalletLedger<Result> {
    readonly ref: LedgerRef;
    /** A live object by id (hex), as this device has folded it. */
    object(id: string): Promise<VersionedObject | null>;
    submit(transition: {
        intent: TransitionIntent;
        keys: readonly Uint8Array[];
        statements: readonly SignedStatement[];
        imports: readonly LedgerImport[];
        evidence: readonly Uint8Array[];
    }, options: {
        commandId: string;
    }): Promise<Result>;
}
/** Shows a person what they are about to sign and answers with their decision. */
export type Approve = (review: IntentReview, body: IntentBody) => boolean | Promise<boolean>;
/**
 * One person's key on one ledger. Nothing is signed that `approve` has not seen: it gets the review
 * of the very intent the key then signs (`reviewIntent`), made from the objects this device holds,
 * not from what the caller says they are. An app's page has no signing prompt of its own; this is it.
 */
export declare class Wallet<Result> {
    readonly ledger: WalletLedger<Result>;
    private readonly signer;
    private readonly approve;
    /** Other principals that are this person, such as the account their devices share. */
    private readonly accounts;
    constructor(ledger: WalletLedger<Result>, signer: Signer, approve: Approve, 
    /** Other principals that are this person, such as the account their devices share. */
    accounts?: readonly Uint8Array[]);
    get principalId(): Uint8Array;
    review(body: IntentBody): Promise<IntentReview>;
    /** This person's signature on an intent, such as one that others drew up and sign too; null when they decline. */
    sign(body: IntentBody): Promise<Uint8Array | null>;
    /**
     * Review, sign and submit a plan; null when the person declines. A plan that others sign as well
     * needs their signatures: `cosigners` answers with each one's, or null.
     */
    send(plan: IntentPlan, options?: {
        readonly commandId?: string;
        readonly cosigners?: readonly Cosigner[];
        readonly others?: readonly Principal[];
    }): Promise<Result | null>;
}
/** Someone else who signs the same intent, wherever their key is. */
export interface Cosigner extends Principal {
    sign(body: IntentBody): Promise<Uint8Array | null>;
}

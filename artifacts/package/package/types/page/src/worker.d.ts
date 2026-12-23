import type { LogApplicationSession } from '@chronolog/peer-session/log-service';
import { type IntentBody, type VersionedObject } from '../../core/src/index.js';
import { keySigner, type IntentPlan, type IntentReview, type LedgerRef, type Principal } from '../../kit/src/index.js';
import type { LedgerGenesis } from '../../ledger-program/src/index.js';
import { type Allowance, type Asset, type Dispute, type LedgerContent, type ObjectFilter, type SubmitResult } from '../../runtime/src/ledger-session.js';
/** Every contract of the kit that needs no terms of its own; what a page's ledger runs when its owner names nothing else. */
export declare const KIT_PROGRAMS: readonly [import("../../crl-ref/src/index.js").Program, import("../../crl-ref/src/index.js").Program, import("../../crl-ref/src/index.js").Program, import("../../crl-ref/src/index.js").Program, import("../../crl-ref/src/index.js").Program, import("../../crl-ref/src/index.js").Program, import("../../crl-ref/src/index.js").Program, import("../../crl-ref/src/index.js").Program, import("../../crl-ref/src/index.js").Program];
/** What the page's Worker hands an extension (Tendriller's `worker-extensions.mjs`): the session it owns and the device's key. */
export interface WorkerContext {
    readonly app: LogApplicationSession;
    readonly identity: Parameters<typeof keySigner>[0];
}
/** The ledger on this device. `refusal` says why there is none to use; its owner sets it up when that is `INTERPRETER_UNREGISTERED`. */
export interface LedgerStatus {
    readonly refusal: string | null;
    readonly ref: LedgerRef | null;
    /** This device's own principal, which its key signs for. */
    readonly me: Principal;
}
/** An intent waiting for its person. `id` is its transition id (hex), so a proposal names exactly what will be signed. */
export interface Proposal {
    readonly id: string;
    readonly body: IntentBody;
    readonly review: IntentReview;
}
/** Someone else's signature on the same intent, from their own `sign`. */
export interface Signature {
    readonly publicKey: Uint8Array;
    readonly signature: Uint8Array;
}
/**
 * The calls the Worker answers, by name. Values cross by structured clone, so amounts are bigints
 * and ids bytes as everywhere else. The page never holds the key: `propose` answers with the review
 * of the intent, and only `approve` with that proposal's id signs that same intent, once.
 */
export interface LedgerCalls {
    status(): Promise<LedgerStatus>;
    /** The page's owner makes the ledger, once: its first resources, objects and accounts, and the contracts it will ever run. */
    setUp(genesis?: Omit<LedgerGenesis, 'logId' | 'domainId'>): Promise<LedgerStatus>;
    assets(): Promise<Asset[]>;
    /** What a principal's accounts hold, by resource id (hex). */
    balances(who: Uint8Array): Promise<Map<string, bigint>>;
    /** The live objects, or those someone's key owns, a contract holds, or that are capabilities over someone's belongings. */
    objects(filter?: ObjectFilter): Promise<VersionedObject[]>;
    /** Who may spend from an account or act for its owner, and what is left of each allowance. */
    allowances(grantor: Uint8Array): Promise<Allowance[]>;
    object(id: string): Promise<VersionedObject | null>;
    /** Draw up a plan as an intent and review it. `accounts` are other principals that are this person, such as the account their devices share. */
    propose(plan: IntentPlan, accounts?: readonly Uint8Array[]): Promise<Proposal>;
    /** Sign a proposal and submit it. One that others sign too needs their signatures. */
    approve(id: string, others?: readonly Signature[]): Promise<SubmitResult>;
    /** Review an intent someone else drew up, to sign it for them. */
    consider(body: IntentBody, accounts?: readonly Uint8Array[]): Promise<Proposal>;
    /** Sign a proposal without submitting it. */
    sign(id: string): Promise<Signature>;
    decline(id: string): Promise<void>;
    /** Whether a written transition still stands and is final. */
    fact(factId: string): Promise<{
        readonly status: string;
        readonly outcome: string | null;
    }>;
    /** What was shown as final here and is not, because the ledger's committee certified two histories; null when it did not. */
    dispute(): Promise<Dispute | null>;
}
export declare const PREFIX = "ledger.";
/** The ledger as methods a page's Worker serves: `export default ledgerExtension(content)` is a whole `worker-extensions.mjs`. */
export declare function ledgerExtension(content: LedgerContent, options?: {
    readonly domain?: string;
}): ({ app, identity }: WorkerContext) => Promise<{
    methods: {
        [k: string]: (() => Promise<LedgerStatus>) | ((genesis?: Omit<LedgerGenesis, "logId" | "domainId">) => Promise<LedgerStatus>) | (() => Promise<Asset[]>) | ((who: Uint8Array) => Promise<Map<string, bigint>>) | ((filter?: ObjectFilter) => Promise<VersionedObject[]>) | ((grantor: Uint8Array) => Promise<Allowance[]>) | ((id: string) => Promise<VersionedObject | null>) | ((plan: IntentPlan, accounts?: readonly Uint8Array[]) => Promise<Proposal>) | ((id: string, others?: readonly Signature[]) => Promise<SubmitResult>) | ((body: IntentBody, accounts?: readonly Uint8Array[]) => Promise<Proposal>) | ((id: string) => Promise<Signature>) | ((id: string) => Promise<void>) | ((factId: string) => Promise<{
            readonly status: string;
            readonly outcome: string | null;
        }>) | (() => Promise<Dispute | null>);
    };
    access: {
        [k: string]: string;
    };
    close: () => void;
}>;

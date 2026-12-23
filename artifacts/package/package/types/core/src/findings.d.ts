import { type ImportSource, type LedgerImport } from './imports.js';
import { type SignedStatement, type TransitionIntent } from './transition.js';
import type { Bytes32, U64 } from './types.js';
/**
 * What one ledger can establish itself about another by running its rules (Spec 07): that steps lead
 * from one state to another, or that a state refuses a transaction.
 */
/** What the kernel accepts and writes, by name: a ledger shows only steps of rules that name its own. */
export declare const KERNEL = "chronolog-ledger/kernel/v1";
/** All that decides what a transaction does on a ledger, but for the transaction and the state. */
export interface LedgerRules {
    readonly kernel: typeof KERNEL;
    readonly logId: Bytes32;
    readonly domainId: string;
    /** The hash of the pinned CRL interpreter. */
    readonly crl: Bytes32;
    readonly authorityCutMs: U64;
    /** Statement fuel a transaction may declare. */
    readonly maxFuel: U64;
    readonly programs: 'open' | 'genesis';
    readonly revokedPrincipals: readonly Bytes32[];
    readonly sources: readonly ImportSource[];
    /** Who has which role. The log's own authority is not asked. */
    readonly holders: readonly RoleHolder[];
    /** The ledger with the vault. Only objects are imported from it: that is all it can tell of its own past. */
    readonly home: {
        readonly logId: Bytes32;
        readonly domainId: string;
    };
}
export interface RoleHolder {
    readonly principalId: Bytes32;
    readonly role: string;
}
export declare const encodeLedgerRules: (r: LedgerRules) => Uint8Array;
export declare const decodeLedgerRules: (b: Uint8Array) => LedgerRules;
/** What a vault knows a ledger's rules by. */
export declare const rulesHash: (r: LedgerRules) => Bytes32;
/** A transaction and all it brings, apart from when and in which fact it came. */
export interface Transaction {
    readonly intent: TransitionIntent;
    /** The keys of everyone whose signature it carries. */
    readonly keys: readonly Uint8Array[];
    readonly statements: readonly SignedStatement[];
    readonly imports: readonly LedgerImport[];
}
/** `encodeTransaction`'s bytes are what a transaction is known by, so a reader keeps them. */
export declare const encodeTransaction: (t: Transaction) => Uint8Array;
export declare const decodeTransaction: (b: Uint8Array) => Transaction;
export declare const transactionHash: (encoded: Uint8Array) => Bytes32;
/** One accepted transaction of a ledger's history, with what the kernel is told of its fact. */
export interface StepInput {
    /** `encodeTransaction`. */
    readonly transaction: Uint8Array;
    readonly atMs: U64;
    readonly factId: Bytes32;
    /** The request its effects are named by (Chronolog's `applicationEffectId`): the fact's author (hex), command and partition. */
    readonly author: string;
    readonly commandId: string;
    readonly partition: string;
}
export declare const encodeStepInput: (s: StepInput) => Uint8Array;
export declare const decodeStepInput: (b: Uint8Array) => StepInput;
/** Chronolog's `applicationEffectId(request, slot, 0)`, for a request on the ledger's log. Pure, as the reducer needs it (`conformance/dispute-cost.test.ts` compares them). */
export declare function stepEffectId(logId: Bytes32, { author, commandId, partition }: Pick<StepInput, 'author' | 'commandId' | 'partition'>, slot: string): string;
/** A step as a claim commits to it: the hash of its input, the tables root after it, and the latest time any step had by then. */
export interface StepLeaf {
    readonly input: Bytes32;
    readonly after: Bytes32;
    readonly clockMs: U64;
}
export declare const stepInputHash: (encoded: Uint8Array) => Bytes32;
/** The root over the steps of a claim; zeros for none. */
export declare const stepsRoot: (leaves: readonly StepLeaf[]) => Bytes32;
/** The siblings from leaf `index` up to the root. */
export declare function stepPath(leaves: readonly StepLeaf[], index: number): Bytes32[];
/** Whether `leaf` is step `index` of the `count` under `root`. */
export declare function isStep(root: Bytes32, count: bigint, index: bigint, leaf: StepLeaf, path: readonly Bytes32[]): boolean;
/**
 * That `count` steps, committed to by `steps`, lead by `rules` from the state `from` to the state `to`,
 * which a committee signed as the one at `throughMs`. `fromMs` and `toMs` are the latest time any step
 * had by either, which is what the times of later steps go by: a committee can sign a state long after
 * its last step, and that must not shut out what people do meanwhile.
 */
export interface Claim {
    readonly rules: Bytes32;
    readonly from: Bytes32;
    readonly fromMs: U64;
    readonly to: Bytes32;
    readonly toMs: U64;
    readonly throughMs: U64;
    readonly count: U64;
    readonly steps: Bytes32;
}
/**
 * What a ledger found itself (Spec 07 §3). As the payload of a statement of type `FINDING` with no
 * signers it stands on evidence the transaction carries, which the kernel checks, and not on anyone's word.
 */
export type Finding = 
/** The transaction carries the one with this hash (`transactionHash`). */
{
    readonly kind: 'carried';
    readonly input: Bytes32;
}
/** It carries every step of the claim. */
 | {
    readonly kind: 'data';
    readonly claim: Claim;
}
/** By `rules`, the state `root` refuses that transaction at `atMs`. */
 | {
    readonly kind: 'refused';
    readonly rules: Bytes32;
    readonly root: Bytes32;
    readonly atMs: U64;
    readonly input: Bytes32;
}
/** A committee signed that state of a ledger. */
 | {
    readonly kind: 'signed';
    readonly log: Bytes32;
    readonly domain: Bytes32;
    readonly committee: Bytes32;
    readonly root: Bytes32;
    readonly throughMs: U64;
}
/** Step `index` follows the rules, from where the step before it ended to where the claim says it does. */
 | {
    readonly kind: 'step';
    readonly claim: Claim;
    readonly index: U64;
};
export declare const FINDING: Bytes32;
/** A finding as a predicate decodes it. */
export declare function encodeFinding(f: Finding): Uint8Array;
export declare const decodeFinding: (b: Uint8Array) => Finding;
/** What convinces the kernel of a finding. A `witness` holds what of a state running a transaction reads; only the kernel's tables know its form. */
export type Evidence = {
    readonly kind: 'carried';
    readonly transaction: Uint8Array;
} | {
    readonly kind: 'data';
    readonly steps: readonly {
        readonly input: Uint8Array;
        readonly after: Bytes32;
        readonly clockMs: U64;
    }[];
} | {
    readonly kind: 'refused';
    readonly rules: Uint8Array;
    readonly transaction: Uint8Array;
    readonly witness: Uint8Array;
} | {
    readonly kind: 'signed';
    readonly certified: Pick<LedgerImport, 'attestation' | 'certificate' | 'committee'>;
}
/** `before` is the step before, absent for the first. */
 | {
    readonly kind: 'step';
    readonly rules: Uint8Array;
    readonly input: Uint8Array;
    readonly after: Bytes32;
    readonly clockMs: U64;
    readonly path: readonly Bytes32[];
    readonly before: {
        readonly leaf: StepLeaf;
        readonly path: readonly Bytes32[];
    } | null;
    readonly witness: Uint8Array;
};
export declare function encodeEvidence(e: Evidence): Uint8Array;
export declare const decodeEvidence: (b: Uint8Array) => Evidence;

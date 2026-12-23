import { type Bytes32, type Claim, type LedgerRules, type StepInput, type Transaction } from '../../core/src/index.js';
import { type BatchContext, type LedgerSignatureVerifier, type PredicateRunner, type TransitionResult } from './kernel.js';
import { LedgerState } from './state.js';
/** What running another ledger's rules takes of the host. */
export interface RulesHost {
    readonly verifySignature: LedgerSignatureVerifier;
    /** The interpreter with this hash; null when this ledger has another. */
    interpreter(crl: Bytes32): PredicateRunner | null;
}
/** How far a step may be dated before the latest one before it: facts can settle late, by the policy of the ledger's log. */
export declare const STEP_SLACK_MS = 3600000n;
/** The most a transaction of a checkable ledger may be, with all it reads of the tables: a home has to be handed that, and to run it (Spec 07 §7). */
export declare const CHECKABLE_BYTES: number;
/** The most statement fuel its rules may allow: home runs that within one fact, next to what its own contracts take. */
export declare const CHECKABLE_FUEL = 4000000n;
/** When a transaction came, and what its effects are named by. */
export type StepFact = Pick<BatchContext, 'effectiveTimeMs' | 'factId' | 'effectId'>;
export type StepResult = {
    readonly ok: true;
    readonly result: Extract<TransitionResult, {
        ok: true;
    }>;
    readonly root: Bytes32;
} | Extract<TransitionResult, {
    ok: false;
}>;
/**
 * One transaction on a ledger whose rules are `rules`, as that ledger runs it and as any other can: over
 * nodes alone, so many and no more. No finding stands here, since a transaction that rests on one could
 * not be run elsewhere without its evidence, and of `home` nothing is taken that home could not look up.
 */
export declare function runByRules(rules: LedgerRules, state: LedgerState, t: Transaction, fact: StepFact, host: Pick<RulesHost, 'verifySignature'> & {
    readonly runner: PredicateRunner;
    readonly vouches?: BatchContext['vouches'];
}): StepResult;
/** `runByRules` as `here` runs it: with its interpreter, and its own word on what it is said to hold. */
export declare function runHere(rules: LedgerRules, state: LedgerState, t: Transaction, fact: StepFact, here: LedgerState, host: RulesHost): StepResult;
export declare const runStep: (rules: LedgerRules, state: LedgerState, s: StepInput, here: LedgerState, host: RulesHost) => StepResult;
/** The latest time any step had, after one more. */
export declare const clockAfter: (clockMs: bigint, s: StepInput) => bigint;
/** Whether a step may come after others the latest of which was at `clockMs`, in a claim. */
export declare const isTimely: (clockMs: bigint, s: StepInput, claim: Claim) => boolean;
/** Whether an error comes from malformed bytes somebody sent, and not from this host. */
export declare const isMalformed: (error: unknown) => boolean;
/**
 * `BatchContext.findings.holds`: whether a finding holds by its evidence. Whatever is missing or
 * malformed in what someone else sent means no, on every replica alike. A fault of this host's own is none of these and is thrown on.
 */
export declare const findingHolds: (host: RulesHost) => (finding: Uint8Array, evidence: Uint8Array, here: LedgerState) => boolean;

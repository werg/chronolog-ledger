import { type Bytes32, type Claim, type Evidence, type Finding, type LedgerRules, type StepInput, type StepLeaf, type Transaction } from '../../core/src/index.js';
import { type RulesHost } from './judge.js';
import type { TransitionResult } from './kernel.js';
import { LedgerState } from './state.js';
/** A step as those who hold a ledger's history have it, and as `Data` shows it. */
export interface HeldStep {
    readonly input: Uint8Array;
    readonly after: Bytes32;
    readonly clockMs: bigint;
}
/** A finding with what shows it. */
export interface ShownFinding {
    readonly finding: Finding;
    readonly evidence: Evidence;
}
export declare const stepLeaf: (s: HeldStep) => StepLeaf;
/**
 * The history of a checkable ledger (Spec 07) from a state somebody trusts, such as a vault's tip:
 * what a member keeps to post states of it, to answer questions about them, and to see through a false
 * one. `here` is the ledger with the vault, which looks after its own objects.
 */
export declare class History {
    readonly rules: LedgerRules;
    readonly startMs: bigint;
    private readonly host;
    private readonly here;
    /** The state after each step; the first is the one before any. */
    readonly states: LedgerState[];
    readonly steps: HeldStep[];
    constructor(rules: LedgerRules, start: LedgerState, startMs: bigint, host: RulesHost, here: () => LedgerState);
    /** The latest time any of the first `n` steps had. */
    clock(n?: number): bigint;
    get state(): LedgerState;
    /** Run one more transaction; it is a step if the rules accept it. */
    add(t: Transaction, fact: Omit<StepInput, 'transaction'>): TransitionResult;
    /** That the steps from number `first` up to `end` lead where they do. */
    claim(first: number, end: number, throughMs: bigint): Claim;
    /** The place of the state a claim starts from. */
    private base;
    private of;
    /** Answer a question about step `index`. */
    showStep(claim: Claim, index: number): ShownFinding;
    showData(claim: Claim): ShownFinding;
    /** That the state a claim leads to refuses a transaction, since it was carried out or never could be. */
    showRefused(claim: Claim, t: Transaction): ShownFinding;
}
/**
 * What is wrong with a claim that starts from `start`, given the steps it was shown with: the number of
 * the first that does not follow the rules, which nobody can show, or null when all do.
 */
export declare function firstFalseStep(rules: LedgerRules, start: LedgerState, claim: Claim, steps: readonly HeldStep[], here: LedgerState, host: RulesHost): number | null;

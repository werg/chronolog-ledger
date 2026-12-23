import { type CborVal } from '../../core/src/index.js';
import { type Expr, type Program, type Ty } from './ast.js';
export { staticMaxSteps } from './ast.js';
export type Val = {
    tag: 'bool';
    b: boolean;
} | {
    tag: 'u64' | 'u256';
    n: bigint;
} | {
    tag: 'bytes' | 'bytes32';
    b: Uint8Array;
} | {
    tag: 'none';
} | {
    tag: 'some';
    value: Val;
} | {
    tag: 'record';
    names: readonly string[];
    fields: readonly Val[];
} | {
    tag: 'variant';
    tagIdx: number;
    name: string;
    payload: Val;
} | {
    tag: 'vec';
    elems: readonly Val[];
};
export type Outcome = {
    tag: 'accept';
} | {
    tag: 'reject';
    code: number;
};
export type EvalResult = {
    tag: 'ok';
    value: Val;
} | {
    tag: 'done';
    outcome: Outcome;
} | {
    tag: 'typeErr';
};
export interface TransitionContext {
    target: {
        tag: 'input' | 'outputInit' | 'resourceDelta' | 'withdrawal' | 'grant' | 'revocation';
        idx: bigint;
    };
    redeemerVal: Val;
    targetDatumVal: Val;
    logId: Uint8Array;
    domainIdHash: Uint8Array;
    txId: Uint8Array;
    planId: Uint8Array;
    /** The digest of the program being run: how a predicate knows the objects it guards. */
    programRef: Uint8Array;
    authorityCutMs: bigint;
    effectiveTimeMs: bigint;
    inputs: readonly Val[];
    refInputs: readonly Val[];
    outputs: readonly Val[];
    resourceDeltas: readonly Val[];
    signers: readonly Uint8Array[];
    caps: readonly (readonly [Uint8Array, Uint8Array])[];
    imports: readonly Val[];
    statements: readonly Val[];
    acts: readonly Val[];
    accounts: readonly Val[];
}
export declare function encodeVal(v: Val): CborVal;
export declare function decodeVal(t: Ty, c: CborVal): Val;
export declare function decodeDatum(t: Ty, raw: Uint8Array): Val | null;
export declare function encodeTransitionContext(ctx: TransitionContext): Uint8Array;
export declare function valEqWork(a: Val, b: Val): bigint;
export declare function evalExpr(ctx: TransitionContext, env: readonly Val[], expr: Expr): EvalResult;
export type MeteredEvaluation = {
    ok: true;
    value: Extract<Outcome, {
        tag: 'accept';
    }>;
    fuelUsed: bigint;
} | {
    ok: false;
    code: string;
    fuelUsed: bigint;
};
/** Keep the original total two-argument semantics. At the wire boundary
 * authenticate the duplicate redeemer representation before charging steps. */
export declare function evalProgram(p: Program, ctx: TransitionContext): EvalResult;
export declare function evalProgram(p: Program, ctx: TransitionContext, redeemer: Uint8Array, limit: bigint): MeteredEvaluation;
export declare function stepCostExpr(ctx: TransitionContext, env: readonly Val[], expr: Expr): bigint;
export declare function runProgram(p: Program, ctx: TransitionContext, limit?: bigint): {
    result: EvalResult;
    steps: bigint;
} | {
    result: {
        tag: "fuelExhausted";
    };
    steps: bigint;
};

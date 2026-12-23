import { type MeteredEvaluation, type Program, type runProgram, type TransitionContext } from '../../crl-ref/src/index.js';
/** The canonical `eval_crl` request: program, transition context, redeemer bytes and fuel limit. */
export declare function encodeCrlRequest(program: Program, ctx: TransitionContext, redeemerBytes: Uint8Array, fuelLimit?: bigint): Uint8Array;
/** Code for an invocation that exhausts the interpreter's fixed arena. Exhaustion is a pure function
 * of the request bytes under the pinned module, so it is a deterministic refusal charged the whole
 * fuel limit, never a host fault. */
export declare const CRL_ARENA_EXHAUSTED = "resource:arena_exhausted";
/** Decode an `eval_crl` response whose request carried `fuelLimit`. */
export declare function decodeCrlResponse(out: Uint8Array, fuelLimit: bigint): MeteredEvaluation;
/** The kernel's step interface over an evaluation: done (accept/reject) or fuel exhausted. */
export declare function toRunResult(r: MeteredEvaluation, limit: bigint): ReturnType<typeof runProgram>;
/** `chronolog:wasm`'s JSON call (`invokeJson`). */
export type InvokeJson = (wasmRef: string, exportName: string, input: unknown) => unknown;
/**
 * The pinned interpreter through Chronolog's `chronolog:wasm` JSON call: request and response are
 * hex CBOR (`eval_crl_json`). The call is metered by Chronolog (wasm fuel charged to the fact).
 *
 * A trap is arena exhaustion: the pinned module traps only through its allocator (or its panic
 * handler, unreachable for a checked program within the static bounds), so it is a function of the
 * request bytes and every replica refuses alike. Chronolog's own fuel and stack exhaustion are not
 * traps: they end the whole fact (`vm:fuel_exhausted`, `vm:stack_exhausted`) and are rethrown.
 * TODO(upstream: a byte-ABI wasm invoke that reports traps by kind; then call `eval_crl` and read
 * `arena_status`).
 */
export declare function crlViaInvokeJson(invokeJson: InvokeJson, wasmRef: string): {
    evalRequest(request: Uint8Array, fuelLimit: bigint): MeteredEvaluation;
    runProgram(program: Program, ctx: TransitionContext, redeemer: Uint8Array, limit: bigint): {
        result: import("../../crl-ref/src/index.js").EvalResult;
        steps: bigint;
    } | {
        result: {
            tag: "fuelExhausted";
        };
        steps: bigint;
    };
};

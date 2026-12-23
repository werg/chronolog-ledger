import { type Bytes32 } from '../../core/src/index.js';
import { encodeProgram as encodeCrlProgram, encodeTransitionContext, type MeteredEvaluation, type Program, type TransitionContext, type runProgram } from '../../crl-ref/src/index.js';
import { CRL_ARENA_EXHAUSTED, encodeCrlRequest } from '../../ledger-program/src/index.js';
export { CRL_ARENA_EXHAUSTED, encodeCrlProgram, encodeCrlRequest, encodeTransitionContext };
export declare function assertFloatFreeWasm(bytes: Uint8Array): void;
type Source = WebAssembly.Module | Uint8Array;
type Pin = Bytes32 | string;
export type WasmEvaluation = MeteredEvaluation;
export declare class CrlWasmInterpreter {
    private readonly abi;
    /** Static imports are pinned and scanned at bundle time. A module handle
     * does not expose the original bytes for runtime digest verification. */
    constructor(source: Source, expectedSha256?: Pin | {
        expectedSha256?: Pin;
    });
    evalProgram(program: Program, ctx: TransitionContext, redeemerBytes: Uint8Array, fuelLimit?: bigint): WasmEvaluation;
    /** Evaluate an encoded `eval_crl` request (`encodeCrlRequest`) whose fuel limit is `fuelLimit`. */
    evalRequest(input: Uint8Array, fuelLimit: bigint): WasmEvaluation;
    /** The arena state left by the last invocation: whether an allocation was refused, and the high-water mark. */
    arenaStatus(): {
        exhausted: boolean;
        highWaterBytes: number;
    };
    /** Preserve the kernel's existing numeric rejection and cumulative step interface. */
    runProgram(p: Program, ctx: TransitionContext, redeemer: Uint8Array, limit: bigint): ReturnType<typeof runProgram>;
}
/** SHA-256 of the release build of crates/crl-interpreter (Rust 1.94.1, wasm32-unknown-unknown,
 * `cargo build --release --locked`). Two clean builds reproduce it. Update it only with an
 * intentional interpreter change. */
export declare const CRL_INTERPRETER_SHA256 = "7ac93bed52b520c402b859e96713ea6eb7a24774705ac9ad9aacab8182585111";
/** The same bytes as Chronolog content, without links (`computeCasHash`): what a log's registry and the ledger binding name. */
export declare const CRL_INTERPRETER_REF = "cas:sha256-50e36ded58ad6aa29f103aa9e1618682dc2c764c60c450e71913ffd11323b104";
export declare function loadDefaultCrlInterpreter(wasmPathOrBytes?: string | URL | Source, expectedSha256?: Pin): Promise<CrlWasmInterpreter>;

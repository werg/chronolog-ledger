import { type ImportSource, type LedgerRules } from '../../core/src/index.js';
import { type InvokeJson } from './crl-call.js';
import { type LedgerSignatureVerifier } from './kernel.js';
import { type LedgerStateJson, type LedgerTablesBackend } from './state.js';
/**
 * The ledger binding's signed config (`ctx.config`, part of the program hash). It is the ledger
 * authority on a page log: changing any field is a rebind, a Chronolog authority act.
 */
export interface LedgerProgramConfig {
    readonly format: typeof LEDGER_PROGRAM_FORMAT;
    /** The pinned CRL interpreter (`cas:sha256-<hash>`). A config ref is admitted content. */
    readonly crl: string;
    /**
     * Which evaluator runs CRL predicates. Both are deterministic and agree with the Lean model on
     * outcome and statement fuel (`conformance/transition-parity.test.ts`); the choice is signed.
     * - `wasm`: the pinned interpreter `crl` through `chronolog:wasm`.
     * - `reference`: the ledger's reference evaluator (`@chronolog-ledger/crl-ref` eval.ts) in the reducer,
     *   for comparison and debugging.
     */
    readonly predicates: 'wasm' | 'reference';
    /** The ledger log id intents name (hex): the page log's id for a ledger bound by `LedgerSession`. */
    readonly logId: string;
    /** The ledger domain id intents name. */
    readonly domainId: string;
    /** The authority cut (author-time ms) intents and capabilities pin (decimal). Raised by rebinding. */
    readonly authorityCutMs: string;
    /** Statement fuel a transition may declare (decimal); keep CRL fuel below Chronolog's per-fact limit. */
    readonly maxFuel: string;
    readonly revokedPrincipals: readonly string[];
    /**
     * The roles on the log that CRL predicates may ask about (`ctxHasCap`), sorted, at most 16. Who has
     * them is the log's authority's to say, at each fact (`rolesOf`). Chronolog 0.3.3 answers for its own
     * names: `reader`, `member`, `writer`, `publisher`, `administrator` and `agent`; asking for any other
     * is a program error, which refuses the fact.
     * TODO(upstream: capabilities a log declares, such as `escrow.arbiter`, in `ctx.can`; Spec 00 §5).
     */
    readonly roles: readonly string[];
    /** `genesis`: the ledger runs only the predicates bound with it. `open`: a transition may add more. */
    readonly programs: 'open' | 'genesis';
    /** The ledgers and committees this log's authority believes (`ImportSource`). One ledger may have several, while its committee changes. */
    readonly sources: readonly LedgerSourceConfig[];
    /**
     * For a ledger that vaults elsewhere check instead of trusting whoever signs for it (Spec 07): all
     * that decides its transitions is in this config (`checkableRules`). So `holders` says who has which role, as
     * pairs of a principal (hex) and a role, and `roles` is empty: the log's authority is not asked. `home`
     * is the ledger with the vault. It refuses transitions that could not be run there (`runByRules`).
     */
    readonly checkable?: {
        readonly holders: readonly (readonly [string, string])[];
        readonly home: {
            readonly logId: string;
            readonly domainId: string;
        };
    };
}
/** `ImportSource` as JSON: the source's log (hex) and domain, and its `committeeConfigHash` (hex). */
export interface LedgerSourceConfig {
    readonly logId: string;
    readonly domainId: string;
    readonly committee: string;
}
export declare const LEDGER_PROGRAM_FORMAT = "chronolog-ledger-program/v3";
/** One ledger transition, the payload of a `transition` command. Every value is hex CBOR. */
export interface TransitionPayload {
    readonly intent: string;
    /** ML-DSA-65 public keys of the required signers and the statements' signers (each principal id is the hash of its key). */
    readonly keys: readonly string[];
    /** The signed statements the intent names, in its order. */
    readonly statements?: readonly string[];
    /** The objects of other ledgers the intent names (`LedgerImport`), in its order. */
    readonly imports?: readonly string[];
    /** What shows the findings among the statements (`Evidence`), in their order. */
    readonly evidence?: readonly string[];
}
export interface ReducerTx {
    readonly intent: string;
    readonly payload: unknown;
    readonly factId: string;
    readonly authorTimestampMs: number;
}
export interface ReducerCtx {
    readonly config: unknown;
    effectId(slot: string): string;
    /** Whether `actor` (a public key in hex) has `capability` on the log, by its authority at this fact. */
    can(capability: string, actor: string): boolean;
}
export type ReduceResult = {
    ok: true;
    state: LedgerStateJson;
} | {
    ok: false;
    code: string;
    detail?: string;
};
export interface LedgerReducerHost {
    readonly verifySignature: LedgerSignatureVerifier;
    readonly invokeJson: InvokeJson;
    /** The tables tree's store: `chronolog:prolly` in the sandbox; Node's default when omitted. */
    readonly tables?: LedgerTablesBackend;
}
export declare const isHex: (v: unknown, bytes?: number) => v is string;
export declare function readConfig(value: unknown): LedgerProgramConfig;
export declare const readSources: (sources: LedgerProgramConfig["sources"]) => ImportSource[];
/** The rules of a `checkable` ledger: what a vault that checks it knows it by (`rulesHash`). */
export declare function checkableRules(c: LedgerProgramConfig): LedgerRules;
/**
 * The ledger's page-log program: `reduce(state, tx, ctx)` runs one ledger transition (command
 * `transition`) through the kernel, its predicates on the evaluator the binding signs
 * (`LedgerProgramConfig.predicates`).
 * A refused transition leaves the state as it was (Chronolog records the refusal).
 * Consuming a guarded object writes an effect intention under `ctx.effectId`; the same fact's
 * `effects` part may release it (`chronolog/effects`), and Chronolog hands it out once that release
 * is final.
 */
export declare function createLedgerReducer(host: LedgerReducerHost): {
    reduce(state: unknown, tx: ReducerTx, ctx: ReducerCtx): ReduceResult;
    query(state: unknown, input: unknown): unknown;
};

import { type CasRef } from '../../core/src/index.js';
export declare const MAX_TYPE_DEPTH = 8, MAX_SERIALIZED_TYPE_BYTES = 16384, MAX_DATUM_BYTES = 4096;
export declare const MAX_ENCODE_CANONICAL_BYTES = 4096, MAX_ENCODED_CONTEXT_BYTES = 65536;
export declare const MAX_SCRATCH_BYTES = 1048576, MAX_AST_NODES = 4096, MAX_AST_DEPTH = 64;
export declare const MAX_FOLD_NESTING = 3, MAX_CAPS_SNAPSHOT = 256;
/** Bounds the wire program so that the request, its decoded tree and the evaluation scratch fit the
 * interpreter's fixed arena. Untaken branches cost no scratch but still occupy the request. */
export declare const MAX_ENCODED_PROGRAM_BYTES = 32768;
export declare const MAX_TX_INPUTS = 32, MAX_TX_REFS = 32, MAX_TX_OUTPUTS = 32;
export declare const MAX_TX_DELTAS = 16, MAX_TX_SIGNERS = 16, MAX_TX_IMPORTS = 8;
export declare const MAX_TX_STATEMENTS = 16, MAX_TX_ACTS = 16, MAX_TX_WITHDRAWALS = 32, MAX_TX_ACCOUNTS = 64, MAX_ENTRY_UNITS = 16;
export type Fields = readonly (readonly [string, Ty])[];
export type Ty = {
    tag: 'bool' | 'u64' | 'u256' | 'bytes32' | 'outcome';
} | {
    tag: 'bytes';
    maxLen: number;
} | {
    tag: 'option';
    inner: Ty;
} | {
    tag: 'vec';
    elem: Ty;
    maxLen: number;
} | {
    tag: 'record';
    fields: Fields;
} | {
    tag: 'variant';
    cases: Fields;
};
export declare const Bool: Ty, U64Ty: Ty, U256Ty: Ty;
export declare const Bytes32Ty: Ty, OutcomeTy: Ty;
export declare const bytesTy: (maxLen: number) => Ty;
export declare const option: (inner: Ty) => Ty;
export declare const vec: (elem: Ty, maxLen: number) => Ty;
export declare const recordTy: (fields: Record<string, Ty>) => Ty;
export declare const variantTy: (cases: Record<string, Ty>) => Ty;
export declare const UnitTy: Ty;
/** `amount` is the number of units for a non-fungible resource; `units` is empty for a fungible one. */
export declare const ResourceEntryView: Ty;
export declare const OwnershipView: Ty;
export declare const ProposedIdentityView: Ty;
export declare const TargetView: Ty;
export declare const ProvenanceView: Ty;
export declare const ObjectView: Ty;
export declare const OutputView: Ty;
export declare const ResourceDeltaView: Ty;
/** A statement the intent names, every signature verified (`SignedStatement`). */
export declare const StatementView: Ty;
/** One exercised use of an `ActCap`: `holder` is the signer holding it, or none when a predicate does. */
export declare const ActView: Ty;
/**
 * One account the transition touches. `balance` is what it held before, `takenOut` the withdrawal,
 * `paidIn` what the outputs add; `object` is the object read or consumed here whose account it is.
 */
export declare const AccountView: Ty;
/** What an import is called by (`importId`): its row without what the row says. */
export declare const ImportNameTy: Ty;
/**
 * Something of another ledger (`LedgerImport`), as a committee attested it in the state `stateRoot` at
 * `throughMs` of that log. Only the predicate at `target` acts on it, and it must refuse an import it
 * does not act on, since the transition uses it up. Any committee can attest anything: a predicate
 * that acts on an import must require either `committee` or `configured`.
 */
export declare const ImportView: Ty;
export declare const contextTypes: {
    ctxTarget: Ty;
    ctxInputs: Ty;
    ctxRefInputs: Ty;
    ctxOutputs: Ty;
    ctxResourceDeltas: Ty;
    ctxSigners: Ty;
    ctxEffectiveTimeMs: {
        tag: "bool" | "u64" | "u256" | "bytes32" | "outcome";
    };
    ctxAuthorityCutMs: {
        tag: "bool" | "u64" | "u256" | "bytes32" | "outcome";
    };
    ctxLogId: {
        tag: "bool" | "u64" | "u256" | "bytes32" | "outcome";
    };
    ctxDomainIdHash: {
        tag: "bool" | "u64" | "u256" | "bytes32" | "outcome";
    };
    ctxTxId: {
        tag: "bool" | "u64" | "u256" | "bytes32" | "outcome";
    };
    ctxPlanId: {
        tag: "bool" | "u64" | "u256" | "bytes32" | "outcome";
    };
    ctxProgramRef: {
        tag: "bool" | "u64" | "u256" | "bytes32" | "outcome";
    };
    ctxImports: Ty;
    ctxStatements: Ty;
    ctxActs: Ty;
    ctxAccounts: Ty;
};
type Binary = 'eq' | 'lt' | 'le' | 'and' | 'or' | 'addChecked' | 'subChecked' | 'mulChecked' | 'divFloor';
export type Expr = {
    tag: 'litBool';
    b: boolean;
} | {
    tag: 'litU64' | 'litU256';
    n: bigint;
} | {
    tag: 'litBytes32';
    b: Uint8Array;
} | {
    tag: 'litBytes';
    b: Uint8Array;
    maxLen: number;
} | {
    tag: 'var';
    idx: number;
} | {
    tag: 'letBind';
    e1: Expr;
    body: Expr;
} | {
    tag: 'ite';
    cond: Expr;
    thenE: Expr;
    elseE: Expr;
} | {
    tag: 'matchOption';
    scrutinee: Expr;
    noneE: Expr;
    someBody: Expr;
} | {
    tag: 'matchVariant';
    scrutinee: Expr;
    branches: readonly Expr[];
} | {
    tag: 'noneOf';
    innerTy: Ty;
} | {
    tag: 'someOf' | 'widenU64ToU256' | 'encodeCanonical';
    e: Expr;
} | {
    tag: 'mkRecord';
    ty: Ty;
    fields: readonly Expr[];
} | {
    tag: 'getField';
    recE: Expr;
    fieldIdx: number;
} | {
    tag: 'mkVariant';
    variantTy: Ty;
    tagIdx: number;
    payloadE: Expr;
} | {
    tag: 'emptyVec';
    elemTy: Ty;
    maxLen: number;
} | {
    tag: 'vecLen';
    vecE: Expr;
} | {
    tag: 'vecGet';
    vecE: Expr;
    idxE: Expr;
} | {
    tag: 'fold';
    vecE: Expr;
    initE: Expr;
    stepBody: Expr;
} | {
    tag: Binary;
    a: Expr;
    b: Expr;
} | {
    tag: 'not';
    a: Expr;
} | {
    tag: 'mulDivFloor';
    a: Expr;
    b: Expr;
    denom: Expr;
} | {
    tag: 'sha256';
    bytesE: Expr;
} | {
    tag: 'decodeDatum';
    targetTy: Ty;
    bytesE: Expr;
} | {
    tag: keyof typeof contextTypes | 'ctxRedeemer' | 'accept';
} | {
    tag: 'ctxHasCap';
    principalE: Expr;
    capTagE: Expr;
} | {
    tag: 'reject';
    code: number;
};
export interface Program {
    version: 1;
    datumTy: Ty;
    redeemerTy: Ty;
    body: Expr;
}
export declare const typeDepth: (t: Ty) => number;
export declare const maxSerializedSize: (t: Ty) => number;
export declare function checkType(t: Ty): Ty;
export declare function isValueTy(t: Ty): boolean;
export interface ProgramBounds {
    maxSteps: bigint;
    maxScratchBytes: number;
    nodes: number;
    depth: number;
    foldNesting: number;
}
export declare function checkExpr(env: readonly Ty[], p: Program, expr: Expr): Ty;
export declare function checkProgram(p: Program): ProgramBounds;
export declare const staticMaxScratchBytes: (p: Program) => number;
export declare function staticMaxSteps(p: Program): bigint;
export declare function staticMaxSteps(env: readonly Ty[], p: Program, expr: Expr): bigint;
export declare function encodeProgram(p: Program): Uint8Array;
export declare function decodeProgram(data: Uint8Array): Program;
/** Chronolog CAS leaf containing the program and an empty link list. */
export declare function programRef(p: Program): CasRef;
export {};

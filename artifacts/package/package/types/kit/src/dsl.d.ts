import { programRef, type Expr, type Program, type Ty } from '../../crl-ref/src/index.js';
/**
 * A typed builder for CRL predicates. Binders are functions and fields have names, so a module never
 * counts de Bruijn indices; the result is an ordinary `Program`, checked when it is built.
 */
export declare class Term {
    readonly ty: Ty;
    readonly emit: (scope: number) => Expr;
    /** `emit` receives the number of binders in scope where the term is placed. */
    constructor(ty: Ty, emit: (scope: number) => Expr);
    get(name: string): Term;
    eq(other: Term): Term;
    ne(other: Term): Term;
    lt(other: Term): Term;
    le(other: Term): Term;
    /** Checked arithmetic: none on overflow, underflow or division by zero. */
    add(other: Term): Term;
    sub(other: Term): Term;
    mul(other: Term): Term;
    div(other: Term): Term;
    /** `this * by / over`, rounded down, over the exact product: none when `over` is 0 or the result does not fit. */
    mulDiv(by: Term, over: Term): Term;
    /** The value of an option, or `none`. */
    match(none: Term, some: (value: Term) => Term): Term;
    is(value: Term): Term;
    isNone(): Term;
    /** Whether the option holds a value `test` accepts. */
    has(test: (value: Term) => Term): Term;
    /** One branch per case of a variant; `otherwise` covers the cases left out. */
    cases(branches: Readonly<Record<string, (payload: Term) => Term>>, otherwise?: Term): Term;
    private elem;
    length(): Term;
    at(index: Term): Term;
    fold(init: Term, step: (element: Term, accumulator: Term) => Term): Term;
    any(test: (element: Term) => Term): Term;
    every(test: (element: Term) => Term): Term;
    contains(value: Term): Term;
    /** Decode canonical bytes as `ty`: none when they are not of it. */
    decode(ty: Ty): Term;
    sha256(): Term;
    /** A u64 as a u256. */
    wide(): Term;
    /** Evaluate once and use the value under `body`. */
    let(body: (value: Term) => Term): Term;
}
export declare const yes: Term;
export declare const no: Term;
export declare const u64: (n: bigint) => Term;
export declare const u256: (n: bigint) => Term;
export declare const id: (b: Uint8Array) => Term;
/** Text as bytes of a declared maximum length (scopes and roles use 64). */
export declare const label: (s: string, maxLen?: number) => Term;
export declare const not: (a: Term) => Term;
export declare const and: (...xs: Term[]) => Term;
export declare const or: (...xs: Term[]) => Term;
export declare const when: (cond: Term, then: Term, otherwise: Term) => Term;
export declare const accept: Term;
export declare const reject: (code: number) => Term;
/** Accept when every rule holds; otherwise refuse with the first broken rule's code. */
export declare const rules: (...checks: readonly (readonly [Term, number])[]) => Term;
/** What the kernel tells a predicate about the transition (Spec 04). */
export declare const tx: {
    readonly target: Term;
    readonly inputs: Term;
    readonly refs: Term;
    readonly outputs: Term;
    readonly deltas: Term;
    readonly signers: Term;
    readonly now: Term;
    readonly authorityCut: Term;
    readonly logId: Term;
    readonly domain: Term;
    readonly id: Term;
    readonly plan: Term;
    /** The digest of this very predicate. */
    readonly self: Term;
    readonly imports: Term;
    readonly statements: Term;
    readonly acts: Term;
    /** The accounts the transition touches; the first are those withdrawn from, so `Withdrawal: i` judges `tx.accounts.at(i)`. `Grant: i` judges the capability of `tx.outputs.at(i)`. */
    readonly accounts: Term;
    /** Whether `principal` signed the transition, or a statement it names, and has the role on the log now. False for a role the binding does not name. */
    readonly hasRole: (principal: Term, role: Term | string) => Term;
};
/** Branches of `tx.target.cases` for all that is done with an object or in its name: spending it, drawing on its accounts, granting and revoking. */
export declare const inItsName: (judged: Term) => {
    Input: () => Term;
    Withdrawal: () => Term;
    Grant: () => Term;
    Revocation: () => Term;
};
export declare const signedBy: (principal: Term) => Term;
/** `principal` signed, or someone used an `ActCap` that `principal` granted for `scope` on `target` and `amount`. */
export declare const actsFor: (principal: Term, scope: string, amount: Term, bound: Term) => Term;
/**
 * No output is allocated to an input: all that is paid here is a gift. A guard that counts what comes into an
 * account asks for this, or it would count what another guard's object owes there (Spec 03 §2.4).
 */
export declare const settlesNothing: Term;
/** Whether an output belongs to `owner` alone and carries no capability. */
export declare const paysTo: (output: Term, owner: Term) => Term;
/** Whether an object or output holds exactly one resource entry, `asset`. */
export declare const holdsExactly: (object: Term, asset: Term) => Term;
/** At least one output is allocated to input `index`, and every one that is passes `test`. */
export declare const allocated: (index: Term, test: (output: Term) => Term) => Term;
/** The object the predicate guards, as it is consumed at input `index`. */
export declare const self: (index: Term, test: (object: Term) => Term) => Term;
/** Whether `output` continues input `index` under the same guard and terms, with one asset and no capability. How much it holds is for the caller to judge. */
export declare const continues: (output: Term, index: Term) => Term;
/** A record of `ty` made of these fields. */
export declare function recordOf(ty: Ty, fields: Readonly<Record<string, Term>>): Term;
/** One case of a variant. */
export declare function variantOf(ty: Ty, name: string, payload: Term): Term;
export declare const someOf: (value: Term) => Term;
export declare const noneOf: (innerTy: Ty) => Term;
/** The SHA-256 of a value's canonical encoding. */
export declare const digestOf: (value: Term) => Term;
/** The owner of the accounts of the object `objectId` names (`objectPrincipal`), to require a payment into them by. */
export declare const principalOf: (objectId: Term) => Term;
/** The `importId` of version 0 of an object of a ledger, such as a message, which has no other version. */
export declare const objectImportId: (sourceLogId: Term, sourceDomainIdHash: Term, objectId: Term) => Term;
/** The sum of `of` over a vector. What would not fit in a u256 is left out: no sum of amounts that exist comes near. */
export declare const total: (xs: Term, of: (x: Term) => Term) => Term;
/** How much an object or output holds of a resource: 0 when none. */
export declare const held: (object: Term, resource: Term) => Term;
/** A checked program: `body` receives the guarded object's datum and the redeemer. */
export declare function predicate(datumTy: Ty, redeemerTy: Ty, body: (datum: Term, redeemer: Term) => Term): {
    program: Program;
    ref: ReturnType<typeof programRef>;
};

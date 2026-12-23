import { type Capability, type CapabilitySpec, type CommitteeConfig, type ExecutionSignable, type ImportSource, type ImportedRow, type LedgerImport, type LedgerRules, type ObjectRef, type OwnershipGuard, type ResourceDescriptor, type SignedStatement, type Transaction, type TransitionIntent, type VersionedObject } from '../../core/src/index.js';
import { History, LedgerState, type BatchContext, type LedgerGenesis, type PredicateRunner, type RulesHost, type TransitionResult } from '../../ledger-program/src/index.js';
import { type EscrowAgreement } from './escrow.js';
import { type IntentPlan, type LedgerRef, type Signer } from './intent.js';
/** A principal with a real ML-DSA-65 key from a fixed seed. For tests and examples only. */
export declare function testSigner(name: string): Signer;
export declare const owned: (who: Signer) => OwnershipGuard;
export declare function capability(spec: CapabilitySpec, more?: Partial<Capability>): Capability;
/** The interpreter of every ledger here: the reference evaluator. */
export declare const reference: PredicateRunner;
export declare const TEST_HOST: RulesHost;
/** The ledger `TestLedger` is. */
export declare const TEST_LEDGER: LedgerRef;
/** A ledger in memory that runs the kernel directly, one transition at a time. */
export declare class TestLedger {
    readonly signers: Signer[];
    readonly ref: LedgerRef;
    /** The ledgers and committees this one's authority configured. */
    sources: readonly ImportSource[];
    /** Who has which role on the log. */
    roles: readonly (readonly [who: Uint8Array, role: string])[];
    now: bigint;
    state: LedgerState;
    programs: 'open' | 'genesis';
    private count;
    constructor(signers: Signer[], genesis?: Omit<LedgerGenesis, 'logId' | 'domainId'>, ref?: LedgerRef);
    descriptor(issuer: Signer, name: string, more?: Partial<ResourceDescriptor>): ResourceDescriptor;
    /** The context of one more fact, authored now. */
    context(carried?: {
        statements?: readonly SignedStatement[];
        imports?: readonly LedgerImport[];
        evidence?: readonly Uint8Array[];
    }, more?: Partial<BatchContext>): BatchContext;
    /** Its history, when others check it (`checkable`). */
    history: History | null;
    /** From now on this ledger follows rules others can check, and remembers its steps. `home` has the vault. */
    checkable(home: TestLedger, more?: Partial<LedgerRules>): LedgerRules;
    /** A plan as the transaction it makes, with every key it needs. */
    transaction(plan: IntentPlan): Transaction;
    sign(plan: IntentPlan): TransitionIntent;
    /** Run a plan without keeping its result. */
    try(plan: IntentPlan, more?: Partial<BatchContext>): TransitionResult;
    /** Run a plan, keep its state and return its outputs; throws the refusal code. */
    apply(plan: IntentPlan): VersionedObject[];
    /** What another ledger may import of this one: an object, or a row, of its state as attested by `committee` with the keys of `signers`. */
    export(what: ObjectRef | ImportedRow, committee: CommitteeConfig, signers: readonly Signer[], more?: Partial<ExecutionSignable>): Promise<LedgerImport>;
    balance(who: Signer, resource: {
        resourceId: Uint8Array;
    }): bigint;
    /** The refusal code of a plan, or `accepted`. */
    outcome(plan: IntentPlan): string;
}
/** A ledger with one fixed-supply currency, `coins` objects of `amount` the buyer owns, and escrow purchases between two parties. */
export declare function purchase(ledger: LedgerRef, buyer: Signer, seller: Signer, options?: {
    coins?: number;
    amount?: bigint;
    deadlineMs?: bigint;
    arbiter?: Signer;
}): {
    ledger: LedgerRef;
    buyer: Signer;
    seller: Signer;
    usd: ResourceDescriptor;
    coins: VersionedObject[];
    genesis: {
        logId: Uint8Array<ArrayBufferLike>;
        domainId: string;
        programs: import("../../crl-ref/src/index.js").Program[];
        resources: ResourceDescriptor[];
        objects: VersionedObject[];
    };
    /** The terms over `documentDigest`, signed by both. */
    agree(documentDigest: Uint8Array): {
        deal: EscrowAgreement;
        statement: SignedStatement;
    };
    lock: (coin: ObjectRef, { deal, statement }: SignedDeal) => IntentPlan;
    settle(escrowed: ObjectRef, { deal }: SignedDeal, how: "Release" | "Refund", by?: Signer): IntentPlan;
};
export interface SignedDeal {
    deal: EscrowAgreement;
    statement: SignedStatement;
}
export type Purchase = ReturnType<typeof purchase>;

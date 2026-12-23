import { type IntentBody, type LedgerImport, type PredicateTarget, type SignedStatement, type VersionedObject } from '../../core/src/index.js';
import { type Program, type TransitionContext } from '../../crl-ref/src/index.js';
import type { Touched } from './accounts.js';
import type { Act } from './capabilities.js';
/** What a predicate sees of a transition (Spec 04): everything the kernel has checked, nothing it has not. */
export interface Checked {
    body: IntentBody;
    txId: Uint8Array;
    planId: Uint8Array;
    effectiveTimeMs: bigint;
    inputs: readonly VersionedObject[];
    outputs: readonly VersionedObject[];
    refs: readonly VersionedObject[];
    statements: readonly {
        digest: Uint8Array;
        statement: SignedStatement;
    }[];
    imports: readonly {
        importId: Uint8Array;
        target: PredicateTarget;
        from: LedgerImport;
        configured: boolean;
    }[];
    acts: readonly Act[];
    accounts: readonly Touched[];
    /** Roles the log's authority grants: `[principal, tag]`. */
    caps: TransitionContext['caps'];
    /** The guarded object in whose name output `i`'s capability is granted, and revocation `i` made. */
    grantors: readonly (VersionedObject | null)[];
    revokers: readonly (VersionedObject | null)[];
}
/** The context one predicate invocation runs on. A datum or redeemer that is not of the program's types is refused. */
export declare function predicateContext(t: Checked, target: PredicateTarget, program: Program, ref: Uint8Array, redeemer: Uint8Array): TransitionContext;

import { type ObjectRef, type ResourceEntry, type SignedStatement } from '../../core/src/index.js';
import { type Guarding } from './codec.js';
import { type Guarded, type LedgerRef, type NewOutput, type Signer } from './intent.js';
/**
 * Escrow: a buyer locks one asset (an amount or units) under an agreement buyer and seller signed.
 * Until the deadline the buyer or the agreement's arbiter releases it to the seller; from the
 * deadline on, or whenever the seller signs, it returns to the buyer. An arbiter may let someone
 * else decide with an `ActCap` of scope `escrow.release`. Any number of escrows settle in one
 * transition, each by the outputs allocated to it.
 */
export interface EscrowTerms {
    buyer: Uint8Array;
    seller: Uint8Array;
    arbiter: Uint8Array | null;
    asset: ResourceEntry;
    deadlineMs: bigint;
}
export interface EscrowAgreement extends EscrowTerms {
    documentDigest: Uint8Array;
}
export declare const ESCROW_AGREEMENT: Uint8Array<ArrayBufferLike>;
export declare const ESCROW_RELEASE_SCOPE = "escrow.release";
export declare const ESCROW_ERRORS: Readonly<Record<number, string>>;
export declare const EscrowDatumTy: import("../../crl-ref/src/index.js").Ty;
export declare const EscrowAgreementTy: import("../../crl-ref/src/index.js").Ty;
export declare const EscrowRedeemerTy: import("../../crl-ref/src/index.js").Ty;
export declare const escrow: import("../../crl-ref/src/index.js").Program, ESCROW_REF: import("../../core/src/index.js").CasRef;
export declare const signEscrowAgreement: (ledger: LedgerRef, a: EscrowAgreement, buyer: Signer, seller: Signer) => SignedStatement;
/** The terms of an object or output that is an escrow, with the digest of its agreement, or null. */
export declare const readEscrow: (object: Guarding) => (EscrowTerms & {
    agreement: Uint8Array;
}) | null;
/** The output that locks the asset; the intent must name the agreement among its statements. */
export declare const lockEscrow: (ledger: LedgerRef, t: EscrowTerms, agreement: SignedStatement) => NewOutput;
/** Settle one escrow: its input and the payout allocated to it. */
export declare function settleEscrow(object: ObjectRef, t: EscrowTerms, how: 'Release' | 'Refund'): {
    input: Guarded;
    output: NewOutput;
};

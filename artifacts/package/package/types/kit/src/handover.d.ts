import { type CommitteeConfig, type SignedStatement } from '../../core/src/index.js';
import { type Term } from './dsl.js';
import { type LedgerRef, type Signer } from './intent.js';
/**
 * How a contract that believes the committee of another ledger comes to believe the next one: that
 * committee says so itself. A handover is a statement signed by more than two thirds of its weight. It
 * names the contract, how many handovers that has seen, the committee that signs, member by member, and
 * the one that follows, so it can be used once and nowhere else. No role and no single key can stand in
 * for those signatures, and the contract asks for nothing the other ledger's own log says about it.
 *
 * A committee that lost too many of its keys cannot hand over, and nobody can for it. What is left then
 * is the way out each vault has.
 *
 * A member should sign one handover for each `era` of a contract: of two that were both signed, whoever
 * carries one first decides.
 */
export interface Handover {
    /** The object id of the vault or peer that is to believe the next committee, on the ledger the statement is for. */
    readonly contract: Uint8Array;
    /** How many handovers led to the committee that signs. */
    readonly era: bigint;
    readonly from: CommitteeConfig;
    /** The last state of its ledger that `from` stands by, not from the future. Of all it signed, a signed vault goes on believing only this one. */
    readonly last: {
        readonly root: Uint8Array;
        readonly throughMs: bigint;
    };
    readonly to: CommitteeConfig;
}
export declare const HANDOVER: Uint8Array<ArrayBufferLike>;
export declare const StateTy: import("../../crl-ref/src/index.js").Ty;
export declare const HandoverTy: import("../../crl-ref/src/index.js").Ty;
/**
 * What a contract does with the statements of a transition: `then` for its next handover, `otherwise` when they are not one. One that
 * is not for it, or not signed by those it believes, is refused, and so is one whose last state is not over yet: after a wrong clock or
 * unit in that one number, nothing the next committee signs would count until then.
 */
export declare const handover: (who: {
    readonly contract: Term;
    readonly trust: Term;
    readonly era: Term;
}, otherwise: Term, then: (h: Term) => Term) => Term;
/**
 * Sign a handover for a contract on `ledger`. Those who sign together, up to 16, make one statement; a
 * plan takes up to 16 statements, so members may as well sign one each and put them together.
 */
export declare function signHandover(ledger: LedgerRef, h: Handover, signers: readonly Signer[]): SignedStatement[];
/** What judging a handover may cost: a full committee, signed for by as many as fit in one transition. */
export declare const HANDOVER_FUEL = 1500000n;
/** What the statements of a handover say: they all say the same. `to` is the hash of the next committee. */
export declare function readHandover(statements: readonly SignedStatement[]): Pick<Handover, 'contract' | 'era' | 'last'> & {
    readonly to: Uint8Array;
};

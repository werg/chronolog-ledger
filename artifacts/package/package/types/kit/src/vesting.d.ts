import { type VersionedObject } from '../../core/src/index.js';
import { type Guarding } from './codec.js';
import type { IntentPlan, NewOutput } from './intent.js';
/**
 * Vesting: `total` of an asset becomes `beneficiary`'s over time, nothing before `cliffMs`, evenly
 * from `startMs` on, all of it at `endMs`. The beneficiary claims what has vested whenever they
 * like; what has not stays under the same terms. A `canceller`, if there is one, may stop it: what
 * has vested still goes to the beneficiary, the rest to the canceller. With all three times equal it
 * is a time lock.
 */
export interface VestingTerms {
    beneficiary: Uint8Array;
    canceller: Uint8Array | null;
    resourceId: Uint8Array;
    total: bigint;
    startMs: bigint;
    cliffMs: bigint;
    endMs: bigint;
}
export declare const VESTING_ERRORS: Readonly<Record<number, string>>;
export declare const VestingDatumTy: import("../../crl-ref/src/index.js").Ty;
export declare const VestingRedeemerTy: import("../../crl-ref/src/index.js").Ty;
export declare const vesting: import("../../crl-ref/src/index.js").Program, VESTING_REF: import("../../core/src/index.js").CasRef;
/** The output that locks `total` on these terms. */
export declare function vest(t: VestingTerms): NewOutput;
export declare const readVesting: (object: Guarding) => VestingTerms | null;
/** What of `t.total` has vested at `nowMs`, as the predicate counts it. */
export declare const vestedAt: (t: VestingTerms, nowMs: bigint) => bigint;
/** Claim all that has vested by `nowMs`; the fact must not be dated earlier. */
export declare function claimVested(object: VersionedObject, t: VestingTerms, nowMs: bigint): IntentPlan;
/** Stop a vesting at `atMs`, the author time of the fact: the beneficiary has what vested by then. */
export declare function cancelVesting(object: VersionedObject, t: VestingTerms, atMs: bigint): IntentPlan;

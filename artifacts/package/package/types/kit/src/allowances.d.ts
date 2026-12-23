import type { Capability, CapabilityLimits, ObjectRef, VersionedObject } from '../../core/src/index.js';
import { type Party } from './accounts.js';
import type { IntentPlan } from './intent.js';
/**
 * Allowances: `from` lets `to` spend named assets it owns, within limits the kernel counts. Collect
 * with `pay({ allowance })`, which takes exactly the amount out of `from`'s account. An allowance can
 * spend an object of `from`'s too, but then all the object holds counts, change included. With `recipients` it is a mandate: a subscription is an allowance to a
 * service, payable only to that service, with an amount per period. The holder may pass on part of
 * it when `delegationDepth` allows; `from` can revoke it, with everything passed on, at any time.
 */
export interface GrantTerms {
    from: Party;
    to: Uint8Array;
    limits?: Partial<CapabilityLimits>;
    validFromMs?: bigint;
    expiresAtMs?: bigint;
    delegationDepth?: number;
    commandId?: Uint8Array;
}
export interface AllowanceTerms extends GrantTerms {
    resourceIds: readonly Uint8Array[];
    recipients?: readonly Uint8Array[];
}
/** Leave to act for `from` where a contract asks for `scope`, on the object `target` and the agreement `bound` only, if given. */
export interface PowerTerms extends GrantTerms {
    scope: string;
    target?: Uint8Array;
    bound?: Uint8Array;
}
export declare const allow: (t: AllowanceTerms) => IntentPlan;
export declare const empower: (t: PowerTerms) => IntentPlan;
/** The holder passes on part of a capability. The new holder's use counts against the whole of it too. */
export declare function passOn(parent: VersionedObject, holder: Uint8Array, to: Uint8Array, narrower?: {
    limits?: Partial<CapabilityLimits>;
    spec?: Capability['spec'];
    expiresAtMs?: bigint;
    delegationDepth?: number;
}): IntentPlan;
/** End capabilities and everything passed on from them, by who granted or passed them on. */
export declare const revoke: (by: Party, ...capabilities: readonly ObjectRef[]) => IntentPlan;

import { type Capability, type CapabilitySpec, type GrantRecord, type IntentBody, type ResourceDescriptor, type PredicateTarget, type ProposedObject, type VersionedObject } from '../../core/src/index.js';
import { type ObjectOf, type Touched } from './accounts.js';
import type { Definitions } from './conservation.js';
/** An exercised `ActCap`, as predicates see it. */
export interface Act {
    capability: Capability;
    holder: Uint8Array | null;
    target: PredicateTarget;
    amount: bigint;
}
type Holder = VersionedObject & {
    capability: Capability;
};
/**
 * The grant records one transition reads and changes. Revocations come first, then uses; a use
 * counts against the capability and every ancestor, summed over the transition before the check.
 */
export declare class Grants {
    private readonly table;
    private readonly effectiveTimeMs;
    /** Records changed or created, by capability object id (hex). */
    readonly changed: Map<string, GrantRecord>;
    private readonly charges;
    constructor(table: {
        get(id: string): GrantRecord | undefined;
    }, effectiveTimeMs: bigint);
    private record;
    /** `may` holds for the signers, and for the guarded objects whose predicates will be asked (`revokingObject`). */
    revoke(id: Uint8Array, may: (principal: Uint8Array) => boolean): void;
    requireLive(o: Holder): void;
    charge(o: Holder, amount: bigint): void;
    /** Check every charge against its record's limits and count it, in the order first charged. */
    settle(): void;
    issue(id: Uint8Array, c: Capability, revoker: Uint8Array): void;
}
/**
 * The object whose predicate answers for revoking `id`: the nearest that granted or passed on it or an
 * ancestor. None when a signer may revoke it.
 */
export declare function revokingObject(table: {
    get(id: string): GrantRecord | undefined;
}, id: Uint8Array, signers: readonly Uint8Array[], objectOf: ObjectOf): VersionedObject | null;
/** The object in whose name an output's capability is granted: a new root allowance or power to act, by its grantor's accounts. */
export declare function grantingObject(o: ProposedObject, objectOf: ObjectOf): VersionedObject | null;
/** The static shape of a proposed capability. */
export declare function checkCapabilityShape(c: Capability): void;
/**
 * Stage 3: every withdrawal has its account owner's signature, a named use of a SpendCap, or, from a
 * guarded object's account, that object read or consumed, so its predicate judges it (stage 5). Every
 * input is spent by its owner's signature, its predicate (stage 5) or named uses of
 * SpendCaps; every mint and burn names its capability. A guarded object revokes as a signer does, and
 * its predicate judges that too. Revokes, charges `grants` and returns the
 * acts predicates see. A capability is held by a signer who owns it, or by the predicate that guards
 * it when the transition consumes it.
 */
export declare function authorize(b: IntentBody, inputs: readonly VersionedObject[], refs: readonly VersionedObject[], outputs: readonly VersionedObject[], definitions: Definitions, accounts: readonly Touched[], objectOf: ObjectOf, grants: Grants, effectiveTimeMs: bigint): Act[];
/**
 * Who may revoke a root capability: its grantor, or the one issuer of its resources, which must all
 * be defined and not of fixed supply.
 */
export declare function rootRevoker(s: CapabilitySpec, definition: (id: Uint8Array) => ResourceDescriptor | undefined): Uint8Array;
/**
 * Stage 4's capability half. An output carries a capability only as the unchanged successor of a
 * consumed one, as a root its grantor signs or, when that is a guarded object read or consumed here,
 * its predicate judges (for minting and burning, in the defining transition of the resources), or as a narrower child of one its holder names here. A child's limits are its
 * own: its uses count against its ancestors' too. Records every capability issued.
 */
export declare function checkCapabilityOutputs(b: IntentBody, inputs: readonly VersionedObject[], refs: readonly VersionedObject[], outputs: readonly VersionedObject[], objectOf: ObjectOf, grants: Grants, effectiveTimeMs: bigint): void;
export {};

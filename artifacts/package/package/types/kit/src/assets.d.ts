import { type Capability, type CapabilityLimits, type ObjectRef, type ResourceDescriptor, type ResourceEntry, type VersionedObject } from '../../core/src/index.js';
import type { IntentPlan, LedgerRef } from './intent.js';
/**
 * Assets: money, points, shares (amounts), and tickets, credentials, works (units). The issuer
 * defines one and mints its first supply in one transition; later supply needs a capability issued
 * in that same transition, so everyone can see from the definition on who may ever mint.
 */
export interface AssetTerms {
    name: string;
    kind?: ResourceDescriptor['kind'];
    decimals?: number;
    /** `fixed`: never more than the first supply. A number: that much at most in circulation. Default: as its capabilities allow. */
    supply?: 'fixed' | bigint;
    /** A predicate that judges every mint and burn. */
    policy?: ResourceDescriptor['policyPredicateRef'];
    /** Hash of the terms or the picture the asset stands for; default, of its name. */
    metadataDigest?: Uint8Array;
}
export declare function asset(ledger: LedgerRef, issuer: Uint8Array, t: AssetTerms): ResourceDescriptor;
/** An amount as people write it, `12.5`, for an asset of so many decimals. */
export declare function formatAmount(amount: bigint, decimals: number): string;
/** What a person typed as an amount, exactly; null unless it is one, above zero and with no more decimals than the asset has. */
export declare function parseAmount(text: string, decimals: number): bigint | null;
export declare const NO_LIMITS: CapabilityLimits;
/** A root capability; `more` narrows it. */
export declare const rootCapability: (spec: Capability["spec"], more?: Partial<Omit<Capability, "spec" | "lineage">>) => Capability;
export interface Grantee {
    to: Uint8Array;
    limits?: Partial<CapabilityLimits>;
    delegationDepth?: number;
}
export interface Issue {
    to: Uint8Array;
    entry: ResourceEntry;
    toAccount?: boolean;
}
export declare const sortIds: (ids: readonly Uint8Array[]) => Uint8Array<ArrayBufferLike>[];
/** Define an asset, mint its first supply and name who may mint or burn later. The issuer signs. */
export declare function defineAsset(d: ResourceDescriptor, first: readonly Issue[], may?: {
    mint?: Grantee;
    burn?: Grantee;
}): IntentPlan;
/** Mint more, by a `MintCap` its holder `by` uses. Give equal issues distinct command ids. */
export declare const issue: (cap: ObjectRef, by: Uint8Array, to: readonly Issue[], commandId?: Uint8Array) => IntentPlan;
/** Burn everything `object` holds of one asset, by a `BurnCap` its owner holds too. */
export declare function burn(cap: ObjectRef, object: VersionedObject, by: Uint8Array): IntentPlan;
/** Give `entry` out of `objects` that `from` owns; what is left stays with `from` in one object. */
export declare function transfer(objects: readonly VersionedObject[], from: Uint8Array, to: Uint8Array, entry: ResourceEntry): IntentPlan;

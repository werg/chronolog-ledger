import { type CborVal } from './cbor.js';
import { type U256 } from './u256.js';
/**
 * Spec 03's types and codecs: objects, resources, capabilities, signed statements and the intent a
 * transition's signers sign. The kernel knows no module; a module is a predicate over these types.
 * Quantities are bigint in memory and bstr(32) on the wire.
 */
type Bytes32 = Uint8Array;
type U64 = bigint;
type CasRef = readonly ['cas', Bytes32];
export interface ObjectRef {
    objectId: Bytes32;
    version: U64;
}
/** An amount of a fungible resource, or a sorted, non-empty set of units of a non-fungible one. */
export type ResourceEntry = {
    resourceId: Bytes32;
    amount: U256;
} | {
    resourceId: Bytes32;
    units: Bytes32[];
};
export declare const isUnits: (r: ResourceEntry) => r is Extract<ResourceEntry, {
    units: Bytes32[];
}>;
/** How much an entry counts against a supply or a capability's limit: its amount, or its number of units. */
export declare const quantity: (r: ResourceEntry) => U256;
export interface ResourceDescriptor {
    resourceId: Bytes32;
    kind: 'fungible' | 'non-fungible';
    originLogId: Bytes32;
    originDomainId: string;
    issuerPrincipalId: Bytes32;
    salt: Bytes32;
    displayDecimals: number;
    /** `fixed`: only the defining transition mints. `capped`: `maxSupply` bounds what circulates.
     * `predicate-controlled`: the policy predicate alone decides every mint and burn; none needs a capability, but one that is named must allow it. */
    supplyPolicy: 'fixed' | 'capability-controlled' | 'capped' | 'predicate-controlled';
    maxSupply: U256 | null;
    policyPredicateRef: CasRef | null;
    metadataDigest: Bytes32;
}
export interface SupplyRecord {
    resourceId: Bytes32;
    totalMinted: U256;
    totalBurned: U256;
    circulating: U256;
}
export type OwnershipGuard = {
    kind: 'immutable';
} | {
    kind: 'ownedByPrincipal';
    principalId: Bytes32;
} | {
    kind: 'ownedByPredicate';
    predicateRef: CasRef;
    paramsDigest: Bytes32;
    checkOnInit: boolean;
} | {
    kind: 'sharedByPredicate';
    domainId: string;
    predicateRef: CasRef;
    paramsDigest: Bytes32;
};
export type CapabilitySpec = {
    kind: 'MintCap';
    resourceIds: Bytes32[];
} | {
    kind: 'BurnCap';
    resourceIds: Bytes32[];
}
/** Spend what `grantor` owns, to `allowedRecipients` only unless null. */
 | {
    kind: 'SpendCap';
    grantor: Bytes32;
    resourceIds: Bytes32[];
    allowedRecipients: Bytes32[] | null;
}
/** Act for `grantor` in `scope`; predicates decide what that is worth. */
 | {
    kind: 'ActCap';
    grantor: Bytes32;
    scope: string;
    targetObjectId: Bytes32 | null;
    boundDigest: Bytes32 | null;
};
/** What may be used of a capability, its descendants included: in all, in one transition, and in one period of `lengthMs`. */
export interface CapabilityLimits {
    total: U256 | null;
    perTx: U256 | null;
    period: {
        lengthMs: U64;
        amount: U256;
    } | null;
}
export interface TemporalBound {
    validFromMs: U64 | null;
    expiresAtMs: U64 | null;
    expiresAtAuthorityCutMs: U64 | null;
}
/**
 * Authority an object carries. The capability is identified by its object's id, which a successor
 * keeps. `lineage` names its ancestors from the root down, the parent last: revoking any of them
 * revokes it, and its use counts against the limits of them all (`GrantRecord`).
 */
export interface Capability {
    spec: CapabilitySpec;
    limits: CapabilityLimits;
    temporalBound: TemporalBound;
    minAuthorityCutMs: U64;
    /** How many more levels may be delegated below this capability. */
    delegationDepth: number;
    lineage: Bytes32[];
}
export declare const MAX_DELEGATION_DEPTH = 8;
export declare const MAX_SCOPE_BYTES = 64;
export interface VersionedObject {
    objectId: Bytes32;
    version: U64;
    domainId: string;
    ownership: OwnershipGuard;
    resources: ResourceEntry[];
    datum: Uint8Array;
    capability: Capability | null;
    provenance: {
        originLogId: Bytes32;
        originDomainId: string;
        createdTxId: Bytes32;
    };
}
/** A new object, the next version of a consumed one, or value paid into its owner's accounts: no object then. */
export type ProposedIdentity = {
    kind: 'fresh';
} | {
    kind: 'successor';
    inputIndex: number;
} | {
    kind: 'account';
};
export interface ProposedObject {
    identity: ProposedIdentity;
    ownership: OwnershipGuard;
    resources: ResourceEntry[];
    datum: Uint8Array;
    capability: Capability | null;
    /**
     * The predicate-guarded input this output settles, or null. A predicate judges the outputs
     * allocated to its own input, so two inputs can never count one output.
     */
    allocatedTo: number | null;
}
export type ReadOnlyRef = {
    kind: 'object';
    objectRef: ObjectRef;
}
/** Something of another ledger's state, for the predicate at `target` to act on. */
 | {
    kind: 'import';
    importId: Bytes32;
    target: PredicateTarget;
} | {
    kind: 'statement';
    digest: Bytes32;
};
/**
 * What a predicate is run to judge. The last three are what is done in the name of a guarded object,
 * under the principal of its accounts: a `withdrawal`, the `grant` of an output's capability, and the
 * `revocation` of one.
 */
export type PredicateTarget = {
    kind: 'input' | 'output' | 'resourceDelta' | 'withdrawal' | 'grant' | 'revocation';
    index: number;
};
/** One named use of a capability. The kernel never searches for one. */
export interface CapabilityUse {
    capRef: ObjectRef;
    use: {
        kind: 'spend';
        inputIndex: number;
        resourceId: Bytes32;
    } | {
        kind: 'act';
        target: PredicateTarget;
        amount: U256;
    } | {
        kind: 'withdraw';
        withdrawalIndex: number;
    };
}
/**
 * Value taken out of an account of a fungible resource. `principalId` is a principal, or the
 * `objectPrincipal` of a guarded object this transition reads or consumes, whose predicate then
 * judges the withdrawal under a target of its own. What is paid in is an output
 * (`ProposedIdentity`).
 */
export interface Withdrawal {
    principalId: Bytes32;
    resourceId: Bytes32;
    amount: U256;
}
export interface ResourceDelta {
    entry: ResourceEntry;
    direction: 'mint' | 'burn';
    /** Null only for a mint of a resource this same intent defines. */
    authorizingCapRef: ObjectRef | null;
}
export interface TargetedRedeemer {
    target: PredicateTarget;
    redeemer: Uint8Array;
    fuelLimit: U64;
}
export interface IntentBody {
    logId: Bytes32;
    domainId: string;
    authorityCutMs: U64;
    requiredSigners: Bytes32[];
    consumedInputs: ObjectRef[];
    /** Sorted by principal, then resource; one for each account. */
    withdrawals: Withdrawal[];
    readOnlyRefs: ReadOnlyRef[];
    capabilityUses: CapabilityUse[];
    /** Capabilities (object ids) revoked from this transition on, with everything delegated under them. */
    revocations: Bytes32[];
    /** Canonical CRL programs this transition adds to the ledger's programs (`encodeProgram`). */
    programs: Uint8Array[];
    definitions: ResourceDescriptor[];
    proposedOutputs: ProposedObject[];
    resourceDeltas: ResourceDelta[];
    redeemersByTarget: TargetedRedeemer[];
    declaredBounds: {
        maxFuel: U64;
        maxOutputs: number;
        maxDatumBytes: number;
        validFromMs: U64 | null;
        validUntilMs: U64 | null;
    };
    commandId: Bytes32 | null;
}
export interface TransitionIntent {
    body: IntentBody;
    signatures: Uint8Array[];
}
/**
 * Something principals signed outside the transaction: an agreement, a vote, a quote. `typeId` is
 * the hash of the type's name (`statementType`); `payload` is canonical CBOR the type defines. Each
 * signer signs the digest. The intent names the statements it uses, so its signers commit to them.
 */
export interface StatementCore {
    logId: Bytes32;
    domainId: string;
    authorityCutMs: U64;
    typeId: Bytes32;
    signers: Bytes32[];
    payload: Uint8Array;
}
export interface SignedStatement {
    core: StatementCore;
    signatures: Uint8Array[];
}
/** The consuming fact's position in authored order is `(authorTimeMs, factId)`. */
/** Who used up a version of an object and when. `object` is the hash of its canonical bytes, so that what it said can still be told (Spec 07 §4). */
export interface ConsumedMarker {
    txId: Bytes32;
    factId: Bytes32;
    authorTimeMs: U64;
    object: Bytes32;
}
/**
 * What the ledger keeps of a capability from its issue on, by object id. The object says who holds
 * it; this says what is left of it, so a use reads the capability and never has to consume it.
 */
export interface GrantRecord {
    limits: CapabilityLimits;
    lineage: Bytes32[];
    /** Who may revoke it: its grantor, the issuer of its resources, or the holder who delegated it (null for a predicate). */
    revoker: Bytes32;
    revoked: boolean;
    /** Used so far; zero without a total. */
    used: U256;
    /** The latest period (`effectiveTimeMs / lengthMs`) it was used in, and what was used in it. Zero without a period limit. */
    period: U64;
    usedInPeriod: U256;
}
/** What a principal, or a guarded object, has of one fungible resource outside objects. An empty account has no record. */
export interface AccountRecord {
    balance: U256;
}
/** A unit that was ever minted. The record outlives a burn, so the unit can never be minted again. */
export interface UnitMarker {
    mintTxId: Bytes32;
}
export declare const encodeResourceDescriptor: (d: ResourceDescriptor) => CborVal;
export declare const encodeSupplyRecord: (s: SupplyRecord) => CborVal;
export declare const encodeGrantRecord: (g: GrantRecord) => CborVal;
export declare const encodeAccountRecord: (a: AccountRecord) => CborVal;
export declare const encodeCapability: (c: Capability) => CborVal;
export declare const encodeVersionedObject: (o: VersionedObject) => CborVal;
export declare function encodeIntentBody(b: IntentBody): CborVal;
export declare const encodeTransitionIntent: (i: TransitionIntent) => CborVal;
export declare const encodeStatementCore: (s: StatementCore) => CborVal;
export declare const encodeSignedStatement: (s: SignedStatement) => CborVal;
export declare const OBJECT_PRINCIPAL = "chronolog-ledger/object-principal/v1";
/**
 * The id under which a predicate-guarded object has accounts. Anyone can pay into them; only a
 * withdrawal its predicate accepts takes out of them, and the object need not be consumed. A successor
 * keeps the object's id and with it the accounts. The preimage is one CBOR map, not a prefixed one,
 * so a predicate can compute it (`principalOf` in the kit); it can never be a key's `principalId`.
 */
export declare const objectPrincipal: (objectId: Bytes32) => Bytes32;
export declare const txId: (body: IntentBody) => Uint8Array<ArrayBufferLike>;
/**
 * The transition without who signs it and what statements it relies on. Someone can therefore agree
 * to exactly this transition in a statement, before it is known who else will. A ledger accepts a
 * plan once, whoever signs it, so what was agreed to in this way happens at most once. Two equal
 * plans that are both meant differ by their `commandId`.
 */
export declare const planId: (body: IntentBody) => Uint8Array<ArrayBufferLike>;
export declare const statementType: (name: string) => Uint8Array<ArrayBufferLike>;
export declare const statementDigest: (core: StatementCore) => Uint8Array<ArrayBufferLike>;
export declare function requestKey(b: IntentBody): Bytes32 | null;
type Encoded = CborVal | Uint8Array;
export declare const decodeIntentBody: (v: Encoded) => IntentBody;
export declare const decodeTransitionIntent: (v: Encoded) => TransitionIntent;
export declare const decodeVersionedObject: (v: Encoded) => VersionedObject;
export declare const decodeSignedStatement: (v: Encoded) => SignedStatement;
export declare const decodeResourceDescriptor: (v: Encoded) => ResourceDescriptor;
export declare const decodeSupplyRecord: (v: Encoded) => SupplyRecord;
export declare const decodeConsumedMarker: (v: Encoded) => ConsumedMarker;
export declare const decodeGrantRecord: (v: Encoded) => GrantRecord;
export declare const decodeAccountRecord: (v: Encoded) => AccountRecord;
export declare const decodeUnitMarker: (v: Encoded) => UnitMarker;
export {};

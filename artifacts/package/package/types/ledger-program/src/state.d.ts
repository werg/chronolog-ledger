import { type AccountRecord, type Bytes32, type ConsumedMarker, type GrantRecord, type ResourceDescriptor, type SupplyRecord, type UnitMarker, type VersionedObject } from '../../core/src/index.js';
import { type Program } from '../../crl-ref/src/index.js';
/**
 * The ledger topic's state on a page log: the root of the ledger's tables, one order-keyed
 * Chronolog prolly tree (`chronolog:prolly` in the reducer, `@chronolog/prolly` in Node). The
 * checkpoint stateRoot commits to this JSON, the JSON to the tables root, and the root to every
 * entry: one commitment chain.
 *
 * Every table entry is the key `<table>/<lowercase hex table key>` and the value the lowercase hex
 * of the table value's canonical ledger CBOR (`tableKey`). `pending` holds entries not yet in the
 * tree: a binding's initial state carries its genesis there (a replica's CAS need not hold any
 * genesis nodes), and the first accepted transition commits them.
 * TODO(upstream: peer CAS fetch over the fact protocol; then bind the genesis as a tables root and drop `pending`).
 */
export interface LedgerStateJson {
    readonly format: typeof LEDGER_STATE_FORMAT;
    /** The tables root, `cas:sha256-<hex>`: the ledger's state commitment (`domainStateRoot`). */
    readonly tables: string;
    readonly pending?: Readonly<Record<string, string>>;
}
export declare const LEDGER_STATE_FORMAT = "chronolog-ledger-state/v3";
/** The prolly domain of the ledger tables tree (order-keyed, Chronolog's default chunker 32/4/256). */
export declare const TABLES_DOMAIN = "chronolog-ledger/tables/v1";
/** The empty tables tree's root (pinned by conformance/prolly-parity.test.ts against both backends). */
export declare const EMPTY_TABLES_ROOT = "cas:sha256-c8d2a2faffac41f71f26c294b42fd997ce116a1c15dc9bcbf768baf30e05b840";
/**
 * `objects`, `accounts`, `consumed`, `definitions` and `supply` hold value; `units` every non-fungible unit ever
 * minted; `grants` what is left of every capability ever issued; `programs` the predicates this ledger may run, by ref; `intentions` the effects accepted
 * transitions wrote, by Chronolog effect id, which `chronolog/effects` checks releases against.
 */
export type TableName = 'objects' | 'accounts' | 'consumed' | 'definitions' | 'supply' | 'units' | 'grants' | 'programs' | 'imports' | 'requests' | 'receipts' | 'intentions';
export declare const tableKey: (table: TableName, keyHex: string) => string;
/** The key of an import used up for `actor`: the object, the owner of its accounts, or the resource whose predicate acted on it. */
export declare const importKey: (actor: Uint8Array, id: Uint8Array) => string;
export interface Receipt {
    readonly txId: string;
    readonly outcomeDigest: string;
}
/** An effect payload: text, lists and maps of text, the same value in JSON and in ledger CBOR. */
export type EffectValue = string | readonly EffectValue[] | {
    readonly [key: string]: EffectValue;
};
export interface EffectIntention {
    readonly id: string;
    readonly topic: string;
    readonly payload: EffectValue;
}
export interface ImportMarker {
    txId: Bytes32;
    atMs: bigint;
    sourceLogId: Bytes32;
    sourceDomainId: string;
}
/** A mutation of the tables tree, as `chronolog:prolly`'s `mutate` takes it. */
export type TableOp = {
    readonly type: 'set';
    readonly key: string;
    readonly value: string;
} | {
    readonly type: 'delete';
    readonly key: string;
};
/**
 * The tables tree's store: `chronolog:prolly` in the QuickJS reducer, Chronolog's prolly over a CAS
 * in Node. Roots are `cas:sha256-` references; both backings produce byte-identical roots.
 */
export interface LedgerTablesBackend {
    /** Create (store) the empty tree and return its root. */
    empty(): string;
    get(root: string, key: string): string | null;
    mutate(root: string, ops: readonly TableOp[]): string;
    /** Every entry whose key starts with `prefix`, in key order. */
    range(root: string, prefix: string): readonly {
        readonly key: string;
        readonly value: string;
    }[];
    /** A node of a tree by its hash, null when it is not held. For running a transition over nodes alone (`tablesOver`). */
    node(hash: string): TableNode | null;
}
/** A node of the tables tree as Chronolog stores it: its bytes and the hashes (hex) it links. */
export interface TableNode {
    readonly bytes: Uint8Array;
    readonly links: readonly string[];
}
/** A node the backing store does not hold (a witness that omits one). */
export declare class MissingTableNode extends Error {
    readonly hash: string;
    constructor(hash: string);
}
/** The backing `new LedgerState` uses when given none (the Node entry registers Chronolog's prolly). */
export declare function setDefaultTablesBackend(backend: LedgerTablesBackend): void;
export declare function defaultTablesBackend(): LedgerTablesBackend;
/** The tree with the writes of one execution not yet committed. */
declare class TablesView {
    readonly backend: LedgerTablesBackend;
    root: string;
    overlay: Map<string, string | null>;
    constructor(backend: LedgerTablesBackend, root: string, overlay: Map<string, string | null>);
    read(key: string): string | null;
    write(key: string, value: string | null): void;
    keys(prefix: string): string[];
    commit(): string;
}
/** One table of the tree, decoding only what a transition touches. Keys are lowercase hex. */
export declare class LedgerTable<T> {
    private readonly view;
    private readonly name;
    private readonly decode;
    private readonly pack;
    private readonly cache;
    constructor(view: () => TablesView, name: TableName, decode: (b: Uint8Array) => T, pack: (x: T) => Uint8Array);
    has(key: string): boolean;
    get(key: string): T | undefined;
    set(key: string, value: T): this;
    delete(key: string): boolean;
    /** The table's keys (lowercase hex) that start with `start`, sorted. */
    keys(start?: string): string[];
    /** Bytes as stored: the canonical CBOR of the table value. */
    bytes(key: string): Uint8Array | undefined;
    private raw;
}
export declare const objectBytes: (o: VersionedObject) => Uint8Array<ArrayBufferLike>;
export declare const supplyBytes: (r: SupplyRecord) => Uint8Array<ArrayBufferLike>;
export declare const descriptorBytes: (d: ResourceDescriptor) => Uint8Array<ArrayBufferLike>;
export declare const receiptBytes: (r: Receipt) => Uint8Array<ArrayBufferLike>;
/** The kernel's view of the ledger topic. Execution forks before writing any table. */
export declare class LedgerState {
    readonly logId: Bytes32;
    readonly domainId: string;
    private view;
    readonly objects: LedgerTable<VersionedObject>;
    /** By principal and resource (`accountKey`). */
    readonly accounts: LedgerTable<AccountRecord>;
    readonly consumed: LedgerTable<ConsumedMarker>;
    readonly definitions: LedgerTable<ResourceDescriptor>;
    readonly supply: LedgerTable<SupplyRecord>;
    /** What this ledger has acted on of others, by who acted and `importId` (`importKey`). */
    readonly imports: LedgerTable<ImportMarker>;
    readonly requests: LedgerTable<Receipt>;
    readonly receipts: LedgerTable<Receipt>;
    readonly units: LedgerTable<UnitMarker>;
    readonly grants: LedgerTable<GrantRecord>;
    readonly programs: LedgerTable<Program>;
    readonly intentions: LedgerTable<EffectIntention>;
    constructor(logId: Bytes32, domainId: string, json?: LedgerStateJson, backend?: LedgerTablesBackend | undefined);
    get backend(): LedgerTablesBackend;
    fork(): LedgerState;
    /** The same tables, with the writes not yet in the tree, over another store. */
    on(backend: LedgerTablesBackend): LedgerState;
    /** Writes not yet in the tree, as table entries (a deletion is null). */
    pendingEntries(): IterableIterator<[string, string | null]>;
    /** Commit pending writes and return the tables root (`cas:sha256-<hex>`). */
    tablesRoot(): string;
    toJson(): LedgerStateJson;
}
/** The ledger's state commitment: the 32 bytes of its tables root (`domainStateRoot` everywhere). */
export declare function ledgerStateRoot(state: LedgerState): Bytes32;
export declare function emptyState(): LedgerStateJson;
export {};

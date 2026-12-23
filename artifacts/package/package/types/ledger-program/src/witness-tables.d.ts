import { type LedgerTablesBackend } from './state.js';
/** A node of the tables tree as Chronolog stores it: its bytes and the 32-byte hashes it links. */
export interface WitnessNode {
    bytes: Uint8Array;
    links: Uint8Array[];
}
/** The nodes as `Evidence.witness` carries them. */
export declare const encodeNodes: (nodes: readonly WitnessNode[]) => Uint8Array;
export declare const decodeNodes: (raw: Uint8Array) => WitnessNode[];
/**
 * Tables computed here, over nodes that `source` hands out by hash and what is written over them, in
 * memory. Pure, so it runs in the reducer as in Node, and reads the same nodes wherever it runs. It
 * reads at most `limit` bytes of them, each once, and refuses the transition that asks for more.
 */
export declare function tablesOver(source: LedgerTablesBackend['node'], limit?: number): LedgerTablesBackend;
/**
 * Tables that hold only the nodes of a witness, with no store of the replica's own behind them: that one
 * replica happens to hold a node the witness lacks makes no difference (`MissingTableNode`). A node is
 * known by the hash of its bytes and links, so a forged one is one nothing names.
 */
export declare function witnessTables(nodes: readonly WitnessNode[]): LedgerTablesBackend;

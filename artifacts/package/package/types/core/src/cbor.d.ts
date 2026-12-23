export type CborVal = {
    tag: 'uint';
    value: bigint;
} | {
    tag: 'bytes';
    value: Uint8Array;
} | {
    tag: 'text';
    value: string;
} | {
    tag: 'bool';
    value: boolean;
} | {
    tag: 'null';
} | {
    tag: 'array';
    items: CborVal[];
} | {
    tag: 'map';
    entries: [CborVal, CborVal][];
};
export declare const MAX_CBOR_DEPTH = 32;
/** What holds many transitions, such as a request. */
export declare const MAX_CBOR_BYTES: number;
/** One transition, statement, import or piece of evidence. */
export declare const MAX_PART_BYTES: number;
export declare const uint: (value: bigint) => CborVal;
export declare const bytes: (value: Uint8Array) => CborVal;
export declare const text: (value: string) => CborVal;
export declare const bool: (value: boolean) => CborVal;
export declare const nil: CborVal;
export declare const array: (items: CborVal[]) => CborVal;
export declare const map: (entries: [CborVal, CborVal][]) => CborVal;
export declare const record: (fields: Record<string, CborVal>) => CborVal;
/** For plain schema records. Convert fixed-width U256 and tuple fields before calling. */
export declare function toCbor(value: unknown, depth?: number): CborVal;
export declare function asRecord(v: CborVal): Record<string, CborVal>;
export declare function expectTag<T extends CborVal['tag']>(v: CborVal | undefined, tag: T): Extract<CborVal, {
    tag: T;
}>;
export declare function encodeLedgerCbor(value: CborVal, maxBytes?: number): Uint8Array;
export declare function decodeLedgerCbor(input: Uint8Array, maxBytes?: number): CborVal;

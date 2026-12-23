import { type CborVal } from './cbor.js';
import { type U256 } from './u256.js';
/**
 * Strict schema readers over ledger CBOR. A record reader refuses extra fields as well as missing
 * ones, so nothing a signer committed to can be projected away.
 */
export type Reader<T> = (v: CborVal) => T;
export declare function checkIndex(index: number, max?: number): number;
export declare function fields<T extends object>(schema: {
    [K in keyof T]-?: Reader<T[K]>;
}): Reader<T>;
export declare function oneOf<const T extends readonly string[]>(...choices: T): Reader<T[number]>;
/** Dispatch on a record's `kind`; each case reads the whole record, `kind` included. */
export declare function byKind<T>(cases: Readonly<Record<string, Reader<T>>>): Reader<T>;
export declare const nullable: <T>(read: Reader<T>) => Reader<T | null>;
export declare const list: <T>(read: Reader<T>) => Reader<T[]>;
export declare const raw: Reader<Uint8Array>;
export declare const digest: Reader<Uint8Array>;
export declare const signature: Reader<Uint8Array>;
export declare const amount: Reader<U256>;
export declare const str: (v: CborVal | undefined) => string;
export declare const flag: Reader<boolean>;
export declare const u64: Reader<bigint>;
export declare const indexUpTo: (max: number) => Reader<number>;
export declare const u32: Reader<number>;
/** Bytes that are themselves canonical ledger CBOR. */
export declare const canonical: Reader<Uint8Array>;
export declare const casRef: Reader<readonly ['cas', Uint8Array]>;
export declare const readValue: <T>(v: CborVal | Uint8Array, read: Reader<T>) => T;
/** One transition, statement, import or piece of evidence. */
export declare const readPart: <T>(v: CborVal | Uint8Array, read: Reader<T>) => T;

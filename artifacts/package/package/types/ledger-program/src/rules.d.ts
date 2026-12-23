import { type ObjectRef } from '../../core/src/index.js';
/** A transition the rules refuse. The kernel returns it as a result; anything else it throws is a host fault. */
export declare class Rejection extends Error {
    readonly code: string;
    constructor(code: string);
}
export declare function requireRule(condition: unknown, code: string): asserts condition;
/** Run a codec; malformed data is refused with `code`. */
export declare function guardCodec<T>(fn: () => T, code?: string): T;
export declare const sum: (a: bigint, b: bigint) => bigint;
export declare const encode: (x: unknown) => Uint8Array<ArrayBufferLike>;
export declare const contains: (list: readonly Uint8Array[], id: Uint8Array) => boolean;
export declare const strictlySorted: (ids: readonly Uint8Array[]) => boolean;
export declare const sameRef: (a: ObjectRef, b: ObjectRef) => boolean;
export declare const consumedKey: (r: ObjectRef) => Uint8Array<ArrayBufferLike>;
export declare const refKey: (r: ObjectRef) => string;

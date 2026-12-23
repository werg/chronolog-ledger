import { asRecord, type CborVal, type OwnershipGuard, type VersionedObject } from '../../core/src/index.js';
import type { programRef } from '../../crl-ref/src/index.js';
type Ref = ReturnType<typeof programRef>;
export declare const wire: (x: unknown) => Uint8Array<ArrayBufferLike>;
/** The redeemer of a variant with unit cases. */
export declare const action: (name: string) => Uint8Array<ArrayBufferLike>;
export declare const none: Uint8Array<ArrayBuffer>;
/** An object whose predicate decides how it is spent, and does not judge its creation. */
export declare const guardedBy: (ref: Ref) => OwnershipGuard;
/** What reading terms needs: an object, or an output that would become one. */
export type Guarding = Pick<VersionedObject, 'ownership' | 'datum'>;
/**
 * The terms of an object a module guards, or null for any other object. Anyone may create an object
 * under any guard, so whoever is to rely on one reads its terms first.
 */
export declare function readTerms<T>(object: Guarding, ref: Ref, read: (fields: ReturnType<typeof asRecord>) => T, write: (terms: T) => Uint8Array): T | null;
/** The redeemer of a predicate that asks for nothing. */
export declare const UNIT: Uint8Array<ArrayBufferLike>;
/** An object whose predicate also judges its creation, so that what its datum says was true. */
export declare const judgedBy: (ref: Ref) => {
    kind: "ownedByPredicate";
    predicateRef: import("../../core/src/index.js").CasRef;
    paramsDigest: Uint8Array<ArrayBuffer>;
    checkOnInit: boolean;
};
type Fields = Record<string, CborVal>;
/** The case and fields of an object `judgedBy` guards; null for any other. */
export declare function readJudged(o: Guarding, ref: Ref): {
    name: string;
    fields: Fields;
} | null;
export declare const id32: (f: Fields, k: string) => Uint8Array<ArrayBufferLike>, int: (f: Fields, k: string) => bigint;
export declare const amountOf: (f: Fields, k: string) => bigint;
export declare const optionOf: <T>(v: CborVal | undefined, read: (x: CborVal) => T) => T | null;
export declare const optional: (x: unknown) => ({} | undefined)[] | null;
export {};

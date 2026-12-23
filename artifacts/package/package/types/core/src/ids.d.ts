/** Ledger identifiers and hash domains, over Chronolog's SHA-256 and byte helpers. */
export { compareBytes, concatBytes, equalBytes, utf8 } from '@chronolog/peer-session/canonical';
export declare const sha256: (data: Uint8Array) => Uint8Array;
export declare const toHex: (a: Uint8Array) => string;
export declare const fromHex: (hex: string) => Uint8Array;
export declare function fixedBytes(b: Uint8Array, size?: number): Uint8Array;
export declare function uint32be(n: number): Uint8Array;
export declare function encodeUtf8LenPrefixed(s: string): Uint8Array;
declare const tags: Readonly<{
    executionFrontier: "chronolog/execution-frontier/v1";
    inputFrontier: "chronolog/input-frontier/v1";
}>;
export type HashDomain = keyof typeof tags;
export declare function hashDomain(key: HashDomain, payload: Uint8Array): Uint8Array;
export declare function prefixedHash(prefix: string, ...parts: Uint8Array[]): Uint8Array;
export declare const principalId: (key: Uint8Array) => Uint8Array<ArrayBufferLike>;
export declare const resourceId: (log: Uint8Array, domain: string, issuer: Uint8Array, salt: Uint8Array) => Uint8Array<ArrayBufferLike>;
export declare const freshObjectId: (tx: Uint8Array, index: number) => Uint8Array<ArrayBufferLike>;
export declare const sigPayload: (log: Uint8Array, domain: string, tx: Uint8Array) => Uint8Array<ArrayBufferLike>;
export declare const effectId: (tx: Uint8Array, index: number) => Uint8Array<ArrayBufferLike>;
export declare const effectPayloadDigest: (payload: Uint8Array) => Uint8Array<ArrayBufferLike>;

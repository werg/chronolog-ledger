import type { VerifiedClaim } from './types.js';
export declare const isVerifiedClaim: (v: unknown) => v is VerifiedClaim;
export declare function localHandle(c: VerifiedClaim): VerifiedClaim;
export declare function claimSnapshot(handle: VerifiedClaim): VerifiedClaim | undefined;

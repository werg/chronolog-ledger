import { verifyMLDSA65Sync as chronologVerifyMLDSA65Sync } from '@chronolog/peer-session/kernel'
import { principalId, toHex } from './ids.js'

// ML-DSA-65 is Chronolog's zero-import wasm module (@chronolog/protocol mldsa65.wasm), the same
// verifier every Chronolog runtime uses. workerd and other runtimes without run-time wasm compilation
// call installMLDSA65Module with the compiled module before the first verification.
export { installMLDSA65Module, mldsa65PublicKeyFromSeedSync, signMLDSA65Sync } from '@chronolog/peer-session'
/** ML-DSA-65.Verify (FIPS 204) with Chronolog's `chronolog/ML-DSA-65/v1` context, via the wasm module. */
export const verifyMLDSA65Sync = (pk: Uint8Array, message: Uint8Array, sig: Uint8Array): boolean => chronologVerifyMLDSA65Sync(pk, message, sig)

/** Whether a signature is one of `by`, a principal's id, for a message. It is for whoever answers to have their key. */
export type SignatureVerifier = (by: Uint8Array, message: Uint8Array, signature: Uint8Array) => boolean
/** One that has these keys, each under the id it hashes to, and takes no signature of anybody else. More may be added to it. */
export class Keys {
  private readonly keys = new Map<string, Uint8Array>()
  constructor(keys: Iterable<Uint8Array> = []) { for (const k of keys) this.add(k) }
  add(publicKey: Uint8Array): this { this.keys.set(toHex(principalId(publicKey)), publicKey); return this }
  /** The key with this id, if it is here. */
  of(id: Uint8Array): Uint8Array | null { return this.keys.get(toHex(id)) ?? null }
  readonly verify: SignatureVerifier = (by, message, signature) => {
    const key = this.of(by)
    return !!key && verifyMLDSA65Sync(key, message, signature)
  }
}

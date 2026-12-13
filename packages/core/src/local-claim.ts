import type { VerifiedClaim } from './types.js'

// A private snapshot prevents mutations of even an exposed typed-array buffer from
// changing a verdict. A structured clone of the public handle has no entry here.
const verified = new WeakMap<object, VerifiedClaim>()
export const isVerifiedClaim = (v: unknown): v is VerifiedClaim => typeof v === 'object' && v !== null && verified.has(v)
export function localHandle(c: VerifiedClaim): VerifiedClaim {
  const snapshot = structuredClone(c)
  // No caller can retain a writable reference into the verification snapshot.
  // Copy on access also isolates nested maps, sets and typed arrays.
  const handle = {} as VerifiedClaim
  for (const key of Object.keys(snapshot) as (keyof VerifiedClaim)[]) {
    Object.defineProperty(handle, key, { enumerable: true, get: () => structuredClone(snapshot[key]) })
  }
  Object.freeze(handle)
  verified.set(handle, snapshot)
  return handle
}

export function claimSnapshot(handle: VerifiedClaim) { return verified.get(handle) }

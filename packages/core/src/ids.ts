import { sha256 as nobleSha256 } from '@noble/hashes/sha2'
import { bytesToHex, concatBytes, hexToBytes, utf8 } from './chronolog-canonical/bytes.js'

/**
 * Ledger identifiers and hash domains. SHA-256 is @noble/hashes 1.8.0 (the dependency and version
 * Chronolog uses); byte helpers are Chronolog's canonical ones.
 */
export { compareBytes, concatBytes, equalBytes, utf8 } from './chronolog-canonical/bytes.js'
export const sha256 = (data: Uint8Array): Uint8Array => nobleSha256(data)
export const toHex = (a: Uint8Array): string => bytesToHex(a)
export const fromHex = (hex: string): Uint8Array => hexToBytes(hex)

export function fixedBytes(b: Uint8Array, size = 32): Uint8Array {
  if (!(b instanceof Uint8Array) || b.length !== size) throw new RangeError(`expected ${size} bytes`)
  return b
}

export function uint32be(n: number): Uint8Array {
  if (!Number.isInteger(n) || n < 0 || n > 0xffffffff) throw new RangeError('u32')
  const b = new Uint8Array(4)
  new DataView(b.buffer).setUint32(0, n)
  return b
}

export function encodeUtf8LenPrefixed(s: string): Uint8Array {
  const bytes = utf8(s)
  return concatBytes(uint32be(bytes.length), bytes)
}

const tags = Object.freeze({
  domainHeader: 'chronolog/domain-header/v1',
  ledgerTopic: 'chronolog-ledger/topic-state/v1',
  executionFrontier: 'chronolog/execution-frontier/v1',
  inputFrontier: 'chronolog/input-frontier/v1',
  stateTable: 'chronolog-ledger/state-table/v1',
})
export type HashDomain = keyof typeof tags
export function hashDomain(key: HashDomain, payload: Uint8Array): Uint8Array {
  if (!Object.hasOwn(tags, key)) throw new TypeError('unknown hash domain')
  return sha256(concatBytes(encodeUtf8LenPrefixed(tags[key]), Uint8Array.of(0), payload))
}
export function prefixedHash(prefix: string, ...parts: Uint8Array[]): Uint8Array {
  return sha256(concatBytes(utf8(prefix), ...parts))
}
export const principalId = (key: Uint8Array) =>
  prefixedHash('chronolog/principal/v1', fixedBytes(key, 1952))
export const resourceId = (log: Uint8Array, domain: string, issuer: Uint8Array, salt: Uint8Array) =>
  prefixedHash('chronolog-ledger/resource/v1', fixedBytes(log), encodeUtf8LenPrefixed(domain), fixedBytes(issuer), fixedBytes(salt))
export const freshObjectId = (tx: Uint8Array, index: number) =>
  prefixedHash('chronolog-ledger/obj/v1', fixedBytes(tx), uint32be(index))
export const sigPayload = (log: Uint8Array, domain: string, tx: Uint8Array) =>
  prefixedHash('chronolog-ledger/tx-sig/v1', fixedBytes(log), encodeUtf8LenPrefixed(domain), fixedBytes(tx))
export const effectId = (tx: Uint8Array, index: number) =>
  prefixedHash('chronolog-ledger/effect/v1', fixedBytes(tx), uint32be(index))
export const effectPayloadDigest = (payload: Uint8Array) =>
  prefixedHash('chronolog-ledger/effect-payload/v1', payload)

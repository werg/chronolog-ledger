import { computeBlobDagHash } from '@chronolog/peer-session'
import { bytesToHex, concatBytes, hexToBytes, sha256Sync, utf8 } from '@chronolog/peer-session/canonical'

/** Ledger identifiers and hash domains, over Chronolog's SHA-256 and byte helpers. */
export { compareBytes, concatBytes, equalBytes, utf8 } from '@chronolog/peer-session/canonical'
export const sha256 = (data: Uint8Array): Uint8Array => sha256Sync(data)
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

export function prefixedHash(prefix: string, ...parts: Uint8Array[]): Uint8Array {
  return sha256(concatBytes(utf8(prefix), ...parts))
}

/** `['ml-dsa-65', key]` as canonical CBOR, up to the key. */
const SCHEME = concatBytes(Uint8Array.of(0x82, 0x69), utf8('ml-dsa-65'), Uint8Array.of(0x59, 0x07, 0xa0))
export const principalId = (key: Uint8Array) => prefixedHash('chronolog/principal/v2', SCHEME, fixedBytes(key, 1952))
export const sigPayload = (log: Uint8Array, domain: string, tx: Uint8Array) =>
  prefixedHash('chronolog-ledger/tx-sig/v1', fixedBytes(log), encodeUtf8LenPrefixed(domain), fixedBytes(tx))
/** Chronolog's name for this content, by which a log finds it: how a program is named. */
export const contentRef = (content: Uint8Array): Uint8Array => fromHex(computeBlobDagHash(content))

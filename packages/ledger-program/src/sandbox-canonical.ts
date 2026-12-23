// Stands in for `@chronolog/peer-session/canonical` inside the reducer bundle: the same functions, with
// the three that dominated a transfer written for an interpreter without a JIT. Hex goes four bytes at a
// time, and SHA-256 is the host's (`chronolog:crypto`, which the binding pins and the signature check
// needs anyway): the function Chronolog itself hashes facts and content with, in every engine. There is
// no other to fall back to. A host without it cannot load the module; one whose answer is no digest is a
// host fault; and one that answers wrongly gets another tables root than everyone else.
import { hexToBytes as chronologHexToBytes } from '@chronolog/peer-session/canonical'
export * from '@chronolog/peer-session/canonical'

/** `chronolog:crypto`'s `sha256`, imported by the module around this bundle (`bundle.ts`). */
declare const hostSha256: (data: Uint8Array) => unknown

export function sha256Sync(data: Uint8Array): Uint8Array {
  let digest: unknown
  try { digest = hostSha256(data) } catch (error) {
    // The kernel takes these two for malformed input (`guardCodec`), and would refuse the transition
    if (error instanceof TypeError || error instanceof RangeError) throw new Error('host sha256 failed')
    throw error
  }
  if (typeof digest !== 'string' || !/^[0-9a-f]{64}$/.test(digest)) throw new Error('host sha256 failed')
  return hexToBytes(digest)
}

/** For Chronolog's prolly, which carries its own copies of these (`bundle.ts`) and hashes a tree node some thousand times. */
export function createSha256() {
  const parts: Uint8Array[] = []
  const hash = { update(b: Uint8Array) { parts.push(b); return hash }, digest: () => sha256Sync(concat(parts)) }
  return hash
}
export const sha256TwoSync = (a: Uint8Array, b: Uint8Array) => sha256Sync(concat([a, b]))
function concat(parts: readonly Uint8Array[]): Uint8Array {
  const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0))
  let at = 0
  for (const p of parts) { out.set(p, at); at += p.length }
  return out
}

export function bytesToHex(b: Uint8Array): string {
  const view = new DataView(b.buffer, b.byteOffset, b.length), whole = b.length & ~3, out: string[] = []
  for (let i = 0; i < whole; i += 4) out.push(view.getUint32(i).toString(16).padStart(8, '0'))
  for (let i = whole; i < b.length; i++) out.push(b[i]!.toString(16).padStart(2, '0'))
  return out.join('')
}

export function hexToBytes(hex: string): Uint8Array {
  // Chronolog's own says what is wrong with it
  if ((hex.length & 1) !== 0 || /[^0-9a-fA-F]/.test(hex)) return chronologHexToBytes(hex)
  const out = new Uint8Array(hex.length >> 1), view = new DataView(out.buffer), whole = out.length & ~3
  for (let i = 0; i < whole; i += 4) view.setUint32(i, parseInt(hex.slice(2 * i, 2 * i + 8), 16))
  for (let i = whole; i < out.length; i++) out[i] = parseInt(hex.slice(2 * i, 2 * i + 2), 16)
  return out
}

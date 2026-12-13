// All compression arithmetic is modulo 2^32. No native crypto or async API.
const K = new Uint32Array([
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
])

function rotr(x: number, n: number): number {
  return (x >>> n) | (x << (32 - n))
}

export function sha256(data: Uint8Array): Uint8Array {
  const h = new Uint32Array([0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19])
  const w = new Uint32Array(64)
  const padded = new Uint8Array(Math.ceil((data.length + 9) / 64) * 64)
  padded.set(data)
  padded[data.length] = 128
  const view = new DataView(padded.buffer)
  view.setBigUint64(padded.length - 8, BigInt(data.length) * 8n)
  for (let offset = 0; offset < padded.length; offset += 64) {
    for (let i = 0; i < 16; i++) w[i] = view.getUint32(offset + 4 * i)
    for (let i = 16; i < 64; i++) {
      const x = w[i - 15]!, y = w[i - 2]!
      w[i] = w[i - 16]! + (rotr(x, 7) ^ rotr(x, 18) ^ (x >>> 3))
        + w[i - 7]! + (rotr(y, 17) ^ rotr(y, 19) ^ (y >>> 10))
    }
    let a = h[0]!, b = h[1]!, c = h[2]!, d = h[3]!
    let e = h[4]!, f = h[5]!, g = h[6]!, z = h[7]!
    for (let i = 0; i < 64; i++) {
      const t = z + (rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)) + ((e & f) ^ (~e & g)) + K[i]! + w[i]!
      const u = (rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)) + ((a & b) ^ (a & c) ^ (b & c))
      z = g; g = f; f = e; e = (d + t) | 0
      d = c; c = b; b = a; a = (t + u) | 0
    }
    const block = [a, b, c, d, e, f, g, z]
    for (let i = 0; i < 8; i++) h[i] = h[i]! + block[i]!
  }
  const out = new DataView(new ArrayBuffer(32))
  h.forEach((v, i) => out.setUint32(i * 4, v))
  return new Uint8Array(out.buffer)
}

export function concatBytes(...parts: readonly Uint8Array[]): Uint8Array {
  const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0))
  let at = 0
  for (const p of parts) {
    out.set(p, at)
    at += p.length
  }
  return out
}

export function compareBytes(a: Uint8Array, b: Uint8Array): number {
  for (let i = 0; i < Math.min(a.length, b.length); i++) {
    if (a[i] !== b[i]) return a[i]! < b[i]! ? -1 : 1
  }
  return Math.sign(a.length - b.length)
}
export const equalBytes = (a: Uint8Array, b: Uint8Array): boolean => compareBytes(a, b) === 0
export const toHex = (a: Uint8Array): string => Array.from(a, b => b.toString(16).padStart(2, '0')).join('')
export function fromHex(hex: string): Uint8Array {
  if (!/^(?:[0-9a-fA-F]{2})*$/.test(hex)) throw new TypeError('invalid hex')
  return Uint8Array.from(hex.match(/../g) ?? [], b => parseInt(b, 16))
}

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

export function utf8(s: string): Uint8Array {
  if (typeof s !== 'string' || /[\ud800-\udfff]/u.test(s)) throw new TypeError('invalid Unicode')
  return new TextEncoder().encode(s)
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

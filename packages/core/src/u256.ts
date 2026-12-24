export type U256 = bigint
export const U256_MAX = (1n << 256n) - 1n
export const U64_MAX = (1n << 64n) - 1n

export function checkedUint(n: bigint, max = U64_MAX): bigint {
  if (typeof n !== 'bigint' || n < 0n || n > max) throw new RangeError('unsigned integer out of range')
  return n
}
export const checkedU256 = (n: bigint): U256 => checkedUint(n, U256_MAX)
export const addU256 = (a: U256, b: U256): U256 => checkedU256(checkedU256(a) + checkedU256(b))
export const subU256 = (a: U256, b: U256): U256 => checkedU256(checkedU256(a) - checkedU256(b))
export function cmpU256(a: U256, b: U256): -1 | 0 | 1 {
  return checkedU256(a) === checkedU256(b) ? 0 : a < b ? -1 : 1
}
export function u256ToBytes(n: U256): Uint8Array {
  checkedU256(n)
  const bytes = new Uint8Array(32)
  for (let i = 31; i >= 0; i--, n >>= 8n) bytes[i] = Number(n & 255n)
  return bytes
}
export function bytesToU256(bytes: Uint8Array): U256 {
  if (!(bytes instanceof Uint8Array) || bytes.length !== 32) throw new RangeError('U256 requires 32 bytes')
  let n = 0n
  for (const b of bytes) n = (n << 8n) | BigInt(b)
  return n
}
export function uint64be(n: bigint): Uint8Array {
  const b = new Uint8Array(8)
  new DataView(b.buffer).setBigUint64(0, checkedUint(n))
  return b
}

//@ backend dafny
/** Amounts, and their 32 bytes. What stands here in `//@` is proved over this very text by LemmaScript (`formal/dafny`): the bytes of a number say that number, and no other. */
export type U256 = bigint
//@ verify
export const U256_MAX = (1n << 256n) - 1n
//@ verify
export const U64_MAX = (1n << 64n) - 1n

export function checkedUint(n: bigint, max = U64_MAX): bigint {
  //@ verify
  //@ requires 0n <= n && n <= max
  //@ ensures \result === n
  if (typeof n !== 'bigint' || n < 0n || n > max) throw new RangeError('unsigned integer out of range')
  return n
}
export function checkedU256(n: bigint): U256 {
  //@ verify
  //@ requires 0n <= n && n <= U256_MAX
  //@ ensures \result === n
  return checkedUint(n, U256_MAX)
}

/** What the first `k` bytes say, the first one weighing most. */
function said(bytes: Uint8Array, k: number): bigint {
  //@ verify
  //@ requires 0 <= k && k <= bytes.length
  //@ decreases k
  //@ ensures \result >= 0n
  return k === 0 ? 0n : said(bytes, k - 1) * 256n + BigInt(bytes[k - 1]!)
}
export function u256ToBytes(n: U256): Uint8Array {
  //@ verify
  //@ requires 0n <= n && n <= U256_MAX
  //@ ensures \result.length === 32
  //@ ensures said(\result, 32) === n
  checkedU256(n)
  const bytes = new Uint8Array(32)
  for (let i = 31; i >= 0; i--, n >>= 8n) {
    //@ invariant -1 <= i && i <= 31
    //@ invariant n >= 0n
    //@ invariant bytes.length === 32
    //@ decreases i + 1
    bytes[i] = Number(n & 255n)
  }
  return bytes
}
export function bytesToU256(bytes: Uint8Array): U256 {
  //@ verify
  //@ requires bytes.length === 32
  //@ ensures \result === said(bytes, 32)
  //@ ensures 0n <= \result && \result <= U256_MAX
  if (!(bytes instanceof Uint8Array) || bytes.length !== 32) throw new RangeError('U256 requires 32 bytes')
  return said(bytes, 32)
}

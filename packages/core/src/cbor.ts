import { compareBytes, equalBytes, utf8 } from './sha256.js'
import { checkedUint } from './u256.js'

export type CborVal =
  | { tag: 'uint'; value: bigint }
  | { tag: 'bytes'; value: Uint8Array }
  | { tag: 'text'; value: string }
  | { tag: 'bool'; value: boolean }
  | { tag: 'null' }
  | { tag: 'array'; items: CborVal[] }
  | { tag: 'map'; entries: [CborVal, CborVal][] }

export const MAX_CBOR_DEPTH = 32
export const MAX_CBOR_BYTES = 16 * 1024 * 1024
export const uint = (value: bigint): CborVal => ({ tag: 'uint', value: checkedUint(value) })
export const bytes = (value: Uint8Array): CborVal => ({ tag: 'bytes', value })
export const text = (value: string): CborVal => ({ tag: 'text', value })
export const bool = (value: boolean): CborVal => ({ tag: 'bool', value })
export const nil: CborVal = Object.freeze({ tag: 'null' })
export const array = (items: CborVal[]): CborVal => ({ tag: 'array', items })
export const map = (entries: [CborVal, CborVal][]): CborVal => ({ tag: 'map', entries })
export const record = (fields: Record<string, CborVal>): CborVal =>
  map(Object.entries(fields).map(([k, v]) => [text(k), v]))

/** For plain schema records. Convert fixed-width U256 and tuple fields before calling. */
export function toCbor(value: unknown, depth = 0): CborVal {
  if (depth > MAX_CBOR_DEPTH) throw new RangeError('CBOR depth')
  if (value === null) return nil
  if (value instanceof Uint8Array) return bytes(value)
  if (typeof value === 'string') return text(value)
  if (typeof value === 'bigint') return uint(value)
  if (typeof value === 'boolean') return bool(value)
  if (typeof value === 'number' && Number.isSafeInteger(value)) return uint(BigInt(value))
  if (Array.isArray(value)) return array(value.map(x => toCbor(x, depth + 1)))
  if (typeof value === 'object' && (Object.getPrototypeOf(value) === Object.prototype || Object.getPrototypeOf(value) === null)) {
    return map(Object.entries(value).map(([k, v]) => [text(k), toCbor(v, depth + 1)]))
  }
  throw new TypeError('unsupported ledger value')
}

export function asRecord(v: CborVal): Record<string, CborVal> {
  if (v.tag !== 'map') throw new TypeError('expected map')
  const result: Record<string, CborVal> = Object.create(null)
  for (const [k, item] of v.entries) {
    if (k.tag !== 'text' || Object.hasOwn(result, k.value)) throw new TypeError('invalid record field')
    result[k.value] = item
  }
  return result
}
export function expectTag<T extends CborVal['tag']>(v: CborVal | undefined, tag: T): Extract<CborVal, { tag: T }> {
  if (v?.tag !== tag) throw new TypeError('expected ' + tag)
  return v as Extract<CborVal, { tag: T }>
}

function limit(n: number): number {
  if (!Number.isSafeInteger(n) || n < 0 || n > MAX_CBOR_BYTES) throw new RangeError('CBOR byte cap')
  return n
}

export function encodeLedgerCbor(value: CborVal, maxBytes = MAX_CBOR_BYTES): Uint8Array {
  let remaining = limit(maxBytes)
  function reserve(n: number) {
    remaining -= n
    if (remaining < 0) throw new RangeError('CBOR byte cap')
  }
  function encode(v: CborVal, depth: number): Uint8Array {
    if (depth > MAX_CBOR_DEPTH) throw new RangeError('CBOR depth')
    function head(major: number, n: bigint): Uint8Array {
      checkedUint(n)
      const width = n < 24n ? 0 : n <= 255n ? 1 : n <= 65535n ? 2 : n <= 0xffffffffn ? 4 : 8
      reserve(1 + width)
      const b = new Uint8Array(1 + width)
      b[0] = (major << 5) | (width === 0 ? Number(n) : width === 1 ? 24 : width === 2 ? 25 : width === 4 ? 26 : 27)
      for (let i = width; i > 0; i--, n >>= 8n) b[i] = Number(n & 255n)
      return b
    }
    const start = remaining
    const chunks: Uint8Array[] = []
    switch (v.tag) {
      case 'uint': return head(0, v.value)
      case 'bool':
        if (typeof v.value !== 'boolean') throw new TypeError('CBOR bool')
        return head(7, v.value ? 21n : 20n)
      case 'null': return head(7, 22n)
      case 'text':
      case 'bytes': {
        if (v.value.length > remaining) throw new RangeError('CBOR byte cap')
        const raw = v.tag === 'text' ? utf8(v.value) : v.value
        if (!(raw instanceof Uint8Array)) throw new TypeError('CBOR bytes')
        chunks.push(head(v.tag === 'bytes' ? 2 : 3, BigInt(raw.length)), raw)
        reserve(raw.length)
        break
      }
      case 'array':
        chunks.push(head(4, BigInt(v.items.length)))
        for (const item of v.items) chunks.push(encode(item, depth + 1))
        break
      case 'map': {
        chunks.push(head(5, BigInt(v.entries.length)))
        const sorted = v.entries.map(([k, item]) => ({ key: encode(k, depth + 1), item }))
          .sort((a, b) => compareBytes(a.key, b.key))
        let prev: Uint8Array | undefined
        for (const { key, item } of sorted) {
          if (prev && equalBytes(prev, key)) throw new TypeError('duplicate CBOR key')
          chunks.push(key, encode(item, depth + 1))
          prev = key
        }
        break
      }
      default: throw new TypeError('unsupported CBOR tag')
    }
    const output = new Uint8Array(start - remaining)
    let offset = 0
    for (const chunk of chunks) {
      output.set(chunk, offset)
      offset += chunk.length
    }
    return output
  }
  return encode(value, 0)
}

export function decodeLedgerCbor(input: Uint8Array, maxBytes = MAX_CBOR_BYTES): CborVal {
  if (!(input instanceof Uint8Array) || input.length > limit(maxBytes)) throw new RangeError('CBOR byte cap')
  const decoder = new TextDecoder('utf-8', { fatal: true, ignoreBOM: true })
  let offset = 0
  function read(): number {
    if (offset >= input.length) throw new RangeError('truncated CBOR')
    return input[offset++]!
  }
  function parse(depth: number): CborVal {
    if (depth > MAX_CBOR_DEPTH) throw new RangeError('CBOR depth')
    const h = read(), major = h >> 5, ai = h & 31
    if (major === 7) {
      if (ai === 22) return nil
      if (ai === 20 || ai === 21) return bool(ai === 21)
      throw new TypeError('invalid CBOR simple or float')
    }
    if (major === 1 || major === 6 || ai > 27) throw new TypeError('unsupported CBOR encoding')
    let n = ai < 24 ? BigInt(ai) : 0n
    if (ai >= 24) {
      for (let i = 0; i < (1 << (ai - 24)); i++) n = (n << 8n) | BigInt(read())
      if (n < [24n, 256n, 65536n, 4294967296n][ai - 24]!) throw new TypeError('non-minimal CBOR')
    }
    if (major === 0) return uint(n)
    if (n * (major === 5 ? 2n : 1n) > BigInt(input.length - offset)) throw new RangeError('truncated CBOR')
    const size = Number(n)
    if (major === 2 || major === 3) {
      const raw = input.subarray(offset, offset += size)
      return major === 2 ? bytes(new Uint8Array(raw)) : text(decoder.decode(raw))
    }
    if (major === 4) {
      const items: CborVal[] = []
      for (let i = 0; i < size; i++) items.push(parse(depth + 1))
      return array(items)
    }
    const entries: [CborVal, CborVal][] = []
    for (let i = 0; i < size; i++) entries.push([parse(depth + 1), parse(depth + 1)])
    return map(entries)
  }
  const value = parse(0)
  if (offset !== input.length || !equalBytes(input, encodeLedgerCbor(value, maxBytes))) {
    throw new TypeError('non-canonical CBOR')
  }
  return value
}

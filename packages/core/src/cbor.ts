// The ledger profile over Chronolog's canonical CBOR encoder.
import {
  assertCanonicalCbor, CanonicalError, DEFAULT_DECODE_LIMITS, encodeCanonicalCbor, type CborValue,
} from '@chronolog/peer-session/canonical'
import { checkedUint, U64_MAX } from './u256.js'

export type CborVal =
  | { tag: 'uint'; value: bigint }
  | { tag: 'bytes'; value: Uint8Array }
  | { tag: 'text'; value: string }
  | { tag: 'bool'; value: boolean }
  | { tag: 'null' }
  | { tag: 'array'; items: CborVal[] }
  | { tag: 'map'; entries: [CborVal, CborVal][] }

export const MAX_CBOR_DEPTH = 32
/** What holds many transitions, such as a request. */
export const MAX_CBOR_BYTES = 16 * 1024 * 1024
/** One transition, statement, import or piece of evidence. */
export const MAX_PART_BYTES = 1024 * 1024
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

// The ledger's tagged values are a view over Chronolog's canonical CBOR (`@chronolog/canonical`).
// The ledger profile is narrower: unsigned integers up to 2^64 - 1, no bignums, texts as map keys, depth at most 32.
function toCanonical(v: CborVal, depth: number): CborValue {
  if (depth > MAX_CBOR_DEPTH) throw new RangeError('CBOR depth')
  switch (v?.tag) {
    case 'uint': return checkedUint(v.value)
    case 'bool': if (typeof v.value !== 'boolean') throw new TypeError('CBOR bool'); return v.value
    case 'null': return null
    case 'text': if (typeof v.value !== 'string') throw new TypeError('CBOR text'); return v.value
    case 'bytes': if (!(v.value instanceof Uint8Array)) throw new TypeError('CBOR bytes'); return v.value
    case 'array': return v.items.map(item => toCanonical(item, depth + 1))
    case 'map': {
      const m = new Map<string, CborValue>()
      for (const [k, item] of v.entries) {
        if (k.tag !== 'text' || typeof k.value !== 'string') throw new TypeError('unsupported CBOR map key')
        m.set(k.value, toCanonical(item, depth + 1))
      }
      return m
    }
    default: throw new TypeError('unsupported CBOR tag')
  }
}

function fromCanonical(v: CborValue, depth: number): CborVal {
  if (depth > MAX_CBOR_DEPTH) throw new RangeError('CBOR depth')
  if (v === null) return nil
  if (typeof v === 'boolean') return bool(v)
  if (typeof v === 'bigint') {
    if (v < 0n || v > U64_MAX) throw new TypeError('unsupported CBOR encoding')
    return uint(v)
  }
  if (typeof v === 'string') return text(v)
  if (v instanceof Uint8Array) return bytes(new Uint8Array(v))
  if (Array.isArray(v)) return array(v.map(item => fromCanonical(item, depth + 1)))
  return map([...(v as ReadonlyMap<unknown, CborValue>)].map(([k, item]) => {
    if (typeof k !== 'string') throw new TypeError('unsupported CBOR map key')
    return [text(k), fromCanonical(item, depth + 1)]
  }))
}

const rethrow = (error: unknown): never => {
  if (error instanceof CanonicalError) throw new TypeError(error.message)
  throw error
}

export function encodeLedgerCbor(value: CborVal, maxBytes = MAX_CBOR_BYTES): Uint8Array {
  const cap = limit(maxBytes)
  let out: Uint8Array
  try { out = encodeCanonicalCbor(toCanonical(value, 0)) } catch (error) { return rethrow(error) }
  if (out.length > cap) throw new RangeError('CBOR byte cap')
  return out
}

export function decodeLedgerCbor(input: Uint8Array, maxBytes = MAX_CBOR_BYTES): CborVal {
  if (!(input instanceof Uint8Array) || input.length > limit(maxBytes)) throw new RangeError('CBOR byte cap')
  let value: CborValue
  try {
    value = assertCanonicalCbor(input, { ...DEFAULT_DECODE_LIMITS, maxBytes: input.length, maxDepth: MAX_CBOR_DEPTH + 1, maxBignumBytes: 0 })
  } catch (error) { return rethrow(error) }
  return fromCanonical(value, 0)
}

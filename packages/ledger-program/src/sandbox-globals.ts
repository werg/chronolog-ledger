// Globals the ledger core uses that Chronolog's QuickJS sandbox does not define. Evaluated before
// any other module of the bundle (first import of `entry.ts`). Pure and deterministic.
const g = globalThis as Record<string, unknown>

export class Utf8Encoder {
  readonly encoding = 'utf-8'
  encode(s = ''): Uint8Array {
    const out: number[] = []
    for (const ch of s) {
      const c = ch.codePointAt(0)!
      if (c >= 0xd800 && c <= 0xdfff) out.push(0xef, 0xbf, 0xbd)
      else if (c < 0x80) out.push(c)
      else if (c < 0x800) out.push(0xc0 | (c >> 6), 0x80 | (c & 63))
      else if (c < 0x10000) out.push(0xe0 | (c >> 12), 0x80 | ((c >> 6) & 63), 0x80 | (c & 63))
      else out.push(0xf0 | (c >> 18), 0x80 | ((c >> 12) & 63), 0x80 | ((c >> 6) & 63), 0x80 | (c & 63))
    }
    return Uint8Array.from(out)
  }
}

/** Strict UTF-8 decoding (`fatal: true` semantics): malformed input throws TypeError. */
export class Utf8Decoder {
  readonly encoding = 'utf-8'
  constructor(_label = 'utf-8', private readonly options: { fatal?: boolean } = {}) {}
  decode(input: Uint8Array = new Uint8Array()): string {
    const b = input instanceof Uint8Array ? input : new Uint8Array(input as ArrayBufferLike)
    let s = ''
    // Hex, names and keys are ASCII: one call for many characters
    if (b.every(x => x < 0x80)) {
      for (let i = 0; i < b.length; i += 4096) s += String.fromCharCode.apply(null, b.subarray(i, i + 4096) as unknown as number[])
      return s
    }
    const bad = () => { if (this.options.fatal) throw new TypeError('invalid utf-8'); return 0xfffd }
    for (let i = 0; i < b.length;) {
      const x = b[i]!
      let c: number, n: number, min: number
      if (x < 0x80) { c = x; n = 0; min = 0 }
      else if (x >= 0xc2 && x < 0xe0) { c = x & 31; n = 1; min = 0x80 }
      else if (x >= 0xe0 && x < 0xf0) { c = x & 15; n = 2; min = 0x800 }
      else if (x >= 0xf0 && x < 0xf5) { c = x & 7; n = 3; min = 0x10000 }
      else { s += String.fromCodePoint(bad()); i++; continue }
      let ok = i + n < b.length || n === 0
      for (let k = 1; ok && k <= n; k++) {
        const y = b[i + k]!
        if ((y & 0xc0) !== 0x80) ok = false
        else c = (c << 6) | (y & 63)
      }
      if (!ok || c < min || c > 0x10ffff || (c >= 0xd800 && c <= 0xdfff)) { s += String.fromCodePoint(bad()); i++; continue }
      s += String.fromCodePoint(c)
      i += n + 1
    }
    return s
  }
}

if (typeof g.TextEncoder !== 'function') g.TextEncoder = Utf8Encoder
if (typeof g.TextDecoder !== 'function') g.TextDecoder = Utf8Decoder

/** The structured clone of the ledger's values: primitives, bigint, arrays, plain objects, Uint8Array, Map, Set. */
function clone<T>(value: T): T {
  if (value === null || typeof value !== 'object') return value
  if (value instanceof Uint8Array) return new Uint8Array(value) as T
  if (Array.isArray(value)) return value.map(clone) as T
  if (value instanceof Map) return new Map([...value].map(([k, v]) => [clone(k), clone(v)])) as T
  if (value instanceof Set) return new Set([...value].map(clone)) as T
  const proto = Object.getPrototypeOf(value)
  if (proto !== Object.prototype && proto !== null) throw new TypeError('structuredClone: unsupported value')
  const out: Record<string, unknown> = {}
  for (const k of Object.keys(value)) out[k] = clone((value as Record<string, unknown>)[k])
  return out as T
}
if (typeof g.structuredClone !== 'function') g.structuredClone = clone

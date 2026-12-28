import { array, asRecord, bool, bytes, decodeLedgerCbor, encodeLedgerCbor, expectTag, MAX_CBOR_BYTES, MAX_PART_BYTES, nil, record as fieldsOf, text, uint, type CborVal } from './cbor.js'
import { fixedBytes } from './ids.js'
import { bytesToU256, checkedUint, u256ToBytes } from './u256.js'

/**
 * How a value is written and read. One schema gives the type, the writer and the reader, as `record!` and `choice!` do in `crates/book`: `Of<typeof X>` is the type
 * of what `X` reads. Reading is strict, so nothing that a signer committed to can be left out: a field too many is refused like one that is missing.
 */
export class Codec<T> {
  constructor(readonly write: (x: T) => CborVal, readonly read: (v: CborVal) => T, readonly most = MAX_CBOR_BYTES) {}
  encode(x: T): Uint8Array { return encodeLedgerCbor(this.write(x), this.most) }
  decode(b: Uint8Array): T { return this.read(decodeLedgerCbor(b, this.most)) }
  /** Of the size of one transaction or piece of evidence. */
  part(): Codec<T> { return new Codec(this.write, this.read, MAX_PART_BYTES) }
}
/** One of whatever: a codec reads and writes its type, so none of a wider type stands for all. */
type ErasedCodec = { readonly write: (x: never) => CborVal; readonly read: (v: CborVal) => unknown; readonly most: number }
export type Of<C> = C extends Codec<infer T> ? T : never
type Schema = Readonly<Record<string, ErasedCodec>>
type Fields<S> = { readonly [K in keyof S]: Of<S[K]> }

/** An index into a list, or a small count. */
export const u32 = upTo(0xffffffff)
export function upTo(most: number): Codec<number> {
  const check = (n: number) => { if (!Number.isInteger(n) || n < 0 || n > most) throw new RangeError('invalid index'); return n }
  return new Codec(n => uint(BigInt(check(n))), v => check(Number(checkedUint(expectTag(v, 'uint').value))))
}
export const u64 = new Codec<bigint>(uint, v => checkedUint(expectTag(v, 'uint').value))
/** An amount: 32 bytes, so that the order of the bytes is that of the numbers. */
export const amount = new Codec<bigint>(n => bytes(u256ToBytes(n)), v => bytesToU256(expectTag(v, 'bytes').value))
export const flag = new Codec<boolean>(bool, v => expectTag(v, 'bool').value)
export const str = new Codec<string>(text, v => expectTag(v, 'text').value)
export const raw = new Codec<Uint8Array>(bytes, v => expectTag(v, 'bytes').value)
export const sized = (n: number) => new Codec<Uint8Array>(b => bytes(fixedBytes(b, n)), v => fixedBytes(expectTag(v, 'bytes').value, n))
export const id = sized(32)
export const signature = sized(3309)
export const publicKey = sized(1952)
/** Any value, as it is. */
export const value = new Codec<CborVal>(v => v, v => v)
/** Bytes that are themselves canonical ledger CBOR. */
export const canonical = where(raw, b => { decodeLedgerCbor(b); return true }, 'not canonical')
/** Where a ledger stands: the name of a topic in Chronolog's tree, or `/` for the root of its log. At most 256 characters: a log makes no longer name than 512, and the ledger's own topics below it add some 150. */
export const domainId = where(str, s => s === '/' || s.length <= 256 && /^(?!\.\.?(?:\/|$))[A-Za-z0-9._-]{1,64}(?:\/(?!\.\.?(?:\/|$))[A-Za-z0-9._-]{1,64})*$/u.test(s), 'invalid domain id')

export function where<T>(of: Codec<T>, holds: (x: T) => boolean, why: string): Codec<T> {
  const check = (x: T) => { if (!holds(x)) throw new TypeError(why); return x }
  return new Codec(x => of.write(check(x)), v => check(of.read(v)), of.most)
}
/** The same bytes for another shape in memory. */
export const as = <A, B>(of: Codec<A>, to: (a: A) => B, from: (b: B) => A): Codec<B> => new Codec(b => of.write(from(b)), v => to(of.read(v)), of.most)
export const nullable = <T>(of: Codec<T>): Codec<T | null> => new Codec<T | null>(x => x === null ? nil : of.write(x), v => v.tag === 'null' ? null : of.read(v))
export const list = <T>(of: Codec<T>): Codec<readonly T[]> => new Codec<readonly T[]>(x => array(x.map(of.write)), v => expectTag(v, 'array').items.map(of.read))
export const oneOf = <const T extends readonly string[]>(...names: T): Codec<T[number]> => where(str as Codec<T[number]>, s => names.includes(s), 'unexpected name')

export function record<S extends Schema>(schema: S): Codec<Fields<S>> {
  const all = Object.entries(schema) as [string, ErasedCodec][]
  return new Codec(
    x => fieldsOf(Object.fromEntries(all.map(([k, c]) => {
      const field = (x as Record<string, unknown>)[k]
      if (field === undefined) throw new TypeError('missing field ' + k)
      return [k, c.write(field as never)]
    }))),
    v => {
      const r = asRecord(v)
      if (Object.keys(r).length !== all.length) throw new TypeError('unexpected field count')
      return Object.fromEntries(all.map(([k, c]) => {
        if (!Object.hasOwn(r, k)) throw new TypeError('missing field ' + k)
        return [k, c.read(r[k]!)]
      })) as Fields<S>
    })
}
/** Values of one kind under any names. */
export const asRecordOf = <T>(of: Codec<T>): Codec<Readonly<Record<string, T>>> => new Codec<Readonly<Record<string, T>>>(
  x => fieldsOf(Object.fromEntries(Object.entries(x).map(([k, y]) => [k, of.write(y)]))), v => Object.fromEntries(Object.entries(asRecord(v)).map(([k, y]) => [k, of.read(y)])))
/** One of several records, told apart by `kind`. */
export type OneOf<C> = { [K in keyof C]: { readonly kind: K } & Fields<C[K]> }[keyof C]
export function choice<const C extends Readonly<Record<string, Schema>>>(cases: C): Codec<OneOf<C>> {
  const all = new Map(Object.entries(cases).map(([kind, schema]) => [kind, record({ kind: oneOf(kind), ...schema }) as unknown as ErasedCodec]))
  const of = (kind: string) => {
    const c = all.get(kind)
    if (!c) throw new TypeError('unexpected kind')
    return c
  }
  return new Codec(x => of(x.kind as string).write(x as never), v => of(expectTag(asRecord(v).kind, 'text').value).read(v) as OneOf<C>)
}

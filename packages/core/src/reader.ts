import { asRecord, decodeLedgerCbor, expectTag, MAX_PART_BYTES, type CborVal } from './cbor.js'
import { fixedBytes } from './ids.js'
import { bytesToU256, checkedUint, type U256 } from './u256.js'

/**
 * Strict schema readers over ledger CBOR. A record reader refuses extra fields as well as missing
 * ones, so nothing a signer committed to can be projected away.
 */
export type Reader<T> = (v: CborVal) => T

export function checkIndex(index: number, max = 0xffffffff): number {
  if (!Number.isInteger(index) || index < 0 || index > max) throw new RangeError('invalid index')
  return index
}
export function fields<T extends object>(schema: { [K in keyof T]-?: Reader<T[K]> }): Reader<T> {
  const keys = Object.keys(schema) as (keyof T & string)[]
  return value => {
    const r = asRecord(value)
    if (Object.keys(r).length !== keys.length) throw new TypeError('unexpected field count')
    const result = {} as T
    for (const k of keys) {
      if (!Object.hasOwn(r, k)) throw new TypeError('missing field ' + k)
      result[k] = schema[k](r[k]!)
    }
    return result
  }
}
export function oneOf<const T extends readonly string[]>(...choices: T): Reader<T[number]> {
  return v => {
    const name = str(v)
    if (!choices.includes(name)) throw new TypeError('unexpected tag')
    return name
  }
}
/** Dispatch on a record's `kind`; each case reads the whole record, `kind` included. */
export function byKind<T>(cases: Readonly<Record<string, Reader<T>>>): Reader<T> {
  return v => {
    const kind = str(asRecord(v).kind)
    if (!Object.hasOwn(cases, kind)) throw new TypeError('unexpected kind')
    return cases[kind]!(v)
  }
}
export const nullable = <T>(read: Reader<T>): Reader<T | null> => v => v.tag === 'null' ? null : read(v)
export const list = <T>(read: Reader<T>): Reader<T[]> => v => expectTag(v, 'array').items.map(read)
export const raw: Reader<Uint8Array> = v => expectTag(v, 'bytes').value
export const digest: Reader<Uint8Array> = v => fixedBytes(raw(v))
export const signature: Reader<Uint8Array> = v => fixedBytes(raw(v), 3309)
export const amount: Reader<U256> = v => bytesToU256(raw(v))
export const str = (v: CborVal | undefined): string => expectTag(v, 'text').value
/** The id of a domain, as Chronolog allows one: 1 to 128 characters. */
export const domainId: Reader<string> = v => {
  const id = str(v)
  if (!/^[A-Za-z0-9][A-Za-z0-9._:-]{0,127}$/u.test(id)) throw new TypeError('invalid domain id')
  return id
}
export const flag: Reader<boolean> = v => expectTag(v, 'bool').value
export const u64: Reader<bigint> = v => checkedUint(expectTag(v, 'uint').value)
export const indexUpTo = (max: number): Reader<number> => v => checkIndex(Number(u64(v)), max)
export const u32 = indexUpTo(0xffffffff)
/** Bytes that are themselves canonical ledger CBOR. */
export const canonical: Reader<Uint8Array> = v => {
  const data = raw(v)
  decodeLedgerCbor(data)
  return data
}
export const casRef: Reader<readonly ['cas', Uint8Array]> = v => {
  const entries = expectTag(v, 'array').items
  if (entries.length !== 2 || str(entries[0]) !== 'cas') throw new TypeError('invalid CasRef')
  return ['cas', digest(entries[1]!)]
}
export const readValue = <T>(v: CborVal | Uint8Array, read: Reader<T>): T =>
  read(v instanceof Uint8Array ? decodeLedgerCbor(v) : v)
/** One transition, statement, import or piece of evidence. */
export const readPart = <T>(v: CborVal | Uint8Array, read: Reader<T>): T =>
  read(v instanceof Uint8Array ? decodeLedgerCbor(v, MAX_PART_BYTES) : v)

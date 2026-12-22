import { addU256, equalBytes, compareBytes, encodeLedgerCbor, toCbor, toHex, type ObjectRef } from '@chronolog-ledger/core'

/** A transition the rules refuse. The kernel returns it as a result; anything else it throws is a host fault. */
export class Rejection extends Error {
  constructor(readonly code: string) {
    super(code)
    this.name = 'Rejection'
  }
}
export function requireRule(condition: unknown, code: string): asserts condition {
  if (!condition) throw new Rejection(code)
}
/** Run a codec; malformed data is refused with `code`. */
export function guardCodec<T>(fn: () => T, code = 'codec:invalid_cbor'): T {
  try { return fn() } catch (error) {
    if (error instanceof RangeError || error instanceof TypeError) throw new Rejection(code)
    throw error
  }
}
export const sum = (a: bigint, b: bigint) => guardCodec(() => addU256(a, b), 'conservation:u256_overflow')
export const encode = (x: unknown) => encodeLedgerCbor(toCbor(x))
export const contains = (list: readonly Uint8Array[], id: Uint8Array) => list.some(v => equalBytes(v, id))
export const strictlySorted = (ids: readonly Uint8Array[]) => ids.every((x, i) => i === 0 || compareBytes(ids[i - 1]!, x) < 0)
export const sameRef = (a: ObjectRef, b: ObjectRef) => a.version === b.version && equalBytes(a.objectId, b.objectId)
export const consumedKey = (r: ObjectRef) => encode([r.objectId, r.version])
export const refKey = (r: ObjectRef) => toHex(consumedKey(r))

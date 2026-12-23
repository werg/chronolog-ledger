import { asRecord, bytesToU256, decodeLedgerCbor, encodeLedgerCbor, equalBytes, expectTag, fixedBytes, toCbor, type CborVal, type OwnershipGuard, type VersionedObject } from '@chronolog-ledger/core'
import type { programRef } from '@chronolog-ledger/crl-ref'

type Ref = ReturnType<typeof programRef>
export const wire = (x: unknown) => encodeLedgerCbor(toCbor(x))
/** The redeemer of a variant with unit cases. */
export const action = (name: string) => wire([name, { _unit: true }])
export const none = new Uint8Array(32)
/** An object whose predicate decides how it is spent, and does not judge its creation. */
export const guardedBy = (ref: Ref): OwnershipGuard => ({ kind: 'ownedByPredicate', predicateRef: ref, paramsDigest: none, checkOnInit: false })
/** What reading terms needs: an object, or an output that would become one. */
export type Guarding = Pick<VersionedObject, 'ownership' | 'datum'>
/**
 * The terms of an object a module guards, or null for any other object. Anyone may create an object
 * under any guard, so whoever is to rely on one reads its terms first.
 */
export function readTerms<T>(object: Guarding, ref: Ref, read: (fields: ReturnType<typeof asRecord>) => T, write: (terms: T) => Uint8Array): T | null {
  const g = object.ownership
  if ((g.kind !== 'ownedByPredicate' && g.kind !== 'sharedByPredicate') || !equalBytes(g.predicateRef[1], ref[1])) return null
  try {
    const terms = read(asRecord(decodeLedgerCbor(object.datum)))
    return equalBytes(write(terms), object.datum) ? terms : null
  } catch { return null }
}

/** The redeemer of a predicate that asks for nothing. */
export const UNIT = wire({ _unit: true })
/** An object whose predicate also judges its creation, so that what its datum says was true. */
export const judgedBy = (ref: Ref) => ({ kind: 'ownedByPredicate' as const, predicateRef: ref, paramsDigest: none, checkOnInit: true })
type Fields = Record<string, CborVal>
/** The case and fields of an object `judgedBy` guards; null for any other. */
export function readJudged(o: Guarding, ref: Ref): { name: string; fields: Fields } | null {
  const g = o.ownership
  if (g.kind !== 'ownedByPredicate' || !g.checkOnInit || !equalBytes(g.predicateRef[1], ref[1])) return null
  try {
    const [name, payload] = expectTag(decodeLedgerCbor(o.datum), 'array').items
    return { name: expectTag(name, 'text').value, fields: asRecord(payload!) }
  } catch { return null }
}
export const id32 = (f: Fields, k: string) => fixedBytes(expectTag(f[k], 'bytes').value), int = (f: Fields, k: string) => expectTag(f[k], 'uint').value
export const amountOf = (f: Fields, k: string) => bytesToU256(expectTag(f[k], 'bytes').value)
export const optionOf = <T>(v: CborVal | undefined, read: (x: CborVal) => T): T | null => v?.tag === 'null' ? null : read(expectTag(v, 'array').items[1]!)
export const optional = (x: unknown) => x === null ? null : [1, x]

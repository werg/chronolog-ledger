import { asRecord, decodeLedgerCbor, encodeLedgerCbor, equalBytes, toCbor, type OwnershipGuard, type VersionedObject } from '@chronolog-ledger/core'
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

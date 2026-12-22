import { decodeVersionedObject, fromHex, toHex, utf8, type Bytes32, type ExecutionSignable, type ObjectImport, type SettlementQC } from '@chronolog-ledger/core'
import { proveProllyLookup } from '@chronolog/prolly'
import type { prollyTablesBackend } from './node-tables.js'
import { tableKey, type LedgerState } from './state.js'

/** A state of a ledger and its committee's signatures over it: what every import from that state shares. */
export interface CertifiedState { readonly attestation: ExecutionSignable; readonly certificate: SettlementQC }

/**
 * An object of a certified state, ready to use on another ledger: the holder of that state's tables
 * (`state`, whose root the attestation names) proves it is there. Host only.
 */
export async function proveObject(state: LedgerState, certified: CertifiedState, objectId: Bytes32): Promise<ObjectImport> {
  const { cas } = state.backend as ReturnType<typeof prollyTablesBackend>
  const proof = await proveProllyLookup(cas, toHex(certified.attestation.domainStateRoot), utf8(tableKey('objects', toHex(objectId))))
  if (proof.kind !== 'inclusion') throw new Error('OBJECT_NOT_IN_STATE')
  const object = decodeVersionedObject(fromHex(new TextDecoder().decode(proof.value)))
  return { ...certified, object, proof: { rootHeader: proof.rootHeader, entry: { valueHash: proof.entry.valueHash, levels: proof.entry.levels } } }
}

import { toHex, utf8, type Bytes32, type CommitteeConfig, type ExecutionSignable, type ImportedRow, type LedgerImport, type SettlementQC } from '@chronolog-ledger/core'
import { encodeProllyProof, proveProllyLookup } from '@chronolog/prolly'
import { accountKey } from './accounts.js'
import { rowEntry } from './imports.js'
import type { prollyTablesBackend } from './node-tables.js'
import type { LedgerState } from './state.js'

/** A state of a ledger and its committee's signatures over it: what every import from that state shares. */
export interface CertifiedState { readonly attestation: ExecutionSignable; readonly certificate: SettlementQC; readonly committee: CommitteeConfig }

/** A row of a certified state, or that it is missing there, ready to use on another ledger. `state` holds that state's tables. Host only. */
export async function proveRow(state: LedgerState, certified: CertifiedState, row: ImportedRow): Promise<LedgerImport> {
  const { cas } = state.backend as ReturnType<typeof prollyTablesBackend>, { key, value } = rowEntry(row)
  const proof = await proveProllyLookup(cas, toHex(certified.attestation.domainStateRoot), utf8(key))
  if (proof.kind !== (value ? 'inclusion' : 'absence')) throw new Error(value ? 'ROW_NOT_IN_STATE' : 'ROW_IN_STATE')
  return { ...certified, row, proof: encodeProllyProof(proof) }
}
/** An object of `state`, the certified one. */
export async function proveObject(state: LedgerState, certified: CertifiedState, objectId: Bytes32): Promise<LedgerImport> {
  const object = state.objects.get(toHex(objectId))
  if (!object) throw new Error('ROW_NOT_IN_STATE')
  return await proveRow(state, certified, { kind: 'object', object })
}
/** What an account holds in `state`, the certified one. */
export async function proveBalance(state: LedgerState, certified: CertifiedState, principalId: Bytes32, resourceId: Bytes32): Promise<LedgerImport> {
  const held = state.accounts.get(accountKey(principalId, resourceId))
  if (!held) throw new Error('ROW_NOT_IN_STATE')
  return await proveRow(state, certified, { kind: 'account', principalId, resourceId, balance: held.balance })
}

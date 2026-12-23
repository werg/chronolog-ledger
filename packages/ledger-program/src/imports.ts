import {
  encodeAccountRecord, encodeLedgerCbor, equalBytes, toHex, utf8, verifySettlementQC, type ImportedRow, type ImportSource, type LedgerImport, type SignatureVerifier,
} from '@chronolog-ledger/core'
import { decodeProllyProof, verifyProllyProof, type ProllyProof } from '@chronolog/prolly'
import { accountKey } from './accounts.js'
import { requireRule } from './rules.js'
import { importKey, objectBytes, tableKey, TABLES_DOMAIN } from './state.js'

/** The entry of the source's tables a row is, and its value; null when the row says there is none. */
export function rowEntry(row: ImportedRow): { key: string; value: Uint8Array | null } {
  switch (row.kind) {
    case 'object': return { key: tableKey('objects', toHex(row.object.objectId)), value: objectBytes(row.object) }
    case 'account': return { key: tableKey('accounts', accountKey(row.principalId, row.resourceId)), value: encodeLedgerCbor(encodeAccountRecord({ balance: row.balance })) }
    case 'unused': return { key: tableKey('imports', importKey(row.actor, row.importId)), value: null }
  }
}

/**
 * Check what an import proves: its committee signed the state it names with more than two thirds of
 * its weight, and the row is an entry of that state's tables, or missing from them. Who the committee
 * is is not judged here: the predicate the import is for sees it.
 */
export function checkImport(x: LedgerImport, verifySignature: SignatureVerifier): void {
  const { attestation: a, certificate, committee, row } = x
  const signed = verifySettlementQC(a, certificate, committee, { logId: a.logId, domainId: a.domainId,
    contractHash: a.contractHash, throughMs: a.executedThroughMs, verifySignature })
  requireRule(signed.ok, signed.ok ? '' : signed.code)
  requireRule(row.kind !== 'object' || row.object.domainId === a.domainId, 'import:not_in_state')
  const { key, value } = rowEntry(row)
  let proof: ProllyProof
  try { proof = decodeProllyProof(x.proof) } catch (error) {
    if (!isMalformedTree(error)) throw error
    return requireRule(false, 'import:not_in_state')
  }
  const { valid } = verifyProllyProof(toHex(a.domainStateRoot), proof, { expectedKey: utf8(key), expectedKeyMode: 'order-keyed', expectedDomain: TABLES_DOMAIN,
    ...(value ? { expectedValue: utf8(toHex(value)) } : {}) })
  requireRule(valid && proof.kind === (value ? 'inclusion' : 'absence'), 'import:not_in_state')
}
/** Whether the tree's codec threw because of the bytes it was given, and not because this host failed. */
export const isMalformedTree = (error: unknown) => error instanceof Error && (error.name === 'CanonicalError' || error.message.startsWith('PROLLY_'))
/** Whether the log's authority names the import's ledger and committee. */
export const isConfigured = ({ attestation: a }: LedgerImport, sources: readonly ImportSource[]) =>
  sources.some(s => equalBytes(s.logId, a.logId) && s.domainId === a.domainId && equalBytes(s.committeeConfigHash, a.committeeConfigHash))

import {
  equalBytes, toHex, utf8, verifySettlementQC, type ImportSource, type ObjectImport, type SignatureVerifier,
} from '@chronolog-ledger/core'
import { verifyProllyProof } from '@chronolog/prolly'
import { requireRule } from './rules.js'
import { objectBytes, tableKey, TABLES_DOMAIN } from './state.js'

/**
 * Check an import against the sources this ledger pins,. Its source's committee
 * signed the state it names with more than two thirds of its weight, and the object is an entry of
 * that state's tables. What the committee signed is all this ledger knows of the other one: it does
 * not replay it, and a committee that signs a false state is believed.
 */
export function checkImport(x: ObjectImport, sources: readonly ImportSource[], verifySignature: SignatureVerifier): void {
  const { attestation: a, certificate, object, proof } = x
  const source = sources.find(s => equalBytes(s.logId, a.logId) && s.domainId === a.domainId)
  requireRule(source && object.domainId === source.domainId, 'import:unknown_source')
  const signed = verifySettlementQC(a, certificate, source.committee, { logId: source.logId, domainId: source.domainId,
    contractHash: a.contractHash, throughMs: a.executedThroughMs, verifySignature })
  requireRule(signed.ok, signed.ok ? '' : signed.code)
  const key = utf8(tableKey('objects', toHex(object.objectId)))
  const { valid } = verifyProllyProof(toHex(a.domainStateRoot), { kind: 'inclusion', rootHeader: proof.rootHeader, key,
    value: utf8(toHex(objectBytes(object))), entry: { ...proof.entry, storageKey: key } },
  { expectedKeyMode: 'order-keyed', expectedDomain: TABLES_DOMAIN })
  requireRule(valid, 'import:not_in_state')
}

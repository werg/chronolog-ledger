import {
  attestationHash, certificateOf, committeeConfigHash, committeeOf, encodeBalance, equalBytes, toHex,
  type Attestation, type Certificate, type CommitteeConfig, type ImportedRow, type LedgerImport,
} from '@chronolog-ledger/core'
import type { Signer } from '@chronolog-ledger/kit'
import { startRows, type Start } from '@chronolog-ledger/kit/testing'
import { balanceKey, markKey, stateKey, topic, type Row, type RowKey } from '@chronolog-ledger/ledger-program/world'
import { fixed, shown } from './ledger-fixtures.js'

export interface CarryOptions {
  /** The members who sign; all of them when absent. */
  readonly by?: readonly Signer[]
  /** Change the certificate after it is signed. */
  readonly certificate?: (c: Certificate) => Partial<Certificate>
  /** Show this in place of the row whose place in the state is proved. */
  readonly as?: ImportedRow
}
/** A state of another ledger that its committee may attest. */
export interface AttestedState { carry(row: ImportedRow, o?: CarryOptions): LedgerImport }
/** Where a row that is shown stands, and what is there; nothing for one that is missing. */
function placeOf(row: ImportedRow): readonly [...RowKey, value: Uint8Array | null] {
  switch (row.kind) {
    case 'state': return [...stateKey(row.thing, row.rowKey), row.value]
    case 'account': return [...balanceKey(row.principalId, row.resourceId), encodeBalance(row.balance)]
    case 'unused': return [...markKey(topic('account', row.actor), { ...row, kind: 'import' }), null]
  }
}

/** Another ledger as those who rely on it know it: a log, a domain and a committee, of which any members may sign any state. */
export class SourceLedger {
  readonly committee: CommitteeConfig
  constructor(readonly logId: Uint8Array, readonly domainId: string, private readonly signers: readonly Signer[]) { this.committee = committeeOf(signers) }
  /** The ledger with these things and accounts, executed through `throughMs`. `rows`: what can be shown of it. `used`: imports it used. */
  state(start: Start, throughMs: bigint, rows: readonly ImportedRow[], used: readonly ImportedRow[] = []): AttestedState {
    const { logId, domainId, committee } = this, name = (row: ImportedRow) => { const [topic, table, key] = placeOf(row); return [topic, table, toHex(key)].join('/') }
    const all = [...startRows(start), ...used.map((row): Row => { const [topic, table, key] = placeOf(row); return [topic, table, key, Uint8Array.of(0)] })]
    const { root, proofs } = shown(all, rows.map(row => { const [topic, table, key] = placeOf(row); return [topic, table, key] as const })), proofOf = new Map(rows.map((row, i) => [name(row), proofs[i]!]))
    const attestation: Attestation = { logId, domainId, contractHash: fixed(21), committeeConfigHash: committeeConfigHash(committee), executedThroughMs: throughMs, domainStateRoot: root }
    return { carry: (row, o = {}) => {
      const certificate = certificateOf(committee, m => (o.by ?? this.signers).find(s => equalBytes(s.principalId, m.principalId))?.sign(attestationHash(attestation)))
      return { row: o.as ?? row, proof: proofOf.get(name(row))!, certified: { committee, attestation, certificate: { ...certificate, ...o.certificate?.(certificate) } } }
    } }
  }
}

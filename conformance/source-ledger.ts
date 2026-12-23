import {
  committeeConfigHash, committeeOf, encodeAccountRecord, encodeLedgerCbor, encodeLedgerImport, encodeVersionedObject, executionAttestationPreimage, resourceId, settlementQC, toHex,
  type CommitteeConfig, type ExecutionSignable, type ImportedRow, type ImportSource, type LedgerImport, type ResourceDescriptor, type SettlementQC, type VersionedObject,
} from '@chronolog-ledger/core'
import type { Signer } from '@chronolog-ledger/kit'
import { descriptor, fixed, genesisObject, pair, shown, startRows, type Start, type TableRow } from './ledger-fixtures.js'

/** An import as a fact carries it. */
export interface Carried {
  value: LedgerImport
  bytes: Uint8Array
}
export interface CarryOptions {
  /** The members who sign; all of them when absent. */
  by?: readonly Signer[]
  attestation?: Partial<ExecutionSignable>
  /** Change the certificate after it is signed. */
  certificate?: (c: SettlementQC) => Partial<SettlementQC>
  /** Name this committee in place of the ledger's own. */
  committee?: CommitteeConfig
  /** Show this in place of the row whose place in the state is proved. */
  as?: VersionedObject | ImportedRow
}
/** A state of another ledger that its committee may attest. */
export interface AttestedState { carry(what: VersionedObject | ImportedRow, o?: CarryOptions): Carried }
const rowOf = (what: VersionedObject | ImportedRow): ImportedRow => 'kind' in what ? what : { kind: 'object', object: what }
/** Where a row that is shown stands, and what is there; nothing for one that is missing. */
export function placeOf(row: ImportedRow): readonly [table: string, key: Uint8Array, value: Uint8Array | null] {
  switch (row.kind) {
    case 'object': return ['objects', row.object.objectId, encodeLedgerCbor(encodeVersionedObject(row.object))]
    case 'account': return ['accounts', pair(row.principalId, row.resourceId), encodeLedgerCbor(encodeAccountRecord({ balance: row.balance }))]
    case 'unused': return ['imports', pair(row.actor, row.importId), null]
  }
}

/** Another ledger as its importers know it: a log, a domain and a committee, of which any members may sign any state. */
export class SourceLedger {
  readonly source: ImportSource
  readonly committee: CommitteeConfig
  private readonly signers: readonly Signer[]
  constructor(readonly logId: Uint8Array, readonly domainId: string, members: readonly (readonly [Signer, bigint])[]) {
    this.signers = members.map(([s]) => s)
    this.committee = committeeOf(members.map(([{ publicKey }, weight]) => ({ publicKey, weight })))
    this.source = { logId, domainId, committeeConfigHash: committeeConfigHash(this.committee) }
  }
  object(name: string, more: Partial<VersionedObject> & Pick<VersionedObject, 'ownership'>): VersionedObject {
    return genesisObject(name, { domainId: this.domainId, provenance: { originLogId: this.logId, originDomainId: this.domainId, createdTxId: fixed(0) }, ...more })
  }
  descriptor(issuer: Signer, name: string): ResourceDescriptor {
    const d = descriptor(issuer, name)
    return { ...d, originLogId: this.logId, originDomainId: this.domainId, resourceId: resourceId(this.logId, this.domainId, issuer.principalId, d.salt) }
  }
  /**
   * The ledger with these objects and accounts, executed through `throughMs`. `used` are the keys of
   * imports it used, and `unused` what may be shown to be missing from them. `odd` are rows that the
   * rules would never write; a committee can sign them all the same.
   */
  state(genesis: Start, throughMs: bigint, { used = [], unused = [], odd = [] }: Partial<Record<'used' | 'unused' | 'odd', readonly ImportedRow[]>> = {}): AttestedState {
    const { logId, domainId, committee } = this, name = (row: ImportedRow) => { const [table, key] = placeOf(row); return table + '/' + toHex(key) }
    const rows = [...(genesis.objects ?? []).map(rowOf),
      ...(genesis.accounts ?? []).map(({ principalId, resourceId, amount }): ImportedRow => ({ kind: 'account', principalId, resourceId, balance: amount })), ...unused, ...odd]
    const all = [...startRows(genesis), ...used.map((row): TableRow => { const [table, key] = placeOf(row); return [table, key, Uint8Array.of(0)] }), ...odd.map(row => placeOf(row) as TableRow)]
    const { root, proofs } = shown(all, rows.map(row => { const [table, key] = placeOf(row); return [table, key] as const })), proofOf = new Map(rows.map((row, i) => [name(row), proofs[i]!]))
    const base: ExecutionSignable = { logId, domainId, contractHash: fixed(21), committeeConfigHash: this.source.committeeConfigHash, executedThroughMs: throughMs,
      executedInputFrontierHash: fixed(22), executionFrontierHash: fixed(23), domainStateRoot: root }
    const signed = (attestation: ExecutionSignable, by = this.signers) =>
      settlementQC(committee, 'execution', m => by.find(s => s.publicKey === m.pubKey)?.sign(executionAttestationPreimage(attestation)))
    return { carry: (what, o = {}) => {
      const attestation = { ...base, ...o.attestation }, certificate = signed(attestation, o.by)
      const value: LedgerImport = { attestation, certificate: { ...certificate, ...o.certificate?.(certificate) }, committee: o.committee ?? committee,
        row: rowOf(o.as ?? what), proof: proofOf.get(name(rowOf(what)))! }
      return { value, bytes: encodeLedgerCbor(encodeLedgerImport(value)) }
    } }
  }
}

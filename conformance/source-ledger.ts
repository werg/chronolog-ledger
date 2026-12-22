import {
  committeeConfigHash, committeeOf, encodeLedgerCbor, encodeLedgerImport, executionAttestationPreimage, resourceId, settlementQC, toHex,
  type CommitteeConfig, type ExecutionSignable, type ImportedRow, type ImportSource, type LedgerImport, type ResourceDescriptor, type SettlementQC, type VersionedObject,
} from '@chronolog-ledger/core'
import { emptyState, genesisState, LedgerState, ledgerStateRoot, prollyTablesBackend, proveRow, rowEntry, type LedgerGenesis } from '@chronolog-ledger/ledger-program'
import type { Signer } from '@chronolog-ledger/kit'
import { descriptor, fixed, genesisObject } from './ledger-fixtures.js'

/** An import as a fact carries it, and every entry of the state it is from: Lean opens the whole tree where the kernel reads a path. */
export interface Carried {
  value: LedgerImport
  bytes: Uint8Array
  entries: readonly (readonly [key: string, value: string])[]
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
   * imports it used, and `unused` what may be shown to be missing from them.
   */
  async state(genesis: Omit<LedgerGenesis, 'logId' | 'domainId'>, throughMs: bigint, { used = [], unused = [] }: Partial<Record<'used' | 'unused', readonly ImportedRow[]>> = {}): Promise<AttestedState> {
    const backend = prollyTablesBackend(), { logId, domainId, committee } = this
    const amended = Object.fromEntries(used.map(row => [rowEntry(row).key, '00']))
    const state = new LedgerState(logId, domainId, { ...emptyState(), pending: { ...genesisState({ logId, domainId, ...genesis }).pending, ...amended } }, backend)
    const base: ExecutionSignable = { logId, domainId, contractHash: fixed(21), committeeConfigHash: this.source.committeeConfigHash, executedThroughMs: throughMs,
      executedInputFrontierHash: fixed(22), executionFrontierHash: fixed(23), domainStateRoot: ledgerStateRoot(state) }
    const entries = backend.range(toHex(base.domainStateRoot), '').map(e => [e.key, e.value] as const)
    const signed = (attestation: ExecutionSignable, by = this.signers) =>
      settlementQC(committee, 'execution', m => by.find(s => s.publicKey === m.pubKey)?.sign(executionAttestationPreimage(attestation)))
    const certified = { attestation: base, certificate: signed(base), committee }, rows = [...(genesis.objects ?? []).map(rowOf),
      ...(genesis.accounts ?? []).map(({ principalId, resourceId, amount }): ImportedRow => ({ kind: 'account', principalId, resourceId, balance: amount })), ...unused]
    const proofs = new Map(await Promise.all(rows.map(async row => [rowEntry(row).key, (await proveRow(state, certified, row)).proof] as const)))
    return { carry: (what, o = {}) => {
      const attestation = { ...base, ...o.attestation }, certificate = signed(attestation, o.by)
      const value: LedgerImport = { attestation, certificate: { ...certificate, ...o.certificate?.(certificate) }, committee: o.committee ?? committee,
        row: rowOf(o.as ?? what), proof: proofs.get(rowEntry(rowOf(what)).key)! }
      return { value, bytes: encodeLedgerCbor(encodeLedgerImport(value)), entries }
    } }
  }
}

import {
  committeeConfigHash, encodeLedgerCbor, encodeObjectImport, executionAttestationPreimage, resourceId, toHex, utf8,
  type ExecutionSignable, type ImportSource, type ObjectImport, type ResourceDescriptor, type SettlementQC, type VersionedObject,
} from '@chronolog-ledger/core'
import { genesisState, LedgerState, ledgerStateRoot, prollyTablesBackend, tableKey, type LedgerGenesis } from '@chronolog-ledger/ledger-program'
import type { Signer } from '@chronolog-ledger/kit'
import { proveProllyLookup } from '@chronolog/peer-session'
import { bySort, descriptor, fixed, genesisObject } from './ledger-fixtures.js'

/** An import as a fact carries it, and every entry of the state it is from: Lean opens the whole tree where the kernel reads a path. */
export interface Carried {
  value: ObjectImport
  bytes: Uint8Array
  entries: readonly (readonly [key: string, value: string])[]
}
export interface CarryOptions {
  /** The members who sign; all of them when absent. */
  by?: readonly Signer[]
  attestation?: Partial<ExecutionSignable>
  /** Change the certificate after it is signed. */
  certificate?: (c: SettlementQC) => Partial<SettlementQC>
  /** Show this in place of the object whose place in the state is proved. */
  as?: VersionedObject
}
/** A state of another ledger that its committee may attest. */
export interface AttestedState { carry(object: VersionedObject, o?: CarryOptions): Carried }

/** Another ledger as its importers know it: a log, a domain and a committee, of which any members may sign any state. */
export class SourceLedger {
  readonly source: ImportSource
  private readonly signers: readonly Signer[]
  constructor(readonly logId: Uint8Array, readonly domainId: string, committee: readonly (readonly [Signer, bigint])[]) {
    const members = [...committee].sort(([a], [b]) => bySort(a.principalId, b.principalId))
    this.signers = members.map(([s]) => s)
    this.source = { logId, domainId, committee: { members: members.map(([s, weight]) => ({ principalId: s.principalId, pubKey: s.publicKey, weight })) } }
  }
  object(name: string, more: Partial<VersionedObject> & Pick<VersionedObject, 'ownership'>): VersionedObject {
    return genesisObject(name, { domainId: this.domainId, provenance: { originLogId: this.logId, originDomainId: this.domainId, createdTxId: fixed(0) }, ...more })
  }
  descriptor(issuer: Signer, name: string): ResourceDescriptor {
    const d = descriptor(issuer, name)
    return { ...d, originLogId: this.logId, originDomainId: this.domainId, resourceId: resourceId(this.logId, this.domainId, issuer.principalId, d.salt) }
  }
  /** The ledger with these objects, executed through `throughMs`. */
  async state(genesis: Omit<LedgerGenesis, 'logId' | 'domainId'>, throughMs: bigint): Promise<AttestedState> {
    const backend = prollyTablesBackend(), { logId, domainId } = this
    const root = ledgerStateRoot(new LedgerState(logId, domainId, genesisState({ logId, domainId, ...genesis }), backend))
    const entries = backend.range(toHex(root), '').map(e => [e.key, e.value] as const)
    const proofs = new Map<string, ObjectImport['proof']>()
    for (const o of genesis.objects ?? []) {
      const p = await proveProllyLookup(backend.cas, toHex(root), utf8(tableKey('objects', toHex(o.objectId))))
      if (p.kind !== 'inclusion') throw new Error('no such object')
      proofs.set(toHex(o.objectId), p)
    }
    const { committee } = this.source, config = committeeConfigHash(committee)
    return { carry: (object, o = {}) => {
      const attestation: ExecutionSignable = { logId, domainId, contractHash: fixed(21), committeeConfigHash: config, executedThroughMs: throughMs,
        executedInputFrontierHash: fixed(22), executionFrontierHash: fixed(23), domainStateRoot: root, ...o.attestation }
      const by = this.signers.filter(s => (o.by ?? this.signers).includes(s)), bitmap = new Uint8Array(Math.ceil(this.signers.length / 8))
      this.signers.forEach((s, i) => { if (by.includes(s)) bitmap[i >> 3]! |= 1 << (i & 7) })
      const certificate: SettlementQC = { format: 'chronolog-settlement-qc/v1', qcKind: 'execution', committeeConfigHash: config, signerBitmap: bitmap,
        signatures: by.map(s => s.sign(executionAttestationPreimage(attestation))) }
      const value: ObjectImport = { attestation, certificate: { ...certificate, ...o.certificate?.(certificate) } as SettlementQC,
        object: o.as ?? object, proof: proofs.get(toHex(object.objectId))! }
      return { value, bytes: encodeLedgerCbor(encodeObjectImport(value)), entries }
    } }
  }
}

import { encodeLedgerCbor, record, toCbor, type CborVal } from './cbor.js'
import { fixedBytes, principalId, sha256, utf8 } from './ids.js'
import { amount, byKind, digest, domainId, fields, list, oneOf, raw, readPart, signature, u64, type Reader } from './reader.js'
import { decodeVersionedObject, encodeVersionedObject, type VersionedObject } from './transition.js'
import { checkedUint, u256ToBytes, type U256 } from './u256.js'
import type { CommitteeConfig, CommitteeMember, ExecutionSignable, SettlementQC } from './committee.js'
import type { Bytes32 } from './types.js'

/** What an import shows of another ledger's state. */
export type ImportedRow =
  | { readonly kind: 'object'; readonly object: VersionedObject }
  /** What an account holds; never zero, since an empty account has no row. */
  | { readonly kind: 'account'; readonly principalId: Bytes32; readonly resourceId: Bytes32; readonly balance: U256 }
  /** That nobody has used up `importId` there for the asset `actor`. */
  | { readonly kind: 'unused'; readonly actor: Bytes32; readonly importId: Bytes32 }

/**
 * Something of another ledger, with what convinces this one of it: the state a committee signed
 * (`attestation`, `certificate`) and the path from the root of all its topics to the row, or to the
 * gap where it would be. Anyone may carry an import; it needs no trust in who does. The committee
 * comes with it and may be anyone's: whether to believe it is for the predicate that acts on it.
 */
export interface LedgerImport {
  readonly attestation: ExecutionSignable
  readonly certificate: SettlementQC
  readonly committee: CommitteeConfig
  readonly row: ImportedRow
  /** A witness of the state tree for that one row. */
  readonly proof: Uint8Array
}

/**
 * A ledger and the committee a log's authority believes about its state. Part of the binding's
 * signed config. It admits nothing by itself: a predicate sees whether an import is from one of
 * these (`configured`), and may ask for that instead of naming a committee.
 */
export interface ImportSource {
  readonly logId: Bytes32
  readonly domainId: string
  readonly committeeConfigHash: Bytes32
}

export const IMPORT = 'chronolog-ledger/import/v2'
const id32 = (b: Bytes32) => fixedBytes(b)
/** What names a row, without what it says: one version of an object, or an account as of a time, since what it holds changes. */
function rowName(row: ImportedRow, throughMs: bigint) {
  switch (row.kind) {
    case 'object': return ['Object', { objectId: id32(row.object.objectId), version: checkedUint(row.object.version) }]
    case 'account': return ['Account', { owner: id32(row.principalId), resourceId: id32(row.resourceId), throughMs: checkedUint(throughMs) }]
    case 'unused': return ['Unused', { actor: id32(row.actor), importId: id32(row.importId) }]
  }
}
/**
 * What an import is called, whichever committee and signatures prove it. The preimage is one
 * CBOR map, so a predicate can compute it (`importIdOf` in the kit).
 */
export const importId = (sourceLogId: Bytes32, sourceDomainId: string, row: ImportedRow, throughMs: bigint): Bytes32 => sha256(encodeLedgerCbor(toCbor({
  [IMPORT]: { row: rowName(row, throughMs), sourceDomainIdHash: sha256(utf8(sourceDomainId)), sourceLogId: id32(sourceLogId) } })))
export const importIdOf = (x: LedgerImport): Bytes32 => importId(x.attestation.logId, x.attestation.domainId, x.row, x.attestation.executedThroughMs)

function wireRow(row: ImportedRow): CborVal {
  switch (row.kind) {
    case 'object': return record({ kind: toCbor(row.kind), object: encodeVersionedObject(row.object) })
    case 'account': return toCbor({ kind: row.kind, principalId: id32(row.principalId), resourceId: id32(row.resourceId), balance: u256ToBytes(row.balance) })
    case 'unused': return toCbor({ kind: row.kind, actor: id32(row.actor), importId: id32(row.importId) })
  }
}
export const encodeLedgerImport = (x: LedgerImport): CborVal => record({
  attestation: toCbor(x.attestation), certificate: toCbor(x.certificate),
  committee: toCbor(x.committee.members.map(m => ({ pubKey: fixedBytes(m.pubKey, 1952), weight: checkedUint(m.weight) }))),
  row: wireRow(x.row), proof: toCbor(x.proof) })

const readAttestation = fields<ExecutionSignable>({ logId: digest, domainId, contractHash: digest, committeeConfigHash: digest,
  executedThroughMs: u64, executedInputFrontierHash: digest, executionFrontierHash: digest, domainStateRoot: digest })
const readCertificate = fields<SettlementQC>({ format: oneOf('chronolog-settlement-qc/v1'), qcKind: oneOf('execution'), committeeConfigHash: digest,
  signerBitmap: raw, signatures: list(signature) })
const readMember: Reader<CommitteeMember> = v => {
  const { pubKey, weight } = fields<{ pubKey: Uint8Array; weight: bigint }>({ pubKey: x => fixedBytes(raw(x), 1952), weight: u64 })(v)
  return { pubKey, principalId: principalId(pubKey), weight }
}
const members = list(readMember)
export const decodeLedgerImport = (v: CborVal | Uint8Array): LedgerImport => readPart(v, fields<LedgerImport>({
  attestation: readAttestation, certificate: readCertificate, committee: x => ({ members: members(x) }),
  row: byKind<ImportedRow>({
    object: fields({ kind: oneOf('object'), object: x => decodeVersionedObject(x) }),
    account: fields({ kind: oneOf('account'), principalId: digest, resourceId: digest, balance: amount }),
    unused: fields({ kind: oneOf('unused'), actor: digest, importId: digest }),
  }), proof: raw }))

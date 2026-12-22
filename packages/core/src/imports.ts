import type { ProllyInclusionProof } from '@chronolog/prolly'
import { encodeLedgerCbor, record, toCbor, type CborVal } from './cbor.js'
import { encodeUtf8LenPrefixed, fixedBytes, prefixedHash } from './ids.js'
import { digest, fields, list, oneOf, raw, readValue, signature, str, u32, u64, type Reader } from './reader.js'
import { decodeVersionedObject, encodeVersionedObject, type VersionedObject } from './transition.js'
import { checkedUint } from './u256.js'
import type { Bytes32, CommitteeConfig, ExecutionSignable, SettlementQC } from './types.js'

/**
 * An object of another ledger, with what convinces this one that it is there: the state its
 * committee signed (`attestation`, `certificate`) and the path from that state's tables root to the
 * object (`proof`). Anyone may carry an import; it needs no trust in who does.
 */
export interface ObjectImport {
  readonly attestation: ExecutionSignable
  readonly certificate: SettlementQC
  readonly object: VersionedObject
  readonly proof: Pick<ProllyInclusionProof, 'rootHeader'> & { readonly entry: Pick<ProllyInclusionProof['entry'], 'valueHash' | 'levels'> }
}

/**
 * A ledger this one accepts objects of: its log, its domain and the committee whose signatures, of
 * more than two thirds of the weight, this ledger believes about its state. Part of the binding's
 * signed config, so changing it is an authority act.
 */
export interface ImportSource {
  readonly logId: Bytes32
  readonly domainId: string
  readonly committee: CommitteeConfig
}

/**
 * What an import is called and used up as: one version of one object of one ledger, whichever cut and
 * signatures prove it.
 */
export const importId = (sourceLogId: Bytes32, sourceDomainId: string, object: { objectId: Bytes32; version: bigint }): Bytes32 =>
  prefixedHash('chronolog-ledger/import/v1', fixedBytes(sourceLogId), encodeUtf8LenPrefixed(sourceDomainId),
    encodeLedgerCbor(toCbor([fixedBytes(object.objectId), checkedUint(object.version)])))
export const importIdOf = (x: ObjectImport): Bytes32 => importId(x.attestation.logId, x.attestation.domainId, x.object)

export const encodeObjectImport = (x: ObjectImport): CborVal => {
  const { attestation, certificate, object, proof: { rootHeader: h, entry } } = x
  return record({ attestation: toCbor(attestation), certificate: toCbor(certificate), object: encodeVersionedObject(object),
    proof: toCbor({
      rootHeader: { keyMode: h.keyMode, domain: h.domain, chunker: { targetSize: h.chunker.targetSize, minSize: h.chunker.minSize, maxSize: h.chunker.maxSize },
        count: h.count, height: h.height, merkleRoot: h.merkleRoot, nodeCasHash: h.nodeCasHash },
      entry: { valueHash: entry.valueHash, levels: entry.levels.map(l => ({ steps: l.steps.map(s => ({ side: s.side, count: s.count, hash: s.hash })) })) },
    }) })
}
const readAttestation = fields<ExecutionSignable>({ logId: digest, domainId: str, contractHash: digest, committeeConfigHash: digest,
  executedThroughMs: u64, executedInputFrontierHash: digest, executionFrontierHash: digest, domainStateRoot: digest })
const readCertificate = fields<SettlementQC>({ format: oneOf('chronolog-settlement-qc/v1'), qcKind: oneOf('execution'), committeeConfigHash: digest,
  signerBitmap: raw, signatures: list(signature) })
const count: Reader<number> = u32
const readProof = fields<ObjectImport['proof']>({
  rootHeader: fields<ObjectImport['proof']['rootHeader']>({ keyMode: oneOf('order-keyed'), domain: str,
    chunker: fields({ targetSize: count, minSize: count, maxSize: count }), count, height: count, merkleRoot: digest, nodeCasHash: str }),
  entry: fields<ObjectImport['proof']['entry']>({ valueHash: str,
    levels: list(fields<ObjectImport['proof']['entry']['levels'][number]>({ steps: list(fields({ side: oneOf('left', 'right'), count, hash: digest })) })) }),
})
export const decodeObjectImport = (v: CborVal | Uint8Array): ObjectImport => readValue(v, fields<ObjectImport>({
  attestation: readAttestation, certificate: readCertificate, object: x => decodeVersionedObject(x), proof: readProof }))

import { verifyMLDSA65Sync as chronologVerifyMLDSA65Sync } from '@chronolog/peer-session/kernel'
import { asRecord, decodeLedgerCbor, encodeLedgerCbor, expectTag, toCbor } from './cbor.js'
import { compareBytes, equalBytes, fixedBytes, prefixedHash, principalId, sha256 } from './ids.js'
import type { Bytes32, U64 } from './types.js'
import { checkedUint, U64_MAX } from './u256.js'

export interface CommitteeMember {
  readonly principalId: Bytes32
  readonly pubKey: Uint8Array
  readonly weight: U64
}

export interface CommitteeConfig {
  readonly members: readonly CommitteeMember[]
}

export interface SettlementQC {
  readonly format: 'chronolog-settlement-qc/v1'
  readonly qcKind: 'execution'
  readonly committeeConfigHash: Bytes32
  readonly signerBitmap: Uint8Array
  readonly signatures: readonly Uint8Array[]
}

/** What a committee attests of its ledger: running this program over all that was final by then leads to the state with this root. */
export interface ExecutionSignable {
  readonly logId: Bytes32
  readonly domainId: string
  readonly contractHash: Bytes32
  readonly committeeConfigHash: Bytes32
  readonly executedThroughMs: U64
  readonly domainStateRoot: Bytes32
}

/** A state of a ledger and its committee's signatures over it: what every import from that state shares. */
export interface CertifiedState { readonly attestation: ExecutionSignable; readonly certificate: SettlementQC; readonly committee: CommitteeConfig }
export type SignatureVerifier = (publicKey: Uint8Array, message: Uint8Array, signature: Uint8Array) => boolean

export const COMMITTEE = 'chronolog-ledger/committee/v2'
/** The most members a committee may have: as many as fit in the statement by which it hands over (Spec 06 §1.4). A larger one would find out only when it wants to. */
export const MAX_COMMITTEE = 58
/** Names a committee by the ids and weights of its members. An id is the hash of a key, so the keys need not be in it, and a contract can compute it too. */
export const committeeConfigHash = (c: CommitteeConfig) => sha256(encodeLedgerCbor(toCbor({ [COMMITTEE]: c.members.map(m => ({ id: m.principalId, weight: m.weight })) })))
export const executionAttestationPreimage = (s: ExecutionSignable) => prefixedHash('chronolog-ledger/qc-exec/v2', encodeLedgerCbor(toCbor(s)))

// ML-DSA-65 is Chronolog's zero-import wasm module (@chronolog/protocol mldsa65.wasm), the same
// verifier every Chronolog runtime uses. workerd and other runtimes without run-time wasm compilation
// call installMLDSA65Module with the compiled module before the first verification.
export { installMLDSA65Module, mldsa65PublicKeyFromSeedSync, signMLDSA65Sync } from '@chronolog/peer-session'
/** ML-DSA-65.Verify (FIPS 204) with Chronolog's `chronolog/ML-DSA-65/v1` context, via the wasm module. */
export const verifyMLDSA65Sync: SignatureVerifier = (pk, message, sig) => chronologVerifyMLDSA65Sync(pk, message, sig)

export interface QCContext {
  logId: Bytes32
  domainId: string
  contractHash: Bytes32
  /** The executed cut the certificate attests. */
  throughMs: bigint
  verifySignature?: SignatureVerifier
}
type Failure = { ok: false; code: string }
const fail = (code: string): Failure => ({ ok: false, code })
export type QCResult = Failure | { ok: true; signedWeight: bigint; totalWeight: bigint; indices: number[] }

export function validateCommitteeConfig(committee: CommitteeConfig): Failure | { ok: true; totalWeight: bigint } {
  const members = committee.members
  if (!Array.isArray(members) || !members.length || Object.keys(committee).length !== 1) return fail('qc:invalid_config')
  if (members.length > MAX_COMMITTEE) return fail('qc:too_many_members')
  let totalWeight = 0n
  for (const [i, m] of members.entries()) {
    if (!m || Object.keys(m).length !== 3 || !(m.pubKey instanceof Uint8Array) || m.pubKey.length !== 1952 ||
      !(m.principalId instanceof Uint8Array) || !equalBytes(principalId(m.pubKey), m.principalId) ||
      (i > 0 && compareBytes(members[i-1]!.principalId, m.principalId) >= 0) ||
      typeof m.weight !== 'bigint' || m.weight <= 0n || m.weight > U64_MAX) return fail('qc:invalid_config')
    totalWeight += m.weight
    // As a weighted committee anchor policy (CR-7): the total weight is a u64.
    if (totalWeight > U64_MAX) return fail('qc:weight_overflow')
  }
  return { ok: true, totalWeight }
}

export function verifySettlementQC(s: ExecutionSignable, qc: SettlementQC, committee: CommitteeConfig, ctx: QCContext): QCResult {
  const validated = validateCommitteeConfig(committee)
  if (!validated.ok) return validated
  if (qc.format !== 'chronolog-settlement-qc/v1') return fail('qc:invalid_config')
  const { members } = committee, { totalWeight } = validated
  let signedWeight = 0n
  const indices: number[] = []
  for (const [i, m] of members.entries()) {
    if ((qc.signerBitmap[i >> 3] ?? 0) & (1 << (i & 7))) {
      indices.push(i)
      signedWeight += m.weight
    }
  }
  const config = committeeConfigHash(committee)
  if ('signerBitmap' in s || qc.qcKind !== 'execution'
    || !equalBytes(s.logId, ctx.logId) || s.domainId !== ctx.domainId
    || !equalBytes(s.contractHash, ctx.contractHash)
    || s.executedThroughMs !== ctx.throughMs
    || !equalBytes(qc.committeeConfigHash, config)
    || !equalBytes(s.committeeConfigHash, config)) return fail('qc:context_mismatch')
  if (qc.signerBitmap.length !== Math.ceil(members.length / 8)) return fail('qc:bitmap_length')
  const tail = members.length % 8
  if (tail && qc.signerBitmap.at(-1)! >>> tail) return fail('qc:nonzero_bitmap_padding')
  if (indices.length !== qc.signatures.length) return fail('qc:sig_count_mismatch')
  if (qc.signatures.some(sig => sig.length !== 3309)) return fail('qc:invalid_sig_length')
  if (signedWeight * 3n <= totalWeight * 2n) return fail('qc:insufficient_weight')
  let preimage: Uint8Array
  try {
    for (const v of Object.values(s)) {
      if (v instanceof Uint8Array) fixedBytes(v)
      else if (typeof v === 'bigint') checkedUint(v)
    }
    preimage = executionAttestationPreimage(s)
  } catch { return fail('qc:context_mismatch') }
  const verify = ctx.verifySignature ?? verifyMLDSA65Sync
  for (const [k, i] of indices.entries()) {
    if (!verify(members[i]!.pubKey, preimage, qc.signatures[k]!)) return fail('qc:invalid_signature')
  }
  return { ok: true, signedWeight, totalWeight, indices }
}

/** A certificate of the members `sign` answers for, one ML-DSA-65 signature per bit of the bitmap over `committee.members`. */
export function settlementQC(committee: CommitteeConfig,
    sign: (member: CommitteeConfig['members'][number]) => Uint8Array | undefined): SettlementQC {
  fits(committee.members)
  const signerBitmap = new Uint8Array(Math.ceil(committee.members.length / 8)), signatures: Uint8Array[] = []
  committee.members.forEach((m, i) => {
    const signature = sign(m)
    if (!signature) return
    signerBitmap[i >> 3]! |= 1 << (i & 7)
    signatures.push(fixedBytes(signature, 3309))
  })
  return { format: 'chronolog-settlement-qc/v1', qcKind: 'execution', committeeConfigHash: committeeConfigHash(committee), signerBitmap, signatures }
}
function fits(members: readonly unknown[]) {
  if (members.length > MAX_COMMITTEE) throw new RangeError(`committee: ${members.length} members, but one of more than ${MAX_COMMITTEE} could never hand over to another`)
}
/** A committee of `members`, in the order certificates index them. */
export function committeeOf(members: readonly { readonly publicKey: Uint8Array; readonly weight?: bigint }[]): CommitteeConfig {
  fits(members)
  return { members: members.map(m => ({ pubKey: m.publicKey, principalId: principalId(m.publicKey), weight: m.weight ?? 1n }))
    .sort((a, b) => compareBytes(a.principalId, b.principalId)) }
}

export function decodeSettlementQC(raw: Uint8Array): SettlementQC {
  const r = asRecord(decodeLedgerCbor(raw))
  if (Object.keys(r).length !== 5 || expectTag(r.format, 'text').value !== 'chronolog-settlement-qc/v1' || expectTag(r.qcKind, 'text').value !== 'execution') throw new TypeError('invalid QC')
  return {
    format: 'chronolog-settlement-qc/v1', qcKind: 'execution',
    committeeConfigHash: fixedBytes(expectTag(r.committeeConfigHash, 'bytes').value),
    signerBitmap: expectTag(r.signerBitmap, 'bytes').value,
    signatures: expectTag(r.signatures, 'array').items.map(x => expectTag(x, 'bytes').value),
  }
}

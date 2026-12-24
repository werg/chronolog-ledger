import { verifyMLDSA65Sync as chronologVerifyMLDSA65Sync } from '@chronolog/peer-session/kernel'
import { as, domainId, id, list, publicKey, raw, record, signature, u64, type Of } from './codec.js'
import { compareBytes, equalBytes, fixedBytes, prefixedHash, principalId } from './ids.js'
import type { Bytes32 } from './types.js'
import { U64_MAX, uint64be } from './u256.js'

/** A member. The wire has no id, since that is the hash of the key. */
export const CommitteeMember = as(record({ pubKey: publicKey, weight: u64 }), m => ({ ...m, principalId: principalId(m.pubKey) }), ({ pubKey, weight }) => ({ pubKey, weight }))
export type CommitteeMember = Of<typeof CommitteeMember>
export const CommitteeConfig = as(list(CommitteeMember), members => ({ members }), c => c.members)
export type CommitteeConfig = Of<typeof CommitteeConfig>
/** Who signed, by a bit for each member, and their signatures in that order. */
export const Certificate = record({ signerBitmap: raw, signatures: list(signature) })
export type Certificate = Of<typeof Certificate>
/** What a committee attests of its ledger: running this program over all that was final by then leads to the state with this root. */
export const Attestation = record({ logId: id, domainId, contractHash: id, committeeConfigHash: id, executedThroughMs: u64, domainStateRoot: id })
export type Attestation = Of<typeof Attestation>
/** A state with what convinces anybody that this committee signed it. Whether to believe the committee is another question. */
export const Certified = record({ committee: CommitteeConfig, attestation: Attestation, certificate: Certificate })
export type Certified = Of<typeof Certified>

export type SignatureVerifier = (publicKey: Uint8Array, message: Uint8Array, signature: Uint8Array) => boolean

/** The most members a committee may have: as many as fit in the statement by which it hands over (Spec 06 §1.4). A larger one would find out only when it wants to. */
export const MAX_COMMITTEE = 58
/** Names a committee by the ids and weights of its members. */
export const committeeConfigHash = (c: CommitteeConfig) => prefixedHash('chronolog-ledger/committee/v3', ...c.members.flatMap(m => [fixedBytes(m.principalId), uint64be(m.weight)]))
export const attestationHash = (a: Attestation) => prefixedHash('chronolog-ledger/qc-exec/v2', Attestation.encode(a))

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

/** Whether members with more than two thirds of the weight signed that state, and it is the one that `ctx` is about. */
export function verifyCertified({ committee, attestation: a, certificate: c }: Certified, ctx: QCContext): QCResult {
  const validated = validateCommitteeConfig(committee)
  if (!validated.ok) return validated
  const { members } = committee, { totalWeight } = validated
  const indices = members.flatMap((_, i) => (c.signerBitmap[i >> 3] ?? 0) & 1 << (i & 7) ? [i] : [])
  const signedWeight = indices.reduce((n, i) => n + members[i]!.weight, 0n)
  if (!equalBytes(a.logId, ctx.logId) || a.domainId !== ctx.domainId || !equalBytes(a.contractHash, ctx.contractHash) || a.executedThroughMs !== ctx.throughMs
    || !equalBytes(a.committeeConfigHash, committeeConfigHash(committee))) return fail('qc:context_mismatch')
  if (c.signerBitmap.length !== Math.ceil(members.length / 8)) return fail('qc:bitmap_length')
  const tail = members.length % 8
  if (tail && c.signerBitmap.at(-1)! >>> tail) return fail('qc:nonzero_bitmap_padding')
  if (indices.length !== c.signatures.length) return fail('qc:sig_count_mismatch')
  if (c.signatures.some(sig => sig.length !== 3309)) return fail('qc:invalid_sig_length')
  if (signedWeight * 3n <= totalWeight * 2n) return fail('qc:insufficient_weight')
  let message: Uint8Array
  try { message = attestationHash(a) } catch { return fail('qc:context_mismatch') }
  const verify = ctx.verifySignature ?? verifyMLDSA65Sync
  if (!indices.every((i, k) => verify(members[i]!.pubKey, message, c.signatures[k]!))) return fail('qc:invalid_signature')
  return { ok: true, signedWeight, totalWeight, indices }
}

/** A certificate of the members `sign` answers for, one ML-DSA-65 signature per bit of the bitmap over `committee.members`. */
export function certificateOf(committee: CommitteeConfig, sign: (member: CommitteeMember) => Uint8Array | undefined): Certificate {
  fits(committee.members)
  const signerBitmap = new Uint8Array(Math.ceil(committee.members.length / 8)), signatures: Uint8Array[] = []
  committee.members.forEach((m, i) => {
    const signature = sign(m)
    if (!signature) return
    signerBitmap[i >> 3]! |= 1 << (i & 7)
    signatures.push(fixedBytes(signature, 3309))
  })
  return { signerBitmap, signatures }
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

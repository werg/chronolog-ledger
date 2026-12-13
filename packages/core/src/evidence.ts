import { claimSnapshot, localHandle } from './local-claim.js'
export { isVerifiedClaim } from './local-claim.js'
import {
  array, asRecord, bytes, decodeLedgerCbor, encodeLedgerCbor, expectTag, record, toCbor, type CborVal,
} from './cbor.js'
import {
  compareBytes, concatBytes, effectId, effectPayloadDigest, equalBytes, fixedBytes, principalId, sha256, utf8,
} from './sha256.js'
import { checkedUint, U64_MAX } from './u256.js'
import { verifyProllyProof } from './state-tree.js'
import {
  committeeConfigHash, decodeOutboxRecord, decodeVersionedObject, domainStateRoot, executionAttestationPreimage, executionFrontierHash,
  exportId, exportPayloadDigest, FoldInterruptedError, HostFaultError, inputFrontierHash,
  ledgerTopicDigest, settlementCommitPreimage, settlementReadinessPreimage, encodeExecutionFrontier,
  type AcceptancePolicy, type AvailabilityClaim, type Bytes32, type CertifiedExport, type ClaimBundle,
  type ClosedAcceptancePolicy, type ClosedPolicyContext, type ClosedVerifiedClaim, type CommitteeConfig,
  type ComputationBinding, type ComputationFact, type ExecutionFrontier, type LocalObservations,
  type LocalPolicyContext, type PolicyContext, type PolicyVerdict, type ProofReceipt, type SettlementBatchInput,
  type SettlementQC, type SettlementSignable, type SignatureVerifier, type VerifiedClaim,
} from './types.js'

// FIPS 202 SHAKE reader for the verification-only FIPS 204 profile.
const rotation = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
const roundConstants = [
  0x1n, 0x8082n, 0x800000000000808an, 0x8000000080008000n, 0x808bn, 0x80000001n,
  0x8000000080008081n, 0x8000000000008009n, 0x8an, 0x88n, 0x80008009n, 0x8000000an,
  0x8000808bn, 0x800000000000008bn, 0x8000000000008089n, 0x8000000000008003n,
  0x8000000000008002n, 0x8000000000000080n, 0x800an, 0x800000008000000an,
  0x8000000080008081n, 0x8000000000008080n, 0x80000001n, 0x8000000080008008n,
]
function permute(a: bigint[]) {
  const b: bigint[] = [], c: bigint[] = []
  const rot = (v: bigint, n: bigint) => ((v << n) | (v >> (64n - n))) & U64_MAX
  for (const rc of roundConstants) {
    for (let x = 0; x < 5; x++) c[x] = a[x]! ^ a[x+5]! ^ a[x+10]! ^ a[x+15]! ^ a[x+20]!
    for (let x = 0; x < 5; x++) {
      const d = c[(x+4)%5]! ^ rot(c[(x+1)%5]!, 1n)
      for (let y = 0; y < 5; y++) {
        const i = x + 5*y
        b[y + 5*((2*x+3*y)%5)] = rot(a[i]! ^ d, BigInt(rotation[i]!))
      }
    }
    for (let row = 0; row < 25; row += 5) {
      for (let x = 0; x < 5; x++) a[row+x] = b[row+x]! ^ (~b[row+(x+1)%5]! & b[row+(x+2)%5]!)
    }
    a[0] = a[0]! ^ rc
  }
}
function shakeReader(data: Uint8Array, rate = 136) {
  const state = Array<bigint>(25).fill(0n)
  const padded = new Uint8Array((Math.floor(data.length / rate) + 1) * rate)
  padded.set(data)
  padded[data.length] = 31
  padded[padded.length - 1] = padded[padded.length - 1]! | 128
  const view = new DataView(padded.buffer)
  for (let start = 0; start < padded.length; start += rate) {
    for (let i = 0; i < rate / 8; i++) state[i] = state[i]! ^ view.getBigUint64(start + 8*i, true)
    permute(state)
  }
  let pos = 0
  return () => {
    if (pos === rate) { permute(state); pos = 0 }
    const i = pos++
    return Number((state[i >> 3]! >> BigInt(8 * (i & 7))) & 255n)
  }
}
const shake = (data: Uint8Array, length: number) => Uint8Array.from({ length }, shakeReader(data))

// Products of reduced coefficients fit exactly in 46 bits. No Montgomery representation.
const Q = 8380417
const mod = (x: number) => ((x % Q) + Q) % Q
const zetas = Array.from({ length: 256 }, (_, i) => {
  let z = 1
  for (let j = 0; j < 8; j++, i >>= 1) z = mod(mod(z * z) * (i & 1 ? 1753 : 1))
  return z
})
function ntt(a: Int32Array, inverse = false) {
  let k = inverse ? 256 : 0
  for (let r = 0; r < 8; r++) {
    const len = 1 << (inverse ? r : 7 - r)
    for (let start = 0; start < 256; start += 2 * len) {
      const z = inverse ? -zetas[--k]! : zetas[++k]!
      for (let i = start; i < start + len; i++) {
        const x = a[i]!, y = a[i + len]!
        if (inverse) {
          a[i] = mod(x + y)
          a[i + len] = mod(z * (x - y))
        } else {
          const t = mod(z * y)
          a[i] = mod(x + t)
          a[i + len] = mod(x - t)
        }
      }
    }
  }
  if (inverse) for (let i = 0; i < 256; i++) a[i] = mod(a[i]! * 8347681)
  return a
}
function unpack(data: Uint8Array, offset: number, width: number) {
  let bits = 0, acc = 0
  return Int32Array.from({ length: 256 }, () => {
    while (bits < width) {
      acc |= data[offset++]! << bits
      bits += 8
    }
    const n = acc & ((1 << width) - 1)
    acc >>>= width
    bits -= width
    return n
  })
}

// FIPS 204 external context used by @chronolog/protocol's signMLDSA65Sync.
const signingContext = utf8('chronolog/ML-DSA-65/v1')
/** Pure ML-DSA-65.Verify, Chronolog direct message profile. */
export const verifyMLDSA65Sync: SignatureVerifier = (pk, message, sig) => {
  if (pk.length !== 1952 || sig.length !== 3309) return false
  const challenge = sig.subarray(0, 48)
  const z: Int32Array[] = []
  for (let j = 0; j < 5; j++) {
    const poly = unpack(sig, 48 + j*640, 20).map(n => 524288 - n)
    if (poly.some(n => Math.abs(n) >= 524288 - 196)) return false
    z.push(ntt(poly))
  }
  const hints = sig.subarray(3248)
  const c = new Int32Array(256)
  const draw = shakeReader(challenge)
  const signs = Uint8Array.from({ length: 8 }, draw)
  for (let i = 207; i < 256; i++) {
    let j = draw()
    while (j > i) j = draw()
    const bit = i - 207
    c[i] = c[j]!
    c[j] = 1 - 2 * ((signs[bit >> 3]! >> (bit & 7)) & 1)
  }
  ntt(c)
  let used = 0
  const packed = new Uint8Array(768)
  for (let row = 0; row < 6; row++) {
    const end = hints[55 + row]!
    if (end < used || end > 55) return false
    const hint = new Uint8Array(256)
    for (let i = used; i < end; i++) {
      if (i > used && hints[i]! <= hints[i-1]!) return false
      hint[hints[i]!] = 1
    }
    used = end
    const t = ntt(unpack(pk, 32 + row*320, 10).map(n => n << 13))
    const w = t.map((x, i) => mod(-c[i]! * x))
    for (let col = 0; col < 5; col++) {
      const next = shakeReader(concatBytes(pk.subarray(0, 32), Uint8Array.of(col, row)), 168)
      for (let i = 0; i < 256; i++) {
        let a: number
        do { a = next() | (next() << 8) | ((next() & 127) << 16) } while (a >= Q)
        w[i] = mod(w[i]! + a * z[col]![i]!)
      }
    }
    ntt(w, true)
    for (let i = 0; i < 256; i++) {
      const high = Math.floor((w[i]! + 261887) / 523776) & 15
      let low = w[i]! - high * 523776
      if (low > (Q-1)/2) low -= Q
      const corrected = hint[i] ? (high + (low > 0 ? 1 : -1)) & 15 : high
      const pos = row * 128 + (i >> 1)
      packed[pos] = packed[pos]! | (corrected << (4 * (i & 1)))
    }
  }
  if (hints.subarray(used, 55).some(b => b !== 0)) return false
  const mu = shake(concatBytes(shake(pk, 64), Uint8Array.of(0, signingContext.length), signingContext, message), 64)
  return equalBytes(challenge, shake(concatBytes(mu, packed), 48))
}

export interface QCContext {
  logId: Bytes32
  domainId: string
  contractHash: Bytes32
  epoch: bigint
  /** Commit height, activation height or executed input height respectively. */
  height: bigint
  signedAtHeight?: bigint
  verifySignature?: SignatureVerifier
}
type Failure = { ok: false; code: string }
const fail = (code: string): Failure => ({ ok: false, code })
export type QCResult = Failure | { ok: true; signedWeight: bigint; totalWeight: bigint; indices: number[] }

export function validateCommitteeConfig(committee: CommitteeConfig): Failure | { ok: true; totalWeight: bigint } {
  const members = committee.members
  if (!Array.isArray(members) || !members.length || Object.keys(committee).length !== 1) return fail('qc:invalid_config')
  let totalWeight = 0n
  for (const [i, m] of members.entries()) {
    if (!m || Object.keys(m).length !== 3 || !(m.pubKey instanceof Uint8Array) || m.pubKey.length !== 1952 ||
      !(m.principalId instanceof Uint8Array) || !equalBytes(principalId(m.pubKey), m.principalId) ||
      (i > 0 && compareBytes(members[i-1]!.principalId, m.principalId) >= 0) ||
      typeof m.weight !== 'bigint' || m.weight <= 0n || m.weight > U64_MAX) return fail('qc:invalid_config')
    totalWeight += m.weight
    if (totalWeight >= 1n << 128n) return fail('qc:weight_overflow')
  }
  return { ok: true, totalWeight }
}

export function verifySettlementQC(s: SettlementSignable, qc: SettlementQC, committee: CommitteeConfig, ctx: QCContext): QCResult {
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
  const ready = 'successorEpoch' in s, exec = 'atInputHeight' in s
  if ('signerBitmap' in s || qc.qcKind !== (ready ? 'readiness' : exec ? 'execution' : 'commit')
    || !equalBytes(s.logId, ctx.logId) || s.domainId !== ctx.domainId
    || !equalBytes(ready ? s.successorContractHash : s.contractHash, ctx.contractHash)
    || (ready ? s.successorEpoch : s.epoch) !== ctx.epoch
    || (ready ? s.activationHeight : exec ? s.atInputHeight : s.height) !== ctx.height
    || (exec && (s.signedAtHeight < s.atInputHeight || (ctx.signedAtHeight !== undefined && s.signedAtHeight !== ctx.signedAtHeight)))
    || !equalBytes(qc.committeeConfigHash, config)
    || !equalBytes(ready ? s.successorCommitteeConfigHash : s.committeeConfigHash, config)) return fail('qc:context_mismatch')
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
    preimage = ready ? settlementReadinessPreimage(s) : exec ? executionAttestationPreimage(s) : settlementCommitPreimage(s)
  } catch { return fail('qc:context_mismatch') }
  const verify = ctx.verifySignature ?? verifyMLDSA65Sync
  for (const [k, i] of indices.entries()) {
    if (!verify(members[i]!.pubKey, preimage, qc.signatures[k]!)) return fail('qc:invalid_signature')
  }
  return { ok: true, signedWeight, totalWeight, indices }
}

type Claim = ClosedVerifiedClaim | VerifiedClaim
const encoded = (v: unknown) => encodeLedgerCbor(toCbor(v))
const same = (a: unknown, b: unknown) => equalBytes(encoded(a), encoded(b))

export function computationBinding(b: ClaimBundle): ComputationBinding {
  if (!b.execution) throw new TypeError('claim:execution_unverified')
  const { logId, domainId, contractHash, epoch, programHash, configHash, stateOrValueRef } = b.subject
  return {
    logId, domainId, contractHash, epoch, programHash, configHash,
    inputFrontierHash: inputFrontierHash(b.coverage), executionFrontierHash: executionFrontierHash(b.execution),
    claimedOutputDigest: stateOrValueRef.claimedOutputDigest,
    dependencyCommitmentsDigest: sha256(encoded(b.dependencyCommitments)),
  }
}

function integrity(c: Claim, ctx: PolicyContext, root: boolean): string | undefined {
  const { bundle: b, verifiedOrdering: o } = c
  const { subject: s, coverage: f, execution: e } = b
  if (b.schema !== 'chronolog-claim-bundle/v1-draft' || !equalBytes(s.logId, f.logId) || s.domainId !== f.domainId)
    return 'SUBJECT_COVERAGE_MISMATCH'
  if (s.authorityHeight !== f.authorityLink.authorityHeight || !equalBytes(s.authorityRoot, f.authorityLink.authorityRoot))
    return 'AUTHORITY_CUT_MISMATCH'
  if (f.kind === 'causal-object-cut' || f.orderingMode !== o.mode ||
      (f.kind === 'settlement-batch' && (s.epoch !== f.epoch || !same(s.contractHash, f.contractHash)))) return 'ORDERING_MISMATCH'
  if (!equalBytes(inputFrontierHash(f), c.inputFrontierHash) || (e && !equalBytes(e.inputFrontierHash, c.inputFrontierHash)))
    return 'EXECUTION_INPUT_MISMATCH'
  if (!same(e ? executionFrontierHash(e) : null, c.executionFrontierHash) ||
      (e && !equalBytes(s.stateOrValueRef.domainStateRoot, e.domainStateRoot))) return 'SUBJECT_EXECUTION_MISMATCH'
  const expected: PolicyContext['expectedSubject'] = root ? ctx.expectedSubject : {}
  if (expected.logId && !equalBytes(expected.logId, s.logId)) return 'UNRECOGNIZED_LOG_ID'
  if (expected.domainId !== undefined && expected.domainId !== s.domainId) return 'UNRECOGNIZED_DOMAIN_ID'
  if (expected.contractHash && !same(expected.contractHash, s.contractHash)) return 'UNRECOGNIZED_CONTRACT_HASH'
  if (expected.programHash && !same(expected.programHash, s.programHash)) return 'UNRECOGNIZED_PROGRAM_HASH'
  if (expected.configHash && !same(expected.configHash, s.configHash)) return 'UNRECOGNIZED_CONFIG_HASH'
  if (c.contradicted) return 'COMPUTATION_CONTRADICTED'
  if (f.closedEnvironment !== o.closedEnvironment || o.authorityHeight !== s.authorityHeight ||
      !equalBytes(o.authorityRoot, s.authorityRoot) || o.epoch !== s.epoch || !same(o.contractHash, s.contractHash) ||
      (f.kind === 'settlement-batch' && (o.height !== f.height || !same(o.statementHash, f.statementHash))))
    return 'ORDERING_MISMATCH'
  if (b.dependencyCommitments.length !== b.requiredDependencies.length ||
      new Set(b.requiredDependencies.map(x => x.slotId)).size !== b.requiredDependencies.length ||
      b.requiredDependencies.some((slot, i) => !equalBytes(slot.commitment, b.dependencyCommitments[i]!)))
    return 'DEPENDENCY_COMMITMENT_MISMATCH'
  for (const fact of c.computationFacts) {
    if (!e || !same(fact.binding, computationBinding(b))) return 'CORROBORATION_BINDING_MISMATCH'
  }
  return undefined
}

const accepted: PolicyVerdict = { status: 'accepted', unmetObligations: [] }
function issue(code: string, path = '$', status: 'pending' | 'rejected' = 'rejected'): PolicyVerdict {
  return { status, unmetObligations: [{ code, severity: status, path, detail: code }] }
}
function combine(results: PolicyVerdict[], any: boolean): PolicyVerdict {
  if (any && !results.length) return issue('EMPTY_DISJUNCTION')
  if (any && results.some(v => v.status === 'accepted')) return accepted
  const pending = results.some(v => v.status === 'pending')
  const rejected = results.some(v => v.status === 'rejected')
  if (!pending && !rejected) return accepted
  return { status: pending && (any || !rejected) ? 'pending' : 'rejected',
    unmetObligations: results.flatMap(v => v.unmetObligations) }
}
function matchesComputation(p: Extract<AcceptancePolicy, { kind: 'requireComputation' }>, fact: ComputationFact, ctx: PolicyContext) {
  if (!p.allowed.includes(fact.kind) || (p.requireGenesisReplay && (fact.kind !== 'local-replay' || fact.replayBasis !== 'genesis'))) return false
  if (fact.kind === 'committee-attested') {
    const [n, d] = p.minCommitteeFraction ?? [0n, 1n]
    return d > 0n && fact.totalWeight > 0n && fact.attestedWeight <= fact.totalWeight &&
      fact.attestedWeight * d >= fact.totalWeight * n
  }
  if (fact.kind === 'validity-proven') {
    const desc = ctx.trustAnchors.qualifiedProofBackends.get(fact.backendId)
    return !!desc && desc.backendId === fact.backendId && desc.soundnessModel === fact.soundnessModel && desc.securityProfile === fact.securityProfile &&
      equalBytes(desc.relationId, fact.relationId) && equalBytes(desc.verifierDigest, fact.verifierDigest) &&
      equalBytes(desc.imageDigest, fact.imageDigest) && (!p.allowedBackends || p.allowedBackends.includes(fact.backendId)) &&
      (!p.allowedSoundness || p.allowedSoundness.includes(fact.soundnessModel))
  }
  if (fact.kind === 'challenged') {
    if (fact.status === 'slashed' || fact.status === 'disputed') return false
    return !p.requireUncontestedChallenge || (fact.status === 'uncontested-expired' &&
      ('committedHeight' in ctx ? ctx.committedHeight >= fact.challengeWindowEndsHeight && ctx.committedTimeMs >= fact.challengeWindowEndsMs
        : ctx.verifierClockMs >= fact.challengeWindowEndsMs))
  }
  return true
}

function evaluate(rootPolicy: AcceptancePolicy, claim: Claim, ctx: PolicyContext, local: boolean): PolicyVerdict {
  if (!Number.isSafeInteger(ctx.maxDependencyDepth) || ctx.maxDependencyDepth < 1) return issue('INVALID_POLICY_DEPTH')
  let remaining = 4096
  const now = local ? (ctx as LocalPolicyContext).verifierClockMs : (ctx as ClosedPolicyContext).committedTimeMs
  function visit(p: AcceptancePolicy, c: Claim, depth: number, path: string, level: number, entry: boolean): PolicyVerdict {
    const reject = (code: string) => issue(code, path)
    const wait = (code: string) => issue(code, path, 'pending')
    if (--remaining < 0 || level > 64) return reject('POLICY_LIMIT_EXCEEDED')
    if (entry) {
      const problem = integrity(c, ctx, level === 0)
      if (problem) return reject(problem)
    }
    const s = c.bundle.subject, o = c.verifiedOrdering
    const observations = local ? (c as VerifiedClaim).localObservations : undefined
    const halted = o.halted || observations?.localTrackerHalt != null
    if (halted && !(p.kind === 'requireOrdering' && p.allowHalted) &&
        !(p.kind === 'anyOf' && p.policies.length)) return reject('ORDERING_HALTED')
    switch (p.kind) {
      case 'allOf': case 'anyOf':
        return combine(p.policies.map((child, i) => visit(child, c, depth, path + '.' + i, level + 1, false)), p.kind === 'anyOf')
      case 'requireSubject':
        if (p.logIds && !p.logIds.some(x => equalBytes(x, s.logId))) return reject('UNRECOGNIZED_LOG_ID')
        if (p.domainIds && !p.domainIds.includes(s.domainId)) return reject('UNRECOGNIZED_DOMAIN_ID')
        if (p.contractHashes && !p.contractHashes.some(x => same(x, s.contractHash))) return reject('UNRECOGNIZED_CONTRACT_HASH')
        if (p.programHashes && !p.programHashes.some(x => equalBytes(x, s.programHash))) return reject('UNRECOGNIZED_PROGRAM_HASH')
        if (p.configHashes && !p.configHashes.some(x => equalBytes(x, s.configHash))) return reject('UNRECOGNIZED_CONFIG_HASH')
        return p.requireBindingSealed && !s.bindingSealed ? reject('BINDING_UNSEALED') : accepted
      case 'requireOrdering': {
        if (p.allowedModes && !p.allowedModes.includes(o.mode)) return reject('ORDERING_MODE_MISMATCH')
        if (p.allowedFaultModels && !p.allowedFaultModels.includes(o.faultModel.kind)) return reject('FAULT_MODEL_MISMATCH')
        if (p.requireClosedEnvironment && !o.closedEnvironment) return reject('OPEN_ENVIRONMENT')
        if (p.requireProtectCertifiedPrefix && !o.protectCertifiedPrefix) return reject('UNPROTECTED_PREFIX')
        const ranks = { provisional: 0, membership: 1, prefix: 2 }
        return p.minStability && ranks[o.stability] < ranks[p.minStability] ? wait('STABILITY_INSUFFICIENT') : accepted
      }
      case 'requireComputation':
        if ([...c.computationFacts].some(f => matchesComputation(p, f, ctx))) return accepted
        if (p.allowed.includes('validity-proven') && [...c.computationFacts].some(f =>
          f.kind === 'validity-proven' && p.allowedSoundness && !p.allowedSoundness.includes(f.soundnessModel)))
          return reject('PROOF_SOUNDNESS_INSUFFICIENT')
        return !c.computationFacts.size || [...c.computationFacts].some(f => f.kind === 'challenged' && f.status === 'challenge-window-open')
          ? wait('COMPUTATION_PENDING') : reject('COMPUTATION_DISALLOWED')
      case 'requireDisclosure': return p.allowed.includes(c.verifiedDisclosure.kind) ? accepted : reject('DISCLOSURE_DISALLOWED')
      case 'requireAvailability': case 'requirePortableAvailability': {
        if (!local && p.kind === 'requireAvailability') return reject('LOCAL_CLAUSE_FORBIDDEN')
        const facts: ReadonlySet<AvailabilityClaim> = observations?.availabilityFacts ?? (c as ClosedVerifiedClaim).portableAvailabilityFacts
        const allowed: readonly string[] = p.allowed
        for (const a of facts) {
          if (!allowed.includes(a.kind)) continue
          if (a.kind === 'externally-retained' && a.mechanism.subtype === 'committee-retained') {
            const m = a.mechanism
            if (m.retainedWeight < m.requiredWeight || (m.retentionExpiresAtMs !== null &&
                m.retentionExpiresAtMs <= now + (p.minRetentionLeadMs ?? 0n))) continue
          }
          return accepted
        }
        return wait('AVAILABILITY_INSUFFICIENT')
      }
      case 'requireFreshWithin': {
        if (!local || !observations) return reject('LOCAL_CLAUSE_FORBIDDEN')
        const f = observations.freshness
        if (f.freshnessSource === 'local-verification-only' || f.frontierObservedAtMs === null ||
            (p.allowedFreshnessSources && !p.allowedFreshnessSources.includes(f.freshnessSource))) return wait('FRESHNESS_UNOBSERVED')
        if (now - f.frontierObservedAtMs > p.maxAgeMs) return wait('FRESHNESS_EXPIRED')
        if (p.maxHeightLag !== undefined && f.observedHeight !== null && o.height !== null &&
            f.observedHeight - o.height > p.maxHeightLag) return wait('HEIGHT_LAG_EXCEEDED')
        const barrier = (ctx as LocalPolicyContext).activeReadBarrier
        if (p.requireReadBarrier && (!barrier || !f.readBarrier || f.readBarrier.kind !== barrier.kind ||
            !equalBytes(f.readBarrier.barrierId, barrier.barrierId) || f.readBarrier.satisfiedAtMs < barrier.issuedAtMs ||
            (barrier.minRequiredHeight !== undefined && (o.height === null || o.height < barrier.minRequiredHeight)))) return wait('READ_BARRIER_STALE')
        return accepted
      }
      case 'requireDependenciesSatisfy': {
        const slots = c.bundle.requiredDependencies
        if (p.requireAuthoritySlot !== false && s.domainId !== 'authority' && !slots.some(x => x.relation === 'authority'))
          return reject('AUTHORITY_DEPENDENCY_OMITTED')
        const results: PolicyVerdict[] = []
        for (const slot of slots) {
          if ((!slot.required && !p.includeOptional) || (p.relations && !p.relations.includes(slot.relation))) continue
          const dep = c.verifiedDependencies.get(slot.slotId)
          if (!dep || !same(dep.slot, slot)) return reject('DEPENDENCY_REQUIRED_OMITTED')
          if (dep.status !== 'verified' || !dep.claim) {
            results.push(wait(dep.status === 'reconciling' ? 'DEPENDENCY_RECONCILING' : 'DEPENDENCY_MISSING'))
            continue
          }
          const sub = dep.claim.bundle.subject
          if (!equalBytes(sub.logId, slot.expectedLogId) || sub.domainId !== slot.expectedDomainId) return reject('DEPENDENCY_SUBJECT_MISMATCH')
          const next = p.target.kind === 'self' ? Math.min(depth - 1, p.target.maxDepth) : depth - 1
          if (next < 0 || !Number.isSafeInteger(next)) return reject('DEPENDENCY_DEPTH_EXCEEDED')
          results.push(visit(p.target.kind === 'self' ? rootPolicy : p.target.policy, dep.claim, next, path + '.' + slot.slotId, level + 1, true))
        }
        return combine(results, false)
      }
      default: return reject('UNKNOWN_POLICY')
    }
  }
  return visit(rootPolicy, claim, ctx.maxDependencyDepth, '$', 0, true)
}

export function evaluateLocalAcceptancePolicy(p: AcceptancePolicy, claim: VerifiedClaim, ctx: LocalPolicyContext): PolicyVerdict {
  const c = claimSnapshot(claim)
  return c ? evaluate(p, c, ctx, true) : issue('CLAIM_EVIDENCE_UNVERIFIED')
}
export function evaluateClosedAdmissionPolicy(p: ClosedAcceptancePolicy, claim: ClosedVerifiedClaim, ctx: ClosedPolicyContext): PolicyVerdict {
  if ('localObservations' in claim || 'verifierClockMs' in ctx) return issue('LOCAL_CLAUSE_FORBIDDEN')
  // Reject a mixed policy even when a sibling of a local clause could satisfy anyOf.
  const stack: AcceptancePolicy[] = [p]
  let budget = 4096
  while (stack.length) {
    if (--budget < 0) return issue('POLICY_LIMIT_EXCEEDED')
    const node = stack.pop()!
    if (node.kind === 'requireAvailability' || node.kind === 'requireFreshWithin') return issue('LOCAL_CLAUSE_FORBIDDEN')
    if (node.kind === 'allOf' || node.kind === 'anyOf') {
      if (node.policies.length > budget) return issue('POLICY_LIMIT_EXCEEDED')
      stack.push(...node.policies)
    } else if (node.kind === 'requireDependenciesSatisfy' && node.target.kind === 'policy') stack.push(node.target.policy)
  }
  return evaluate(p, claim, ctx, false)
}

const ordered: ClosedAcceptancePolicy = { kind: 'requireOrdering', allowedModes: ['settled-sequence'],
  allowedFaultModels: ['tendermint-bft'], minStability: 'prefix', requireClosedEnvironment: true, requireProtectCertifiedPrefix: true }
const deps: ClosedAcceptancePolicy = { kind: 'requireDependenciesSatisfy', target: { kind: 'self', maxDepth: 8 } }
const portable: ClosedAcceptancePolicy = { kind: 'requirePortableAvailability', allowed: ['claim-witness-complete', 'externally-retained'] }
const independent: ClosedAcceptancePolicy = { kind: 'requireComputation', allowed: ['local-replay', 'validity-proven'], allowedSoundness: ['transparent-pq-128'] }
const continuation: AcceptancePolicy = { kind: 'requireAvailability', allowed: ['history-complete', 'continuation-complete'] }
const draftComputation: ClosedAcceptancePolicy = { kind: 'requireComputation', allowed: ['local-replay', 'checkpoint-trusted'] }
export const POLICY_DRAFT_LOCAL: AcceptancePolicy = { kind: 'allOf', policies: [
  draftComputation, { kind: 'requireAvailability', allowed: ['history-complete', 'continuation-complete', 'claim-witness-complete'] },
] }
export const POLICY_COLLAB_CONVERGED: AcceptancePolicy = { kind: 'allOf', policies: [draftComputation, continuation, deps] }
export const POLICY_BFT_CHECKPOINT_TRUSTED: AcceptancePolicy = { kind: 'allOf', policies: [
  ordered, { kind: 'requireComputation', allowed: ['local-replay', 'validity-proven', 'checkpoint-trusted'],
    allowedSoundness: ['transparent-pq-128'] }, continuation, deps,
] }
export const POLICY_BFT_PREFIX: ClosedAcceptancePolicy = { kind: 'allOf', policies: [
  ordered, { kind: 'anyOf', policies: [
    { kind: 'requireComputation', allowed: ['local-replay'] },
    { kind: 'allOf', policies: [
      { kind: 'requireComputation', allowed: ['validity-proven'], allowedSoundness: ['transparent-pq-128'] },
      { kind: 'requirePortableAvailability', allowed: ['claim-witness-complete'] },
      { kind: 'requirePortableAvailability', allowed: ['externally-retained'] },
    ] },
  ] }, deps,
] }
export const POLICY_BFT_COMMITTEE_ATTESTED: ClosedAcceptancePolicy = { kind: 'allOf', policies: [
  ordered, { kind: 'requireComputation', allowed: ['committee-attested', 'local-replay', 'validity-proven'],
    allowedSoundness: ['transparent-pq-128'], minCommitteeFraction: [2n, 3n] }, portable, deps,
] }
export const POLICY_FOREIGN_EXPORT: ClosedAcceptancePolicy = { kind: 'allOf', policies: [
  { kind: 'requireSubject', requireBindingSealed: true },
  { ...ordered, allowedFaultModels: ['tendermint-bft', 'raft-cft', 'external-notary'] }, independent, portable, deps,
] }
export const POLICY_PARANOID_REPLAY: AcceptancePolicy = { kind: 'allOf', policies: [
  { kind: 'requireComputation', allowed: ['local-replay'], requireGenesisReplay: true },
  { kind: 'requireAvailability', allowed: ['history-complete'] }, deps,
] }
export const POLICY_SETTLED_EFFECT: AcceptancePolicy = { kind: 'allOf', policies: [
  { ...ordered, allowedFaultModels: ['tendermint-bft', 'raft-cft', 'external-notary', 'single-sequencer'], requireProtectCertifiedPrefix: false },
  { kind: 'requireComputation', allowed: ['local-replay', 'checkpoint-trusted', 'validity-proven'] },
  continuation, deps,
] }

function freezePolicy(value: object): void {
  for (const child of Object.values(value)) {
    if (child && typeof child === 'object' && !Object.isFrozen(child)) freezePolicy(child)
  }
  Object.freeze(value)
}
for (const preset of [POLICY_DRAFT_LOCAL, POLICY_COLLAB_CONVERGED, POLICY_BFT_CHECKPOINT_TRUSTED,
  POLICY_BFT_PREFIX, POLICY_BFT_COMMITTEE_ATTESTED, POLICY_FOREIGN_EXPORT, POLICY_PARANOID_REPLAY, POLICY_SETTLED_EFFECT]) {
  freezePolicy(preset)
}

export function decodeSettlementQC(raw: Uint8Array): SettlementQC {
  const r = asRecord(decodeLedgerCbor(raw))
  const kind = expectTag(r.qcKind, 'text').value
  if (Object.keys(r).length !== 5 || expectTag(r.format, 'text').value !== 'chronolog-settlement-qc/v1' ||
    (kind !== 'commit' && kind !== 'readiness' && kind !== 'execution')) throw new TypeError('invalid QC')
  return {
    format: 'chronolog-settlement-qc/v1', qcKind: kind,
    committeeConfigHash: fixedBytes(expectTag(r.committeeConfigHash, 'bytes').value),
    signerBitmap: expectTag(r.signerBitmap, 'bytes').value,
    signatures: expectTag(r.signatures, 'array').items.map(x => expectTag(x, 'bytes').value),
  }
}

export function verifyInputQC(f: SettlementBatchInput, raw: Uint8Array, committee: CommitteeConfig, verifySignature?: SignatureVerifier): QCResult {
  const { logId, domainId, contractHash, epoch, height, statementHash, predecessorHash } = f
  const context = { logId, domainId, contractHash, epoch, height }
  return verifySettlementQC({
    ...context, statementHash, predecessorHash, committeeConfigHash: committeeConfigHash(committee),
    inputFrontierHash: inputFrontierHash(f),
  }, decodeSettlementQC(raw), committee, { ...context, verifySignature })
}

export interface ReplayResult {
  executionFrontier: ExecutionFrontier
  computation: 'local-replay'
  genesisRoot: Bytes32
}
interface SourceVerifier {
  /** Pinned by the verifier, never obtained from the supplied bundle. */
  committee: CommitteeConfig
  contractHash: Bytes32
  epoch: bigint
  programHash: Bytes32
  configHash: Bytes32
  genesisRoot?: Bytes32
  verifySignature?: SignatureVerifier
  /** Run an independent, QC-checked replay from the pinned genesis. */
  replay?: (bundle: ClaimBundle) => ReplayResult | null
  /** Verify against independently pinned backend, pre-state and fuel limits. */
  verifyValidityProof?: (bundle: ClaimBundle, receipt: ProofReceipt) => Failure | {
    ok: true; fact: Extract<ComputationFact, { kind: 'validity-proven' }>
  }
  /** A proof does not establish retention. Verify the separate DA evidence. */
  verifyRetention?: (bundle: ClaimBundle) => Extract<AvailabilityClaim, { kind: 'externally-retained' }> | null
  verifyAncestry?: (bundle: ClaimBundle) => boolean
  verifiedDependencies?: ClosedVerifiedClaim['verifiedDependencies']
  /** Optional additional checks on a source-specific export record. */
  checkRecord?: (record: CborVal, obj: CertifiedExport) => boolean
}
export type ExportEnvironment = SourceVerifier & {
  targetLogId: Bytes32
  targetDomainId: string
} & (
  | { closedEnvironment: true; policyContext: ClosedPolicyContext }
  | { closedEnvironment: false; policyContext: LocalPolicyContext; observations?: LocalObservations;
      localDependencies?: VerifiedClaim['verifiedDependencies'] }
)
export type ExportResult = Failure | { ok: true; claim: Claim; computation: ComputationFact['kind']; record: CborVal }

function proofRecord(obj: CertifiedExport, ef: ExecutionFrontier, env: SourceVerifier): Failure | { ok: true; value: CborVal } {
  const { domainHeader: h, ledgerTopicState: s, stateProof, topicProof } = obj.opening
  const { core } = obj
  if (!equalBytes(domainStateRoot(h), ef.domainStateRoot) || !equalBytes(h.logId, core.sourceLogId) ||
      h.domainId !== core.sourceDomainId) return fail('export:bad_opening_chain')
  if (topicProof.kind !== 'inclusion' || stateProof.kind !== 'inclusion') return fail('export:wrong_proof_kind')
  if (!verifyProllyProof(h.topicsRoot, topicProof, { expectedDomain: 'domain/topics/v1', expectedKey: utf8(core.sourceTopic) }))
    return fail('export:bad_prolly_proof')
  if (!equalBytes(topicProof.valueBytes!, encodeLedgerCbor(bytes(ledgerTopicDigest(s))))) return fail('export:bad_opening_chain')
  const root = core.sourceTable === 'objects' ? s[0] : s[6]
  if (!root || !verifyProllyProof(root, stateProof, { expectedDomain: 'ledger/' + core.sourceTable + '/v1', expectedKey: core.stateKey }))
    return fail('export:bad_prolly_proof')
  const value = decodeLedgerCbor(stateProof.valueBytes!)
  const r = asRecord(value)
  const field = (k: string) => expectTag(r[k], 'bytes').value
  let bound: Uint8Array
  if (core.sourceTable === 'outbox') {
    decodeOutboxRecord(value)
    const payload = field('payload')
    if (!equalBytes(field('logId'), core.sourceLogId) || !equalBytes(field('effectId'), core.stateKey) ||
      !equalBytes(effectId(field('txId'), 0), core.stateKey) || !equalBytes(effectPayloadDigest(payload), field('payloadDigest')) ||
      expectTag(r.domainId, 'text').value !== core.sourceDomainId ||
      expectTag(r.batchIndex, 'uint').value > 0xffffffffn || r.settledHeight?.tag !== 'uint' || r.effectiveTimeMs?.tag !== 'uint')
      return fail('export:core_binding_mismatch')
    const kind = expectTag(r.effectKind, 'text').value
    if (kind.replace('.', '-') !== core.claimType) return fail('export:core_binding_mismatch')
    const fields = asRecord(decodeLedgerCbor(payload))
    if (fields.exportId) bound = expectTag(fields.exportId, 'bytes').value
    else {
      // The standard escrow effect implies a public, non-expiring, multi-use export.
      // Reconstruct that entire core so no audience or single-use bit can be substituted.
      if ((kind !== 'escrow.released' && kind !== 'escrow.refunded') || Object.keys(fields).length !== 5)
        return fail('export:core_binding_mismatch')
      for (const k of ['escrowObjectId', 'agreementDigest', 'beneficiary', 'resourceId', 'amount'])
        fixedBytes(expectTag(fields[k], 'bytes').value)
      bound = exportId({ ...core, documentDigest: null, documentRef: null, targetAudience: null,
        expiresAtMs: null, singleUse: false, payloadDigest: exportPayloadDigest(decodeLedgerCbor(payload)) })
    }
  } else {
    const object = decodeVersionedObject(value)
    if (!equalBytes(object.objectId, core.stateKey) || object.domainId !== core.sourceDomainId)
      return fail('export:core_binding_mismatch')
    const datum = asRecord(decodeLedgerCbor(field('datum')))
    if (!datum.exportId) return fail('export:core_binding_mismatch')
    bound = expectTag(datum.exportId, 'bytes').value
  }
  if (!equalBytes(bound, obj.exportId) || (env.checkRecord && !env.checkRecord(value, obj))) return fail('export:core_binding_mismatch')
  return { ok: true, value }
}

function explicitlyAttested(p: AcceptancePolicy): boolean {
  if (p.kind === 'requireComputation') return p.allowed.includes('committee-attested')
  if (p.kind === 'allOf') return p.policies.some(explicitlyAttested)
  if (p.kind === 'anyOf') return p.policies.length > 0 && p.policies.every(explicitlyAttested)
  return false
}

export function verifyCertifiedExport(obj: CertifiedExport, policy: AcceptancePolicy, env: ExportEnvironment): ExportResult {
  let code = 'export:invalid_core_hash'
  try {
    const { core, claimBundle: b } = obj
    if (core.format !== 'chronolog-certified-export/v1' || !['outbox', 'objects'].includes(core.sourceTable) ||
        !equalBytes(exportId(core), obj.exportId)) return fail(code)
    fixedBytes(core.sourceLogId); fixedBytes(core.payloadDigest)
    if (core.documentDigest !== null) fixedBytes(core.documentDigest)
    if (core.documentRef !== null) {
      if (core.documentRef[0] !== 'cas' || core.documentRef.length !== 2) return fail(code)
      fixedBytes(core.documentRef[1])
    }
    code = 'export:invalid_payload_hash'
    if (obj.payload !== null && !equalBytes(exportPayloadDigest(decodeLedgerCbor(obj.payload, 16384)), core.payloadDigest)) return fail(code)
    const audience = core.targetAudience
    if (audience && ((audience.targetLogId !== null && !equalBytes(audience.targetLogId, env.targetLogId)) ||
        (audience.targetDomainId !== null && audience.targetDomainId !== env.targetDomainId))) return fail('export:audience_mismatch')
    const now = env.closedEnvironment ? env.policyContext.committedTimeMs : env.policyContext.verifierClockMs
    if (core.expiresAtMs !== null && now >= checkedUint(core.expiresAtMs)) return fail('export:expired')

    code = 'export:unauthenticated_execution_root'
    const cf = b.artifacts.certifiedFrontier, e = b.execution, f = b.coverage, x = cf.execution
    if (!e || !x || f.kind !== 'settlement-batch' || !same(x.executedInputFrontier, f) ||
        !same(x.executionFrontier, e) || !equalBytes(e.inputFrontierHash, inputFrontierHash(f))) return fail(code)
    if (!env.replay && x.executionCert.kind !== 'committee-exec-cert' && x.executionCert.kind !== 'validity-proof')
      return fail(code)
    const anchor = [...env.policyContext.trustAnchors.recognizedLogs.values()].find(a => equalBytes(a.logId, core.sourceLogId))
    const s = b.subject, ref = s.stateOrValueRef
    if (!anchor || !equalBytes(core.sourceLogId, f.logId) || f.domainId !== core.sourceDomainId ||
        !equalBytes(f.contractHash, env.contractHash) || f.epoch !== env.epoch || f.orderingMode !== 'settled-sequence' ||
        !equalBytes(s.programHash, env.programHash) || !equalBytes(s.configHash, env.configHash) ||
        (anchor.pinnedAuthorityRoot && !equalBytes(anchor.pinnedAuthorityRoot, s.authorityRoot)) ||
        (anchor.pinnedCommitteeKeys && !same(anchor.pinnedCommitteeKeys, env.committee.members.map(m => m.pubKey))) ||
        ref.kind !== 'certified-export' || !equalBytes(ref.exportId, obj.exportId) ||
        !equalBytes(ref.claimedOutputDigest, core.payloadDigest)) return fail('export:invalid_claim_bundle')
    if (x.executedInputCert.kind !== 'committee-quorum' || cf.inputCert.kind !== 'committee-quorum') return fail('export:invalid_claim_bundle')
    const commit = verifyInputQC(f, x.executedInputCert.quorumCertCbor, env.committee, env.verifySignature)
    if (!commit.ok) return fail('export:invalid_claim_bundle')
    const tip = cf.inputFrontier
    if (tip.kind !== 'settlement-batch' || !equalBytes(tip.logId, f.logId) || tip.domainId !== f.domainId ||
        !equalBytes(tip.contractHash, f.contractHash) || tip.epoch !== f.epoch ||
        !verifyInputQC(tip, cf.inputCert.quorumCertCbor, env.committee, env.verifySignature).ok) return fail('export:invalid_claim_bundle')
    if (!same(tip, f) && (tip.height <= f.height || !x.tipAncestry ||
      !equalBytes(x.tipAncestry.fromInputFrontierHash, inputFrontierHash(f)) ||
      !equalBytes(x.tipAncestry.toInputFrontierHash, inputFrontierHash(tip)) || !env.verifyAncestry?.(b))) return fail('export:invalid_claim_bundle')

    const binding = computationBinding(b)
    let fact: ComputationFact
    let validity: Extract<ComputationFact, { kind: 'validity-proven' }> | undefined
    const cert = x.executionCert
    if (cert.kind === 'validity-proof') {
      const receipt = b.artifacts.proofReceipts?.find(r => r.backendId === cert.backendId &&
        equalBytes(r.relationId, cert.relationId) && equalBytes(r.receiptCbor, cert.receiptCbor))
      if (!receipt || !env.verifyValidityProof) return fail(code)
      const verified = env.verifyValidityProof(b, receipt)
      if (!verified.ok) return verified
      validity = verified.fact
      if (!same(validity.binding, binding)) return fail('CORROBORATION_BINDING_MISMATCH')
      if (validity.backendId !== cert.backendId || !equalBytes(validity.relationId, cert.relationId) ||
          !equalBytes(validity.verifierDigest, cert.verifierDigest) || !equalBytes(validity.imageDigest, cert.imageDigest) ||
          !equalBytes(validity.publicJournalDigest, receipt.publicJournalDigest) ||
          !equalBytes(validity.receiptDigest, receipt.receiptDigest) ||
          !matchesComputation({ kind: 'requireComputation', allowed: ['validity-proven'] }, validity, env.policyContext))
        return fail(code)
    }
    const replay = env.replay?.(b)
    if (replay) {
      if (!env.genesisRoot || !equalBytes(replay.genesisRoot, env.genesisRoot) || replay.computation !== 'local-replay' ||
          !same(replay.executionFrontier, e)) return fail(code)
      fact = { kind: 'local-replay', binding, replayBasis: 'genesis', runtimeProfile: 'wasm-pure', fuelConsumed: e.statementFuelUsed }
    } else if (validity) {
      fact = validity
    } else {
      if (cert.kind !== 'committee-exec-cert' || cert.atInputHeight !== f.height || !explicitlyAttested(policy)) return fail(code)
      const { logId, domainId, contractHash, epoch } = f
      const config = committeeConfigHash(env.committee)
      const q = verifySettlementQC({
        logId, domainId, contractHash, epoch, committeeConfigHash: config, atInputHeight: f.height,
        signedAtHeight: cert.signedAtHeight, executedInputFrontierHash: e.inputFrontierHash,
        executionFrontierHash: executionFrontierHash(e), domainStateRoot: e.domainStateRoot,
      }, decodeSettlementQC(cert.quorumCertCbor), env.committee, {
        logId, domainId, contractHash, epoch, height: f.height, verifySignature: env.verifySignature,
      })
      if (!q.ok) return fail(code)
      fact = { kind: 'committee-attested', binding, committeeId: config, attestedWeight: q.signedWeight,
        totalWeight: q.totalWeight, signedAtHeight: cert.signedAtHeight, statementHash: f.statementHash }
    }
    code = 'export:bad_opening_chain'
    const proof = proofRecord(obj, e, env)
    if (!proof.ok) return proof
    code = 'export:invalid_claim_bundle'
    const witness = { kind: 'claim-witness-complete' as const, witnessDigest: sha256(encoded(obj.opening)) }
    const retention = env.verifyRetention?.(b)
    const portableAvailabilityFacts = new Set([witness, ...(retention ? [retention] : [])])
    const closed: ClosedVerifiedClaim = {
      bundle: b, bundleDigest: sha256(encodeLedgerCbor(encodeClaimBundle(b))), inputFrontierHash: binding.inputFrontierHash,
      executionFrontierHash: binding.executionFrontierHash, verifiedComputation: fact,
      computationFacts: new Set(validity ? [fact, validity] : [fact]),
      contradicted: null, verifiedDisclosure: { kind: 'public' }, portableAvailabilityFacts,
      verifiedDependencies: env.verifiedDependencies ?? new Map(),
      verifiedOrdering: {
        mode: f.orderingMode, contractHash: f.contractHash, epoch: f.epoch, height: f.height, statementHash: f.statementHash,
        authorityHeight: f.authorityLink.authorityHeight, authorityRoot: f.authorityLink.authorityRoot,
        recoveryFence: 0n, protectCertifiedPrefix: true, closedEnvironment: f.closedEnvironment,
        stability: f.closedEnvironment ? 'prefix' : 'membership', halted: false,
        faultModel: { kind: 'tendermint-bft', quorumWeight: commit.signedWeight, totalWeight: commit.totalWeight },
      },
    }
    if (integrity(closed, env.policyContext, true)) return fail(code)
    let claim: Claim, verdict: PolicyVerdict
    if (env.closedEnvironment) {
      claim = closed
      verdict = evaluateClosedAdmissionPolicy(policy as ClosedAcceptancePolicy, closed, env.policyContext)
    } else {
      const { portableAvailabilityFacts, verifiedDependencies, ...common } = closed
      const observations: LocalObservations = env.observations ?? {
        availabilityFacts: portableAvailabilityFacts, availabilityDiagnostic: { kind: 'complete' }, localTrackerHalt: null,
        freshness: { freshnessSource: 'local-verification-only', verifiedAtClockMs: now, frontierObservedAtMs: null,
          observedFrontierHash: null, observedHeight: null },
      }
      claim = localHandle({ ...common, verifiedDependencies: env.localDependencies ?? new Map(), localObservations: observations })
      verdict = evaluateLocalAcceptancePolicy(policy, claim, env.policyContext)
    }
    if (verdict.status !== 'accepted') return fail('export:policy_rejected')
    return { ok: true, claim, computation: fact.kind, record: proof.value }
  } catch (error) {
    if (error instanceof FoldInterruptedError || error instanceof HostFaultError) throw error
    if (error instanceof TypeError || error instanceof RangeError) return fail(code)
    throw error
  }
}

export function encodeClaimBundle(b: ClaimBundle, depth = 0): CborVal {
  if (depth > 32) throw new RangeError('claim depth')
  const { execution, artifacts, ...fields } = b
  const { dependencyBundles, certifiedFrontier: cf, ...other } = artifacts
  const { execution: executed, ...tip } = cf
  const entries = (obj: object) => Object.fromEntries(Object.entries(obj).map(([k, v]) => [k, toCbor(v)]))
  return record({
    ...entries(fields), ...(execution && { execution: encodeExecutionFrontier(execution) }),
    artifacts: record({
      ...entries(other),
      ...(dependencyBundles && { dependencyBundles: array(dependencyBundles.map(d => encodeClaimBundle(d, depth + 1))) }),
      certifiedFrontier: record({ ...entries(tip), ...(executed && {
        execution: record({ ...entries(executed), executionFrontier: encodeExecutionFrontier(executed.executionFrontier) }),
      }) }),
    }),
  })
}

import { claimSnapshot, localHandle } from './local-claim.js'
export { isVerifiedClaim } from './local-claim.js'
import {
  array, asRecord, bytes, decodeLedgerCbor, encodeLedgerCbor, expectTag, record, toCbor, type CborVal,
} from './cbor.js'
import {
  compareBytes, equalBytes, fixedBytes, fromHex, principalId, sha256, toHex, utf8,
} from './ids.js'
import { decodeVersionedObject } from './transition.js'
import { checkedUint, U64_MAX } from './u256.js'
import { finalityCertificateRef, verifyProllyProof } from '@chronolog/peer-session'
import { finalCutOf, type FinalCut, type VerifiedFinalCuts } from './final-cut.js'
import {
  committeeConfigHash, MAX_COMMITTEE, executionAttestationPreimage, executionFrontierHash,
  exportId, exportPayloadDigest, HostFaultError, inputFrontierHash,
  settlementCommitPreimage, encodeExecutionFrontier,
  type AcceptancePolicy, type AvailabilityClaim, type Bytes32, type CertifiedExport, type ClaimBundle,
  type ClosedAcceptancePolicy, type ClosedPolicyContext, type ClosedVerifiedClaim, type CommitteeConfig,
  type ComputationBinding, type ComputationFact, type ExecutionFrontier, type LocalObservations,
  type LocalPolicyContext, type PolicyContext, type PolicyVerdict, type ProofReceipt, type FinalCutInput,
  type SettlementQC, type SettlementSignable, type SignatureVerifier, type VerifiedClaim,
} from './types.js'

// ML-DSA-65 is Chronolog's zero-import wasm module (@chronolog/protocol mldsa65.wasm), the same
// verifier every Chronolog runtime uses. workerd and other runtimes without run-time wasm compilation
// call installMLDSA65Module with the compiled module before the first verification.
import { verifyMLDSA65Sync as chronologVerifyMLDSA65Sync } from '@chronolog/peer-session/kernel'
export { installMLDSA65Module, mldsa65PublicKeyFromSeedSync, signMLDSA65Sync } from '@chronolog/peer-session'
/** ML-DSA-65.Verify (FIPS 204) with Chronolog's `chronolog/ML-DSA-65/v1` context, via the wasm module. */
export const verifyMLDSA65Sync: SignatureVerifier = (pk, message, sig) => chronologVerifyMLDSA65Sync(pk, message, sig)

export interface QCContext {
  logId: Bytes32
  domainId: string
  contractHash: Bytes32
  /** The final cut a commit QC certifies, or the executed cut an execution QC attests. */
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
  const exec = 'executedThroughMs' in s
  if ('signerBitmap' in s || qc.qcKind !== (exec ? 'execution' : 'commit')
    || !equalBytes(s.logId, ctx.logId) || s.domainId !== ctx.domainId
    || !equalBytes(s.contractHash, ctx.contractHash)
    || (exec ? s.executedThroughMs : s.finalThroughMs) !== ctx.throughMs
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
    preimage = exec ? executionAttestationPreimage(s) : settlementCommitPreimage(s)
  } catch { return fail('qc:context_mismatch') }
  const verify = ctx.verifySignature ?? verifyMLDSA65Sync
  for (const [k, i] of indices.entries()) {
    if (!verify(members[i]!.pubKey, preimage, qc.signatures[k]!)) return fail('qc:invalid_signature')
  }
  return { ok: true, signedWeight, totalWeight, indices }
}

/** A certificate of the members `sign` answers for, one ML-DSA-65 signature per bit of the bitmap over `committee.members`. */
export function settlementQC(committee: CommitteeConfig, qcKind: SettlementQC['qcKind'],
    sign: (member: CommitteeConfig['members'][number]) => Uint8Array | undefined): SettlementQC {
  fits(committee.members)
  const signerBitmap = new Uint8Array(Math.ceil(committee.members.length / 8)), signatures: Uint8Array[] = []
  committee.members.forEach((m, i) => {
    const signature = sign(m)
    if (!signature) return
    signerBitmap[i >> 3]! |= 1 << (i & 7)
    signatures.push(fixedBytes(signature, 3309))
  })
  return { format: 'chronolog-settlement-qc/v1', qcKind, committeeConfigHash: committeeConfigHash(committee), signerBitmap, signatures }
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

type Claim = ClosedVerifiedClaim | VerifiedClaim
const encoded = (v: unknown) => encodeLedgerCbor(toCbor(v))
const same = (a: unknown, b: unknown) => equalBytes(encoded(a), encoded(b))

export function computationBinding(b: ClaimBundle): ComputationBinding {
  if (!b.execution) throw new TypeError('claim:execution_unverified')
  const { logId, domainId, contractHash, programHash, configHash, stateOrValueRef } = b.subject
  return {
    logId, domainId, contractHash, programHash, configHash,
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
  if (s.authorityCutMs !== f.authorityLink.authorityCutMs || !equalBytes(s.authorityRoot, f.authorityLink.authorityRoot))
    return 'AUTHORITY_CUT_MISMATCH'
  let cut: FinalCut | null = null
  if (f.kind === 'final-cut') {
    try { cut = finalCutOf(f) } catch { return 'ORDERING_MISMATCH' }
  }
  if (f.orderingMode !== o.mode ||
      (f.kind === 'final-cut' && !same(s.contractHash, f.contractHash))) return 'ORDERING_MISMATCH'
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
  if (f.closedEnvironment !== o.closedEnvironment || o.authorityCutMs !== s.authorityCutMs ||
      !equalBytes(o.authorityRoot, s.authorityRoot) || !same(o.contractHash, s.contractHash) ||
      (cut && (o.throughMs !== cut.finalThroughMs || !same(o.statementHash, cut.statementHash))))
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
      ('committedTimeMs' in ctx ? ctx.committedTimeMs : ctx.verifierClockMs) >= fact.challengeWindowEndsMs)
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
    const halted = o.halted || observations?.localHalt != null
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
        if (p.minAnchorQuorum !== undefined && (o.faultModel.kind !== 'anchor-quorum' ||
            o.faultModel.quorumWeight < p.minAnchorQuorum)) return reject('FAULT_MODEL_MISMATCH')
        if (p.requireClosedEnvironment && !o.closedEnvironment) return reject('OPEN_ENVIRONMENT')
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
        if (p.maxCutLagMs !== undefined && f.observedThroughMs !== null && o.throughMs !== null &&
            f.observedThroughMs - o.throughMs > p.maxCutLagMs) return wait('CUT_LAG_EXCEEDED')
        const barrier = (ctx as LocalPolicyContext).activeReadBarrier
        if (p.requireReadBarrier && (!barrier || !f.readBarrier || f.readBarrier.kind !== barrier.kind ||
            !equalBytes(f.readBarrier.barrierId, barrier.barrierId) || f.readBarrier.satisfiedAtMs < barrier.issuedAtMs ||
            (barrier.minRequiredThroughMs !== undefined && (o.throughMs === null || o.throughMs < barrier.minRequiredThroughMs)))) return wait('READ_BARRIER_STALE')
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

const ordered: ClosedAcceptancePolicy = { kind: 'requireOrdering',
  allowedFaultModels: ['anchor-quorum', 'bft-qc'], minStability: 'prefix', requireClosedEnvironment: true }
const deps: ClosedAcceptancePolicy = { kind: 'requireDependenciesSatisfy', target: { kind: 'self', maxDepth: 8 } }
const portable: ClosedAcceptancePolicy = { kind: 'requirePortableAvailability', allowed: ['claim-witness-complete', 'externally-retained'] }
const independent: ClosedAcceptancePolicy = { kind: 'requireComputation', allowed: ['local-replay', 'validity-proven'], allowedSoundness: ['transparent-pq-128'] }
const continuation: AcceptancePolicy = { kind: 'requireAvailability', allowed: ['history-complete', 'continuation-complete'] }
const draftComputation: ClosedAcceptancePolicy = { kind: 'requireComputation', allowed: ['local-replay', 'checkpoint-trusted'] }
export const POLICY_DRAFT_LOCAL: AcceptancePolicy = { kind: 'allOf', policies: [
  draftComputation, { kind: 'requireAvailability', allowed: ['history-complete', 'continuation-complete', 'claim-witness-complete'] },
] }
export const POLICY_COLLAB_CONVERGED: AcceptancePolicy = { kind: 'allOf', policies: [draftComputation, continuation, deps] }
export const POLICY_FINAL_CHECKPOINT_TRUSTED: AcceptancePolicy = { kind: 'allOf', policies: [
  ordered, { kind: 'requireComputation', allowed: ['local-replay', 'validity-proven', 'checkpoint-trusted'],
    allowedSoundness: ['transparent-pq-128'] }, continuation, deps,
] }
export const POLICY_FINAL_PREFIX: ClosedAcceptancePolicy = { kind: 'allOf', policies: [
  ordered, { kind: 'anyOf', policies: [
    { kind: 'requireComputation', allowed: ['local-replay'] },
    { kind: 'allOf', policies: [
      { kind: 'requireComputation', allowed: ['validity-proven'], allowedSoundness: ['transparent-pq-128'] },
      { kind: 'requirePortableAvailability', allowed: ['claim-witness-complete'] },
      { kind: 'requirePortableAvailability', allowed: ['externally-retained'] },
    ] },
  ] }, deps,
] }
export const POLICY_COMMITTEE_ATTESTED: ClosedAcceptancePolicy = { kind: 'allOf', policies: [
  ordered, { kind: 'requireComputation', allowed: ['committee-attested', 'local-replay', 'validity-proven'],
    allowedSoundness: ['transparent-pq-128'], minCommitteeFraction: [2n, 3n] }, portable, deps,
] }
export const POLICY_FOREIGN_EXPORT: ClosedAcceptancePolicy = { kind: 'allOf', policies: [
  { kind: 'requireSubject', requireBindingSealed: true },
  ordered, independent, portable, deps,
] }
export const POLICY_PARANOID_REPLAY: AcceptancePolicy = { kind: 'allOf', policies: [
  { kind: 'requireComputation', allowed: ['local-replay'], requireGenesisReplay: true },
  { kind: 'requireAvailability', allowed: ['history-complete'] }, deps,
] }
export const POLICY_SETTLED_EFFECT: AcceptancePolicy = { kind: 'allOf', policies: [
  ordered,
  { kind: 'requireComputation', allowed: ['local-replay', 'checkpoint-trusted', 'validity-proven'] },
  continuation, deps,
] }

function freezePolicy(value: object): void {
  for (const child of Object.values(value)) {
    if (child && typeof child === 'object' && !Object.isFrozen(child)) freezePolicy(child)
  }
  Object.freeze(value)
}
for (const preset of [POLICY_DRAFT_LOCAL, POLICY_COLLAB_CONVERGED, POLICY_FINAL_CHECKPOINT_TRUSTED,
  POLICY_FINAL_PREFIX, POLICY_COMMITTEE_ATTESTED, POLICY_FOREIGN_EXPORT, POLICY_PARANOID_REPLAY, POLICY_SETTLED_EFFECT]) {
  freezePolicy(preset)
}

export function decodeSettlementQC(raw: Uint8Array): SettlementQC {
  const r = asRecord(decodeLedgerCbor(raw))
  const kind = expectTag(r.qcKind, 'text').value
  if (Object.keys(r).length !== 5 || expectTag(r.format, 'text').value !== 'chronolog-settlement-qc/v1' ||
    (kind !== 'commit' && kind !== 'execution')) throw new TypeError('invalid QC')
  return {
    format: 'chronolog-settlement-qc/v1', qcKind: kind,
    committeeConfigHash: fixedBytes(expectTag(r.committeeConfigHash, 'bytes').value),
    signerBitmap: expectTag(r.signerBitmap, 'bytes').value,
    signatures: expectTag(r.signatures, 'array').items.map(x => expectTag(x, 'bytes').value),
  }
}

/**
 * A commit QC over a final cut: the signable's cut, statement hash and predecessor are the
 * certificate's (`finalCutOf`). A bft-qc domain has a contract; an input without one has nothing to sign.
 */
export function verifyInputQC(f: FinalCutInput, raw: Uint8Array, committee: CommitteeConfig, verifySignature?: SignatureVerifier): QCResult {
  const { logId, domainId, contractHash } = f
  let cut: FinalCut
  try { cut = finalCutOf(f) } catch { return fail('qc:context_mismatch') }
  if (contractHash === null) return fail('qc:context_mismatch')
  return verifySettlementQC({
    logId, domainId, contractHash, finalThroughMs: cut.finalThroughMs, statementHash: cut.statementHash,
    predecessorHash: cut.predecessorHash, committeeConfigHash: committeeConfigHash(committee),
    inputFrontierHash: inputFrontierHash(f),
  }, decodeSettlementQC(raw), committee, { logId, domainId, contractHash, throughMs: cut.finalThroughMs, verifySignature })
}

export interface ReplayResult {
  executionFrontier: ExecutionFrontier
  computation: 'local-replay'
  genesisRoot: Bytes32
}
interface SourceVerifier {
  /** Pinned by the verifier, never obtained from the supplied bundle. */
  committee: CommitteeConfig
  /**
   * The bundle's finality certificates as Chronolog's verifier accepted them (`verifyFinalCuts`,
   * async over the CAS holding them). A final-cut input whose certificate is missing here, or names
   * another log, domain or authority cut, is refused.
   */
  finalCuts: VerifiedFinalCuts
  contractHash: Bytes32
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
  const { stateProof, checkpointHeader } = obj.opening
  const { core } = obj
  const root = toHex(fixedBytes(ef.domainStateRoot))
  if (checkpointHeader !== undefined && !checkpointNamesTables(checkpointHeader, core.sourceTopic, 'cas:sha256-' + root))
    return fail('export:bad_opening_chain')
  if (stateProof.kind !== 'inclusion') return fail('export:wrong_proof_kind')
  const verdict = verifyProllyProof(root, stateProof, { expectedKey: utf8('objects/' + toHex(core.stateKey)),
    expectedKeyMode: 'order-keyed', expectedDomain: TABLES_DOMAIN })
  if (!verdict.valid) return fail('export:bad_prolly_proof')
  const value = decodeLedgerCbor(fromHex(new TextDecoder('utf-8', { fatal: true }).decode(stateProof.value)))
  const r = asRecord(value)
  const field = (k: string) => expectTag(r[k], 'bytes').value
  let bound: Uint8Array
  {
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

/** Chronolog's verifier accepted `f`'s certificate, for `f`'s log, domain, time and authority cut. */
function verifiedCut(f: FinalCutInput, verified: VerifiedFinalCuts): boolean {
  const v = verified.get(finalityCertificateRef(f.certificate))
  if (!v || !equalBytes(v.logId, f.logId) || v.domainId !== f.domainId || finalCutOf(f).finalThroughMs !== v.throughMs) return false
  // The authority domain's own cut is its authority cut
  const authorityCut = v.authorityCutMs ?? (v.verdict.cut.lane === 'authored-order' ? BigInt(v.verdict.cut.finalThroughMs) : null)
  return authorityCut === f.authorityLink.authorityCutMs
}

/** The ledger tables tree's prolly domain (order-keyed): `@chronolog-ledger/ledger-program` state.ts. */
const TABLES_DOMAIN = 'chronolog-ledger/tables/v1'

/** A Chronolog checkpoint header (JSON) whose `topic` state names `tablesRoot`. */
function checkpointNamesTables(header: string, topic: string, tablesRoot: string): boolean {
  try {
    const h = JSON.parse(header) as { state?: { topics?: unknown } }
    const topics = h.state?.topics
    return Array.isArray(topics) && topics.some(t => Array.isArray(t) && t[0] === topic &&
      (t[2] as { tables?: unknown } | null)?.tables === tablesRoot)
  } catch { return false }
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
    if (core.format !== 'chronolog-certified-export/v1' || core.sourceTable !== 'objects' ||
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
    if (!e || !x || f.kind !== 'final-cut' || !equalBytes(inputFrontierHash(x.executedInputFrontier), inputFrontierHash(f)) ||
        !same(x.executionFrontier, e) || !equalBytes(e.inputFrontierHash, inputFrontierHash(f))) return fail(code)
    if (!env.replay && x.executionCert.kind !== 'committee-exec-cert' && x.executionCert.kind !== 'validity-proof')
      return fail(code)
    const anchor = [...env.policyContext.trustAnchors.recognizedLogs.values()].find(a => equalBytes(a.logId, core.sourceLogId))
    const s = b.subject, ref = s.stateOrValueRef
    if (!anchor || !equalBytes(core.sourceLogId, f.logId) || f.domainId !== core.sourceDomainId ||
        !same(f.contractHash, env.contractHash) ||
        !equalBytes(s.programHash, env.programHash) || !equalBytes(s.configHash, env.configHash) ||
        (anchor.pinnedAuthorityRoot && !equalBytes(anchor.pinnedAuthorityRoot, s.authorityRoot)) ||
        (anchor.pinnedCommitteeKeys && !same(anchor.pinnedCommitteeKeys, env.committee.members.map(m => m.pubKey))) ||
        ref.kind !== 'certified-export' || !equalBytes(ref.exportId, obj.exportId) ||
        !equalBytes(ref.claimedOutputDigest, core.payloadDigest)) return fail('export:invalid_claim_bundle')
    if (x.executedInputCert.kind !== 'committee-quorum' || cf.inputCert.kind !== 'committee-quorum') return fail('export:invalid_claim_bundle')
    const cut = finalCutOf(f)
    if (!verifiedCut(f, env.finalCuts)) return fail('export:invalid_claim_bundle')
    const commit = verifyInputQC(f, x.executedInputCert.quorumCertCbor, env.committee, env.verifySignature)
    if (!commit.ok) return fail('export:invalid_claim_bundle')
    const tip = cf.inputFrontier
    if (tip.kind !== 'final-cut' || !equalBytes(tip.logId, f.logId) || tip.domainId !== f.domainId ||
        !same(tip.contractHash, f.contractHash) || !verifiedCut(tip, env.finalCuts) ||
        !verifyInputQC(tip, cf.inputCert.quorumCertCbor, env.committee, env.verifySignature).ok) return fail('export:invalid_claim_bundle')
    if (!equalBytes(inputFrontierHash(tip), inputFrontierHash(f)) && (finalCutOf(tip).finalThroughMs <= cut.finalThroughMs || !x.tipAncestry ||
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
      const { logId, domainId, contractHash } = f
      if (cert.kind !== 'committee-exec-cert' || contractHash === null || cert.executedThroughMs !== cut.finalThroughMs ||
          !explicitlyAttested(policy)) return fail(code)
      const config = committeeConfigHash(env.committee)
      const q = verifySettlementQC({
        logId, domainId, contractHash, committeeConfigHash: config, executedThroughMs: cert.executedThroughMs,
        executedInputFrontierHash: e.inputFrontierHash, executionFrontierHash: executionFrontierHash(e),
        domainStateRoot: e.domainStateRoot,
      }, decodeSettlementQC(cert.quorumCertCbor), env.committee, {
        logId, domainId, contractHash, throughMs: cut.finalThroughMs, verifySignature: env.verifySignature,
      })
      if (!q.ok) return fail(code)
      fact = { kind: 'committee-attested', binding, committeeId: config, attestedWeight: q.signedWeight,
        totalWeight: q.totalWeight, executedThroughMs: cert.executedThroughMs, statementHash: cut.statementHash }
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
        mode: f.orderingMode, contractHash: f.contractHash, throughMs: cut.finalThroughMs, statementHash: cut.statementHash,
        authorityCutMs: f.authorityLink.authorityCutMs, authorityRoot: f.authorityLink.authorityRoot,
        closedEnvironment: f.closedEnvironment,
        stability: f.closedEnvironment ? 'prefix' : 'membership', halted: false,
        faultModel: { kind: 'bft-qc', committeeConfigHash: committeeConfigHash(env.committee),
          quorumWeight: commit.signedWeight, totalWeight: commit.totalWeight },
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
        availabilityFacts: portableAvailabilityFacts, availabilityDiagnostic: { kind: 'complete' }, localHalt: null,
        freshness: { freshnessSource: 'local-verification-only', verifiedAtClockMs: now, frontierObservedAtMs: null,
          observedFrontierHash: null, observedThroughMs: null },
      }
      claim = localHandle({ ...common, verifiedDependencies: env.localDependencies ?? new Map(), localObservations: observations })
      verdict = evaluateLocalAcceptancePolicy(policy, claim, env.policyContext)
    }
    if (verdict.status !== 'accepted') return fail('export:policy_rejected')
    return { ok: true, claim, computation: fact.kind, record: proof.value }
  } catch (error) {
    if (error instanceof HostFaultError) throw error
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

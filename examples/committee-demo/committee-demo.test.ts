import { describe, expect, it, vi } from 'vitest'
import {
  committeeConfigHash, decodeLedgerCbor, decodeSettlementQC, encodeLedgerCbor, equalBytes,
  POLICY_COMMITTEE_ATTESTED, POLICY_FINAL_PREFIX, POLICY_DRAFT_LOCAL, POLICY_FOREIGN_EXPORT,
  settlementReadinessPreimage, toCbor, toHex, U64_MAX, verifyInputQC, verifySettlementQC,
  verifyMLDSA65Sync, anchorPolicyOfCommittee, type CommitteeConfig, type SettlementQC,
} from '@chronolog-ledger/core'
import { decodeEscrowDatum } from '@chronolog-ledger/crl-ref'
import {
  decodeSettlementCborFrame, encodeSettlementCborFrame, verifyCarolOffline, WeightedBftCommittee,
} from '@chronolog-ledger/runtime'
import { alice, bob, outputRef, sign, usd } from '../escrow-demo/escrow-demo.js'
import {
  asymmetric, equalWeights, optionalInterpreter, roster, runCommitteeDemo, startCommittee, vote,
} from './committee-demo.js'

const raw = (value: unknown) => encodeLedgerCbor(toCbor(value))
const unauthenticated = { ok: false, code: 'export:unauthenticated_execution_root' }

describe('fixed committee settlement', () => {
  it.each([4, 7, 13])('executes and independently verifies escrow with %i replicas', async n => {
    const wasm = await optionalInterpreter()
    const runProgram = wasm && vi.spyOn(wasm, 'runProgram')
    const run = runCommitteeDemo(equalWeights(n), wasm)
    const { coordinator, funded, paid, after, before, agreement, init, frames, sizes, pins, offline } = run
    if (runProgram) expect(runProgram.mock.calls.length).toBeGreaterThanOrEqual(2 * n)
    expect(before.evidenceForDomain('collab')?.verifiedOrdering).toMatchObject({
      mode: 'authored-crdt', stability: 'prefix', faultModel: { kind: 'anchor-quorum', policy: 'owners', quorumWeight: 2n, totalWeight: 2n },
    })
    expect(before.satisfiesDomain('collab', POLICY_DRAFT_LOCAL).status).toBe('accepted')
    expect(before.satisfiesDomain('escrow', POLICY_FINAL_PREFIX).status).toBe('accepted')
    expect(before.documentDigest('collab')).toEqual(agreement.core.documentDigest)
    expect(after.documentDigest('collab')).not.toEqual(agreement.core.documentDigest)
    expect(after.executionFrontier('escrow')).toEqual(funded.executionFrontier)
    const locked = after.ledgerState('escrow').read(outputRef(init), false)
    expect(decodeEscrowDatum(locked.datum).agreementDigest).toEqual(agreement.agreementDigest)
    expect(funded.inputFrontier).toMatchObject({ height: 1n, epoch: 1n, orderingMode: 'settled-sequence' })
    expect(paid.inputFrontier.predecessorHash).toEqual(funded.inputFrontier.statementHash)
    expect(paid.inputFrontier.height).toBe(2n)
    for (let i = 0; i < n; i++) {
      const view = coordinator.readView(i)
      expect(view.executionFrontier('escrow')).toEqual(paid.executionFrontier)
      expect(view.outbox('escrow')).toEqual([run.effect])
      const state = view.ledgerState('escrow')
      expect(() => state.read(outputRef(init), true)).toThrow('object:already_consumed')
      expect([...state.objects.values()]).toMatchObject([{ capability: null,
        ownership: { kind: 'ownedByPrincipal', principalId: bob },
        resources: [{ resourceId: usd, fungibleAmount: 100n }] }])
      expect(state.supply.get(toHex(usd))?.circulating).toBe(100n)
    }
    expect(run.witnesses).toHaveLength(2)
    expect(run.optionA).toBe('local-replay')
    expect(run.optionB).toBe('committee-attested')
    expect(verifyCarolOffline(run.replayExport, POLICY_FOREIGN_EXPORT, pins, offline))
      .toMatchObject({ ok: true, computation: 'local-replay' })
    expect(verifyCarolOffline(run.attestedExport, POLICY_FINAL_PREFIX, pins, run.light)).toEqual(unauthenticated)
    expect(verifyCarolOffline(run.attestedExport, POLICY_FOREIGN_EXPORT, pins, run.light)).toEqual(unauthenticated)
    expect(verifyCarolOffline(run.replayExport, POLICY_COMMITTEE_ATTESTED, pins, run.light)).toEqual(unauthenticated)

    const decoded = frames.map(decodeSettlementCborFrame)
    expect(decoded.map(f => f.kind)).toEqual(['commit-qc', 'commit-qc', 'execution-qc', 'certified-export', 'certified-export'])
    const k = Math.floor(2 * n / 3) + 1
    for (const [i, frame] of decoded.entries()) {
      expect(equalBytes(encodeSettlementCborFrame(frame), frames[i]!)).toBe(true)
      if (frame.kind === 'certified-export') continue
      expect(frame.signable).not.toHaveProperty('signerBitmap')
      expect(frame.qc.signatures).toHaveLength(k)
      expect(frame.qc.signerBitmap).toEqual(Uint8Array.from(n === 13 ? [255, 1] : [(1 << k) - 1]))
      expect(frame.qc.committeeConfigHash).toEqual(committeeConfigHash(pins.ledger.committee))
    }
    expect(sizes.commitQC).toBe(coordinator.history[0]!.commitQC.byteLength)
    expect(sizes.commitQC).toBeGreaterThan(3312 * k + Math.ceil(n / 8))
    expect(sizes.commitFrame).toBeGreaterThan(sizes.commitQC)
    expect(sizes.executionFrame).toBeGreaterThan(sizes.executionQC)
    expect(sizes.attestedExportFrame).toBeGreaterThan(sizes.replayExportFrame + sizes.executionQC)
    console.info('Settlement CBOR byte lengths', sizes)
  })

  it('settles with weight 5/7 despite a faulty minor validator and rejects nonzero padding', () => {
    const run = runCommitteeDemo(asymmetric)
    const { coordinator, pins, funded } = run
    const qc = decodeSettlementQC(coordinator.history[0]!.commitQC)
    expect(qc.signerBitmap).toEqual(Uint8Array.of(3))
    expect(qc.signatures).toHaveLength(2)
    const verify = (value: SettlementQC) => verifyInputQC(funded.inputFrontier, raw(value), pins.ledger.committee, verifyMLDSA65Sync)
    expect(verify(qc)).toMatchObject({ ok: true, signedWeight: 5n, totalWeight: 7n })
    expect(verify({ ...qc, signerBitmap: Uint8Array.of(0x13) })).toEqual({ ok: false, code: 'qc:nonzero_bitmap_padding' })
    expect(verify({ ...qc, signatures: qc.signatures.slice(1) })).toEqual({ ok: false, code: 'qc:sig_count_mismatch' })
    expect(verify({ ...qc, signatures: [...qc.signatures].reverse() })).toEqual({ ok: false, code: 'qc:invalid_signature' })
    expect(run.optionB).toBe('committee-attested')
    // The escrow domain declares this roster's QCs as its finality verifier: [4, 1, 1, 1], deciding at weight 5 of 7.
    expect(run.after.evidenceForDomain('escrow')?.verifiedOrdering.faultModel).toEqual({ kind: 'bft-qc',
      committeeConfigHash: committeeConfigHash(pins.ledger.committee), quorumWeight: 5n, totalWeight: 7n })
    // The same roster maps onto a weighted committee anchor policy, should a domain declare anchors instead.
    const policy = anchorPolicyOfCommittee(pins.ledger.committee)
    expect(policy).toMatchObject({ kind: 'committee', quorum: 5n })
    expect(policy.signers.map(m => m.weight).sort()).toEqual([1n, 1n, 1n, 4n])
  })

  it('does not count members, duplicate signatures, strangers, invalid votes or equivocations', () => {
    const { coordinator, pins } = startCommittee(asymmetric)
    const config = pins.ledger.committee, members = config.members
    const proposal = coordinator.propose([], 200n)
    const a = coordinator.commitVotes(proposal), b = coordinator.commitVotes(proposal)
    vote(a, config, [1, 2, 3])
    vote(b, config, [0])
    expect(a.signedWeight).toBe(3n)
    expect(b.signedWeight).toBe(4n)
    for (const votes of [a, b]) expect(() => votes.certificate()).toThrow('qc:insufficient_weight')
    expect(() => vote(b, config, [0])).toThrow('qc:duplicate_signer')
    expect(() => b.add(alice, new Uint8Array(3309))).toThrow('qc:non_member')
    expect(() => b.add(members[1]!.principalId, new Uint8Array(3309))).toThrow('qc:invalid_signature')
    expect(() => b.add(members[1]!.principalId, new Uint8Array(1))).toThrow('qc:invalid_sig_length')
    const other = coordinator.commitVotes(coordinator.propose([], 201n))
    expect(() => vote(other, config, [0])).toThrow('qc:equivocation')
    expect(coordinator.height).toBe(0n)
    vote(b, config, [1])
    vote(a, config, [0])
    expect(a.signable).toEqual(b.signable)
    expect(a.preimage).toEqual(b.preimage)
    expect(a.certificate().signerBitmap).toEqual(Uint8Array.of(15))
    expect(b.certificate().signerBitmap).toEqual(Uint8Array.of(3))
    coordinator.settle(proposal, b.certificate())
    expect(coordinator.height).toBe(1n)
    expect(() => coordinator.settle(proposal, a.certificate())).toThrow('STATEMENT_CHAIN_MISMATCH')
    expect(coordinator.propose([], 210n).batch.height).toBe(2n)
  })

  it('halts only after authenticating a conflicting certified prefix', () => {
    const { coordinator, pins, authorityQC, runtime } = startCommittee(equalWeights(4))
    const fork = new WeightedBftCommittee(pins, authorityQC, runtime)
    const decide = (c: WeightedBftCommittee, time: bigint) => {
      const proposal = c.propose([], time)
      const votes = c.commitVotes(proposal)
      vote(votes, pins.ledger.committee, [0, 1, 2])
      return { proposal, qc: votes.certificate() }
    }
    const first = decide(coordinator, 200n), other = decide(fork, 201n)
    coordinator.settle(first.proposal, first.qc)
    const corrupt = structuredClone(other.qc)
    corrupt.signatures[0]!.fill(0)
    expect(() => coordinator.settle(other.proposal, corrupt)).toThrow('qc:invalid_signature')
    expect(coordinator.propose([], 210n).batch.height).toBe(2n)
    expect(() => coordinator.settle(other.proposal, other.qc)).toThrow('ORDERING_HALTED')
    expect(() => coordinator.executionVotes()).toThrow('ORDERING_HALTED')
    expect(coordinator.height).toBe(1n)
  })

  it('validates sorted, unique, positive u64 weights and uses wide strict quorum arithmetic', () => {
    // Three equal weights summing to exactly U64_MAX, the largest total a weighted anchor policy allows.
    const third = U64_MAX / 3n
    const { pins, runtime, authorityQC, coordinator } = startCommittee([third, third, third])
    const config = pins.ledger.committee
    const construct = (committee: CommitteeConfig) => new WeightedBftCommittee({
      ...pins, ledger: { ...pins.ledger, committee },
    }, authorityQC, runtime)
    expect(() => construct(roster([U64_MAX, 1n]))).toThrow('qc:weight_overflow')
    for (const invalid of [roster([]), roster([0n]), roster([U64_MAX + 1n]),
      { members: [...config.members].reverse() }, { members: [config.members[0]!, config.members[0]!] },
      { members: [{ ...config.members[0]!, principalId: bob }] }])
      expect(() => construct(invalid)).toThrow('qc:invalid_config')
    const proposal = coordinator.propose([], 200n)
    const votes = coordinator.commitVotes(proposal)
    vote(votes, config, [2, 0])
    // Exactly two thirds is not more than two thirds.
    expect(votes.signedWeight * 3n).toBe(2n * U64_MAX)
    expect(() => votes.certificate()).toThrow('qc:insufficient_weight')
    vote(votes, config, [1])
    coordinator.settle(proposal, votes.certificate())
    expect(coordinator.height).toBe(1n)
  })
})

describe('dual quorum reconfiguration', () => {
  it('preserves the 4-member funded prefix on all seven successors and on independent recovery', () => {
    const successor = roster(equalWeights(7))
    const { coordinator, pins, frames, funded, paid, offline, replayExport, attestedExport, light } =
      runCommitteeDemo(equalWeights(4), undefined, successor)
    const frame = decodeSettlementCborFrame(frames[1]!)
    if (frame.kind !== 'readiness-qc') throw new Error('missing readiness')
    const s = frame.signable
    expect(s.transitionStatementHash).toEqual(funded.inputFrontier.statementHash)
    expect(s.successorCommitteeConfigHash).toEqual(committeeConfigHash(successor))
    expect(s.successorContractHash).toEqual(paid.inputFrontier.contractHash)
    expect(frame.qc.signatures).toHaveLength(5)
    expect(verifyMLDSA65Sync(successor.members[0]!.pubKey, settlementReadinessPreimage(s), frame.qc.signatures[0]!)).toBe(true)
    expect(paid.inputFrontier).toMatchObject({ height: 2n, epoch: 2n, factCount: 2n,
      predecessorHash: funded.inputFrontier.statementHash })
    expect(() => coordinator.recoverReplica(0, coordinator.history.slice(0, 1))).toThrow('REPLICA_DIVERGENCE')
    coordinator.recoverReplica(0)
    coordinator.recoverReplica(6)
    for (let i = 0; i < 7; i++) expect(coordinator.readView(i).executionFrontier('escrow')).toEqual(paid.executionFrontier)
    expect(verifyCarolOffline(attestedExport, POLICY_COMMITTEE_ATTESTED, pins, light).ok).toBe(true)
    expect(verifyCarolOffline(attestedExport, POLICY_COMMITTEE_ATTESTED, pins, { verifySignature: verifyMLDSA65Sync }).ok).toBe(false)
    for (const drop of [true, false]) {
      const batches = structuredClone(offline.replayBatches)
      if (drop) delete batches[0]!.rollover
      else batches[0]!.rollover!.readinessQC.fill(0)
      expect(verifyCarolOffline(replayExport, POLICY_FINAL_PREFIX, pins, { ...offline, replayBatches: batches }).ok).toBe(false)
    }
  })

  it('fences competing successors and requires both quorums over the very same transition', () => {
    const { coordinator, pins } = startCommittee(equalWeights(4))
    const next = roster(equalWeights(7))
    const proposal = coordinator.propose([], 200n, next)
    const votes = coordinator.commitVotes(proposal)
    vote(votes, pins.ledger.committee, [0, 1, 2])
    const commit = votes.certificate()
    const invalid = structuredClone(commit)
    invalid.signatures[0]!.fill(0)
    expect(() => coordinator.readinessVotes(proposal, invalid)).toThrow('qc:invalid_signature')
    expect(() => coordinator.settle(proposal, commit)).toThrow('READINESS_QC_REQUIRED')
    expect(() => coordinator.commitVotes(coordinator.propose([], 200n, roster(equalWeights(13))))).toThrow('ROLLOVER_PENDING')
    expect(() => coordinator.settle(proposal, commit, commit)).toThrow('qc:context_mismatch')
    const ready = coordinator.readinessVotes(proposal, commit)
    vote(ready, next, [0, 1, 2, 3])
    expect(() => ready.certificate()).toThrow('qc:insufficient_weight')
    vote(ready, next, [4])
    const qc = ready.certificate()
    const s = ready.signable
    const wrong = settlementReadinessPreimage({ ...s, activationHeight: 3n })
    const wrongQC = { ...qc, signatures: next.members.slice(0, 5).map(m => sign(m.pubKey, wrong)) }
    expect(() => coordinator.settle(proposal, commit, wrongQC)).toThrow('qc:invalid_signature')
    expect(coordinator.active.epoch).toBe(1n)
    expect(coordinator.height).toBe(0n)
    coordinator.settle(proposal, commit, qc)
    expect(coordinator.active.epoch).toBe(2n)
    expect(coordinator.height).toBe(1n)
    expect(() => coordinator.commitVotes(proposal)).toThrow('STATEMENT_CONTEXT_MISMATCH')
    const batch = coordinator.propose([], 210n)
    expect(batch.batch.predecessorHash).toEqual(proposal.batch.statementHash)
    expect(() => coordinator.settle(batch, commit)).toThrow('qc:context_mismatch')
  })
})

describe('offline evidence and wire boundaries', () => {
  it('rejects a valid opening at a fake root, a genuine minority QC and malformed replay inputs', () => {
    const run = runCommitteeDemo(asymmetric)
    const { pins, offline, light, weak, forged, replayExport, attestedExport } = run
    const audit = (obj = replayExport, opts = offline) => verifyCarolOffline(obj, POLICY_FINAL_PREFIX, pins, opts)
    expect(audit(forged)).toEqual(unauthenticated)
    expect(audit(weak)).toEqual(unauthenticated)
    expect(verifyCarolOffline(weak, POLICY_COMMITTEE_ATTESTED, pins, light)).toEqual(unauthenticated)
    expect(audit(attestedExport)).toMatchObject({ ok: true, computation: 'local-replay' })
    const exec = decodeSettlementCborFrame(run.frames[2]!)
    const cert = weak.claimBundle.artifacts.certifiedFrontier.execution!.executionCert
    if (exec.kind !== 'execution-qc' || cert.kind !== 'committee-exec-cert') throw new Error('execution QC missing')
    const s = exec.signable
    expect(verifySettlementQC(s, decodeSettlementQC(cert.quorumCertCbor), pins.ledger.committee, {
      logId: s.logId, domainId: s.domainId, contractHash: s.contractHash, epoch: s.epoch, height: s.atInputHeight,
      verifySignature: verifyMLDSA65Sync,
    })).toEqual({ ok: false, code: 'qc:insufficient_weight' })
    const broken = structuredClone(offline.replayBatches)
    broken[0]!.commitQC.fill(0)
    expect(audit(replayExport, { ...offline, replayBatches: broken })).toEqual(unauthenticated)
    const changed = structuredClone(offline.replayBatches)
    changed[0]!.batch.orderedFacts[0]!.agreements![0]!.sellerSig.fill(0)
    expect(audit(replayExport, { ...offline, replayBatches: changed })).toEqual(unauthenticated)
    const witnesses = structuredClone(offline.witnesses)
    witnesses[1]!.domainHeader.logId.fill(0)
    expect(audit(replayExport, { ...offline, witnesses })).toEqual(unauthenticated)
    expect(verifyCarolOffline(attestedExport, POLICY_COMMITTEE_ATTESTED, pins,
      { ...light, replayBatches: [] })).toEqual(unauthenticated)
    const opening = structuredClone(attestedExport)
    opening.opening.stateProof.valueBytes!.fill(0)
    expect(verifyCarolOffline(opening, POLICY_COMMITTEE_ATTESTED, pins, light))
      .toEqual({ ok: false, code: 'export:bad_prolly_proof' })
    const badAuthority = structuredClone(attestedExport)
    const input = badAuthority.claimBundle.artifacts.dependencyBundles![0]!.artifacts.certifiedFrontier.inputCert
    if (input.kind !== 'committee-quorum') throw new Error('missing authority QC')
    input.quorumCertCbor.fill(0)
    expect(verifyCarolOffline(badAuthority, POLICY_COMMITTEE_ATTESTED, pins, light).ok).toBe(false)
  })

  it('rejects noncanonical CBOR, mismatched QC kinds and participation inside the signed body', () => {
    const { coordinator, pins } = startCommittee(equalWeights(4))
    const votes = coordinator.commitVotes(coordinator.propose([], 200n))
    vote(votes, pins.ledger.committee, [0, 1, 2])
    const frame = { kind: 'commit-qc' as const, signable: votes.signable, qc: votes.certificate() }
    const wire = encodeSettlementCborFrame(frame)
    expect(decodeLedgerCbor(wire).tag).toBe('map')
    expect(() => decodeSettlementCborFrame(Uint8Array.from([...wire, 0]))).toThrow()
    expect(() => decodeSettlementCborFrame(raw({ ...frame, kind: 'execution-qc' }))).toThrow()
    expect(() => decodeSettlementCborFrame(raw({ ...frame, signable: { ...frame.signable, signerBitmap: Uint8Array.of(7) } }))).toThrow()
    expect(() => decodeSettlementCborFrame(raw({ ...frame, kind: 'other' }))).toThrow()
  })
})

import { beforeAll, describe, expect, it } from 'vitest'
import {
  committeeConfigHash, decodeSettlementQC, encodeLedgerCbor, executionAttestationPreimage, principalId, settlementQC, signMLDSA65Sync, toCbor, toHex, U64_MAX,
  validateCommitteeConfig, verifySettlementQC, type CommitteeConfig, type ExecutionSignable, type SettlementQC,
} from '@chronolog-ledger/core'
import { decodeCheckpointBundle, encodeCheckpointBundle, exportRecord, finalState, replayRecord } from '@chronolog-ledger/runtime'
import { decodeKernelCbor, encodeKernelCbor } from '@chronolog/peer-session'
import { draftAgreement, fund, openPurchase, paidTo } from '../escrow-demo/escrow-demo.js'
import {
  asymmetric, committeeFinality, equalWeights, memberIdentities, roster, runCommitteeDemo,
  verifyAttestedState, type ExecutionEvidence,
} from './committee-demo.js'

const raw = (value: unknown) => encodeLedgerCbor(toCbor(value))
/** A QC over `s` from the members of `committee` at `indices` (members' log identities sign). */
function qcBy(committee: CommitteeConfig, s: ExecutionSignable, indices: readonly number[]) {
  const ids = memberIdentities(committee.members.length)
  const chosen = new Set(indices.map(i => principalId(committee.members[i]!.pubKey).join()))
  return raw(settlementQC(committee, ({ principalId: id }) => {
    if (!chosen.has(id.join())) return undefined
    const m = ids.find(x => principalId(x.publicKey).join() === id.join())!
    return signMLDSA65Sync(m.signingSeed, executionAttestationPreimage(s))
  }))
}

describe('a committee as the ledger domain\'s finality signers', () => {
  it('finalizes the escrow by more than two thirds of the members\' anchors; every member derives the same signable and Carol verifies the QC offline', async () => {
    const run = await runCommitteeDemo(equalWeights(4))
    expect(run.provisional).toBe('provisional')
    const policy = run.world.alice.session.finality('ledger').policy!
    expect(policy.quorum).toBe(3)
    expect([...policy.keys].sort()).toEqual(run.members.map(m => m.publicKeyHex).sort())
    // The document domain stays final by the owners' anchors
    expect(run.world.alice.session.finality('collab').policy?.keys).toHaveLength(2)
    const signables = run.views.map(v => v && raw(v.attestation))
    for (const s of signables) expect(s).toEqual(signables[0])
    expect(run.carol).toMatchObject({ ok: true, signedWeight: 3n, totalWeight: 4n })
    expect(decodeSettlementQC(run.evidence.qc).signatures).toHaveLength(3)
    // Whoever believes no member runs the record and comes to the state they signed; without the anchors nothing is final
    const { logId } = run.world.genesis, record = exportRecord(run.world.alice), replayed = await replayRecord(record, { logId })
    expect(raw((await finalState(replayed, run.committee, run.policy))!.attestation)).toEqual(signables[0])
    const read = decodeKernelCbor(record) as { domains: { ledger: object } }
    const bare = await replayRecord(encodeKernelCbor({ ...read, domains: { ...read.domains, ledger: { ...read.domains.ledger, anchors: [] } } }), { logId })
    expect(await finalState(bare, run.committee, run.policy)).toBeNull()
  }, 120_000)

  it('stays provisional with two of four members anchoring and the owners\' anchors do not count; final once three have', async () => {
    const members = memberIdentities(4)
    const world = await openPurchase({ ledgerPolicy: committeeFinality(roster(equalWeights(4))), peers: members })
    const { agreement } = await draftAgreement(world)
    const funded = await fund(world, agreement)
    await world.sync()
    const [m0, m1, m2] = world.others
    await world.settle([world.alice, world.bob, m0!, m1!])
    expect(world.alice.status(funded.result.factId)).toBe('provisional')
    // Two of four are no quorum, to accept a fact or to refuse one, so there is no final cut at all
    expect(world.alice.session.finality('ledger').finalThroughMs).toBeNull()
    await world.settle([m2!])
    for (const r of world.replicas) expect(r.status(funded.result.factId)).toBe('final')
  }, 120_000)
})

describe('the weighted settlement QC is offline evidence', () => {
  let run: Awaited<ReturnType<typeof runCommitteeDemo>>
  beforeAll(async () => { run = await runCommitteeDemo([...asymmetric]) }, 120_000)
  const verify = (patch: Partial<ExecutionEvidence> = {}, pins = run.pins) => verifyAttestedState({ ...run.evidence, ...patch }, pins)

  it('verifies at weight 5/7 without the minor members, and rejects nonzero padding, missing or swapped signatures', () => {
    expect(run.carol).toMatchObject({ ok: true, signedWeight: 5n, totalWeight: 7n })
    const qc = decodeSettlementQC(run.evidence.qc)
    expect(qc.signatures).toHaveLength(2)
    expect(run.carol.effects.map(e => [e.id, e.topic, paidTo(e.payload)])).toEqual([[run.paid.effects[0], 'ledger.consumed', [toHex(run.world.p.seller.principalId)]]])
    // The effect stands on the tree's nodes: another id, a missing node or a changed one prove nothing
    const { nodes } = run.evidence, [node, ...others] = nodes, changed = node!.bytes.slice()
    changed[changed.length - 1]! ^= 1
    for (const bad of [others, [{ ...node!, bytes: changed }, ...others]]) expect(verify({ nodes: bad })).toEqual({ ok: false, code: 'evidence:nodes_missing' })
    expect(verify({ effectIds: ['ab'.repeat(32)] })).toMatchObject({ ok: false })
    const check = (value: SettlementQC) => verify({ qc: raw(value) })
    expect(check({ ...qc, signerBitmap: Uint8Array.of(qc.signerBitmap[0]! | 0x10) })).toEqual({ ok: false, code: 'qc:nonzero_bitmap_padding' })
    expect(check({ ...qc, signatures: qc.signatures.slice(1) })).toEqual({ ok: false, code: 'qc:sig_count_mismatch' })
    expect(check({ ...qc, signatures: [...qc.signatures].reverse() })).toEqual({ ok: false, code: 'qc:invalid_signature' })
  })

  it('does not count a minority: the three minor members (3/7) or the major one alone (4/7)', () => {
    const { committee } = run
    const major = committee.members.findIndex(m => m.weight === 4n)
    const minors = committee.members.flatMap((m, i) => m.weight === 1n ? [i] : [])
    const s = run.evidence.signable
    expect(verify({ qc: qcBy(committee, s, minors) })).toEqual({ ok: false, code: 'qc:insufficient_weight' })
    expect(verify({ qc: qcBy(committee, s, [major]) })).toEqual({ ok: false, code: 'qc:insufficient_weight' })
    expect(verify({ qc: qcBy(committee, s, [major, minors[0]!]) })).toMatchObject({ ok: true, signedWeight: 5n })
  })

  it('rejects a forged state, a checkpoint of another fold, a cut the anchors do not make final, and another subject', () => {
    const s = run.evidence.signable
    // A state digest the checkpoint does not hold, signed by a quorum: the checkpoint decides
    const forged = { ...s, domainStateRoot: new Uint8Array(32).fill(7) }
    const major = run.committee.members.findIndex(m => m.weight === 4n)
    expect(verify({ signable: forged, qc: qcBy(run.committee, forged, [major, (major + 1) % 4]) })).toEqual({ ok: false, code: 'evidence:state_mismatch' })
    // A checkpoint whose ledger topic was changed
    const { header, nodes } = decodeCheckpointBundle(run.evidence.checkpoint)
    const topics = header.state.topics.map(([t, h, v]) => [t, h, t === 'ledger' ? { ...(v as object), altered: true } : v] as const)
    const altered = encodeCheckpointBundle({ header: { ...header, state: { ...header.state, topics } }, nodes, stateRoot: '00'.repeat(32) })
    expect(verify({ checkpoint: altered })).toEqual({ ok: false, code: 'evidence:checkpoint_mismatch' })
    expect(verify({ checkpoint: Uint8Array.of(1, 2, 3) })).toEqual({ ok: false, code: 'evidence:checkpoint_invalid' })
    // Anchors of two members only: the majority cut is not final
    const keep = new Set(run.members.slice(0, 2).map(m => m.publicKeyHex))
    expect(verify({ statements: run.evidence.statements.filter(st => keep.has(st.signer)) })).toEqual({ ok: false, code: 'evidence:cut_mismatch' })
    // A forged statement, and one from outside the committee
    const [first, ...rest] = run.evidence.statements
    expect(verify({ statements: [{ ...first!, atMs: first!.atMs + 1 }, ...rest] })).toEqual({ ok: false, code: 'anchor:invalid' })
    const owner = run.world.alice.session.anchorStatements('collab')[0]!
    expect(verify({ statements: [...run.evidence.statements, { ...owner, domain: 'ledger' }] })).toEqual({ ok: false, code: 'anchor:unknown_signer' })
    // Another contract, and a certificate that says it is of another kind
    expect(verify({}, { ...run.pins, programHash: '00'.repeat(32) })).toEqual({ ok: false, code: 'evidence:subject_mismatch' })
    expect(verify({ qc: raw({ ...decodeSettlementQC(run.evidence.qc), qcKind: 'commit' }) })).toEqual({ ok: false, code: 'qc:malformed' })
    // A QC of another roster
    const other = roster([1n, 1n, 1n, 1n])
    expect(verify({ qc: qcBy(other, s, [0, 1, 2]) })).toEqual({ ok: false, code: 'qc:context_mismatch' })
    expect(verify({ qc: Uint8Array.from([...run.evidence.qc, 0]) })).toEqual({ ok: false, code: 'qc:malformed' })
  })

  it('validates sorted, unique, positive u64 weights and needs strictly more than two thirds', () => {
    expect(validateCommitteeConfig(roster([U64_MAX, 1n]))).toEqual({ ok: false, code: 'qc:weight_overflow' })
    const config = roster([1n, 1n, 1n])
    for (const invalid of [roster([]), roster([0n]), roster([U64_MAX + 1n]), { members: [...config.members].reverse() },
      { members: [config.members[0]!, config.members[0]!] }, { members: [{ ...config.members[0]!, principalId: new Uint8Array(32) }] }])
      expect(validateCommitteeConfig(invalid)).toEqual({ ok: false, code: 'qc:invalid_config' })
    // Three equal weights summing to exactly U64_MAX: two of them are exactly two thirds, not more
    const third = U64_MAX / 3n
    const committee = roster([third, third, third])
    const s = { ...run.evidence.signable, committeeConfigHash: committeeConfigHash(committee) }
    const ctx = { logId: s.logId, domainId: s.domainId, contractHash: s.contractHash, throughMs: s.executedThroughMs }
    expect(verifySettlementQC(s, decodeSettlementQC(qcBy(committee, s, [0, 2])), committee, ctx)).toEqual({ ok: false, code: 'qc:insufficient_weight' })
    expect(verifySettlementQC(s, decodeSettlementQC(qcBy(committee, s, [0, 1, 2])), committee, ctx)).toMatchObject({ ok: true, totalWeight: U64_MAX })
  })
})

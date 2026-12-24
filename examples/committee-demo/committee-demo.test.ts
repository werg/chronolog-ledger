import { beforeAll, describe, expect, it } from 'vitest'
import {
  Attestation, attestationHash, certificateOf, committeeConfigHash, equalBytes, principalId, signMLDSA65Sync, toHex, U64_MAX, validateCommitteeConfig, verifyCertified, type Certificate, type CommitteeConfig, type LedgerImport,
} from '@chronolog-ledger/core'
import { exportRecord, finalState, replayRecord } from '@chronolog-ledger/runtime'
import { decodeKernelCbor, encodeKernelCbor } from '@chronolog/peer-session'
import { draftAgreement, fund, openPurchase } from '../escrow-demo/escrow-demo.js'
import { asymmetric, committeeFinality, equalWeights, memberIdentities, roster, runCommitteeDemo, verifyAttestedState } from './committee-demo.js'

/** A certificate over `a` from the members of `committee` at `indices` (members' log identities sign). */
function signedBy(committee: CommitteeConfig, a: Attestation, indices: readonly number[]): Certificate {
  const ids = memberIdentities(committee.members.length), chosen = indices.map(i => committee.members[i]!)
  return certificateOf(committee, m => chosen.includes(m) ? signMLDSA65Sync(ids.find(x => equalBytes(principalId(x.publicKey), m.principalId))!.signingSeed, attestationHash(a)) : undefined)
}

describe('a committee that makes the ledger domain final', () => {
  it('finalizes the escrow by the votes of more than two thirds of the members; every member derives the same state and Carol checks it offline', async () => {
    const run = await runCommitteeDemo(equalWeights(4))
    expect(run.provisional).toBe('provisional')
    const policy = run.world.alice.session.finality('ledger').policy!
    expect(policy.quorum).toBe(3)
    expect([...policy.keys].sort()).toEqual(run.members.map(m => m.id).sort())
    // The document domain stays final by the owners' votes
    expect(run.world.alice.session.finality('collab').policy?.keys).toHaveLength(2)
    const states = run.views.map(v => v && Attestation.encode(v.attestation))
    for (const s of states) expect(s).toEqual(states[0])
    expect(run.carol).toMatchObject({ ok: true, signedWeight: 3n, totalWeight: 4n })
    expect(run.sent).toEqual({ to: toHex(run.world.p.seller.principalId), amount: 100n })
    expect(run.evidence.certified.certificate.signatures).toHaveLength(3)
    // Whoever believes no member runs the record and comes to the state they signed; without the votes nothing is final
    const { logId } = run.world.genesis, record = await exportRecord(run.world.alice), replayed = await replayRecord(record, { logId })
    expect(Attestation.encode((await finalState(replayed, run.committee))!.attestation)).toEqual(states[0])
    const read = decodeKernelCbor(record) as { domains: { ledger: object } }
    const bare = await replayRecord(encodeKernelCbor({ ...read, domains: { ...read.domains, ledger: { ...read.domains.ledger, votes: [] } } }), { logId })
    expect(await finalState(bare, run.committee)).toBeNull()
  }, 120_000)

  it('stays provisional with two of four members voting and the owners\' votes do not count; final once three have', async () => {
    const members = memberIdentities(4)
    const world = await openPurchase({ ledgerPolicy: committeeFinality(roster(equalWeights(4))), peers: members })
    const { agreement } = await draftAgreement(world)
    const funded = await fund(world, agreement)
    await world.sync()
    const [m0, m1, m2] = world.others
    await world.settle([world.alice, world.bob, m0!, m1!])
    expect(world.alice.status(funded.result.factId)).toBe('provisional')
    // Two of four are no quorum, to accept an entry or to refuse one, so there is no final cut at all
    expect(world.alice.session.finality('ledger').finalThroughMs).toBeNull()
    await world.settle([m0!, m1!, m2!])
    for (const r of world.replicas) expect(r.status(funded.result.factId)).toBe('final')
  }, 120_000)
})

describe('what the members signed, for somebody outside', () => {
  let run: Awaited<ReturnType<typeof runCommitteeDemo>>
  beforeAll(async () => { run = await runCommitteeDemo([...asymmetric]) }, 120_000)
  const verify = (patch: Partial<LedgerImport> = {}, pins = run.pins) => verifyAttestedState({ ...run.evidence, ...patch }, pins)
  const certified = (certificate: Certificate, attestation = run.evidence.certified.attestation, committee = run.committee) => verify({ certified: { committee, attestation, certificate } })

  it('verifies at weight 5/7 without the minor members, and rejects nonzero padding, missing or swapped signatures', () => {
    expect(run.carol).toMatchObject({ ok: true, signedWeight: 5n, totalWeight: 7n })
    const { certified: { certificate: c }, row, proof } = run.evidence
    expect(c.signatures).toHaveLength(2)
    if (row.kind !== 'state') throw new Error('another row')
    // The payout stands on its proof: for another row, with another value or changed itself it proves nothing
    const changed = proof.slice(), value = row.value.slice()
    changed[changed.length - 1]! ^= 1
    value[value.length - 1]! ^= 1
    expect(verify({ proof: changed })).toMatchObject({ ok: false })
    expect(verify({ row: { ...row, value } })).toEqual({ ok: false, code: 'evidence:row_missing' })
    expect(verify({ row: { ...row, thing: new Uint8Array(32) } })).toMatchObject({ ok: false })
    expect(certified({ ...c, signerBitmap: Uint8Array.of(c.signerBitmap[0]! | 0x10) })).toEqual({ ok: false, code: 'qc:nonzero_bitmap_padding' })
    expect(certified({ ...c, signatures: c.signatures.slice(1) })).toEqual({ ok: false, code: 'qc:sig_count_mismatch' })
    expect(certified({ ...c, signatures: [...c.signatures].reverse() })).toEqual({ ok: false, code: 'qc:invalid_signature' })
  })

  it('does not count a minority: the three minor members (3/7) or the major one alone (4/7)', () => {
    const { committee, evidence: { certified: { attestation: a } } } = run
    const major = committee.members.findIndex(m => m.weight === 4n)
    const minors = committee.members.flatMap((m, i) => m.weight === 1n ? [i] : [])
    expect(certified(signedBy(committee, a, minors))).toEqual({ ok: false, code: 'qc:insufficient_weight' })
    expect(certified(signedBy(committee, a, [major]))).toEqual({ ok: false, code: 'qc:insufficient_weight' })
    expect(certified(signedBy(committee, a, [major, minors[0]!]))).toMatchObject({ ok: true, signedWeight: 5n })
  })

  it('rejects a state the members did not sign, another subject and another committee', () => {
    const { committee, evidence: { certified: { attestation: a, certificate } } } = run
    // Another root under the same signatures, and one that a quorum signed but the payout is not in
    const forged = { ...a, domainStateRoot: new Uint8Array(32).fill(7) }, major = committee.members.findIndex(m => m.weight === 4n)
    expect(certified(certificate, forged)).toEqual({ ok: false, code: 'qc:invalid_signature' })
    expect(certified(signedBy(committee, forged, [major, (major + 1) % 4]), forged)).toMatchObject({ ok: false, code: expect.stringMatching(/^evidence:/) })
    expect(verify({}, { ...run.pins, programHash: '00'.repeat(32) })).toEqual({ ok: false, code: 'qc:context_mismatch' })
    // The same members, but others count for more
    const other = roster([1n, 1n, 1n, 1n]), theirs = { ...a, committeeConfigHash: committeeConfigHash(other) }
    expect(certified(signedBy(other, theirs, [0, 1, 2]), theirs, other)).toEqual({ ok: false, code: 'evidence:other_committee' })
  })

  it('validates sorted, unique, positive u64 weights and needs strictly more than two thirds', () => {
    expect(validateCommitteeConfig(roster([U64_MAX, 1n]))).toEqual({ ok: false, code: 'qc:weight_overflow' })
    const config = roster([1n, 1n, 1n])
    for (const invalid of [roster([]), roster([0n]), roster([U64_MAX + 1n]), { members: [...config.members].reverse() }, { members: [config.members[0]!, config.members[0]!] }])
      expect(validateCommitteeConfig(invalid)).toEqual({ ok: false, code: 'qc:invalid_config' })
    // Three equal weights summing to exactly U64_MAX: two of them are exactly two thirds, not more
    const third = U64_MAX / 3n, committee = roster([third, third, third])
    const a = { ...run.evidence.certified.attestation, committeeConfigHash: committeeConfigHash(committee) }
    const ctx = { logId: a.logId, domainId: a.domainId, contractHash: a.contractHash, throughMs: a.executedThroughMs, verifySignature: run.pins.keys.verify }
    expect(verifyCertified({ committee, attestation: a, certificate: signedBy(committee, a, [0, 2]) }, ctx)).toEqual({ ok: false, code: 'qc:insufficient_weight' })
    expect(verifyCertified({ committee, attestation: a, certificate: signedBy(committee, a, [0, 1, 2]) }, ctx)).toMatchObject({ ok: true, totalWeight: U64_MAX })
  })
})

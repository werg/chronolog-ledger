import { describe, expect, it } from 'vitest'
import { toHex } from '@chronolog-ledger/core'
import { exportRecord, replayRecord } from '@chronolog-ledger/runtime'
import { decodeKernelCbor, encodeKernelCbor } from '@chronolog/peer-session'
import { draftAgreement, fund, openPurchase } from '../escrow-demo/escrow-demo.js'
import { asymmetric, committeeFinality, equalWeights, memberIdentities, packShown, runCommitteeDemo, verifyShownPayout } from './committee-demo.js'

describe('a committee that makes the ledger domain final', () => {
  it('finalizes the escrow by the votes of more than two thirds of the members; Carol checks the Chronolog shown proof offline', async () => {
    const run = await runCommitteeDemo(equalWeights(4))
    expect(run.provisional).toBe('provisional')
    const policy = run.world.alice.session.finality('ledger').policy!
    expect(policy.quorum).toBe(3)
    expect([...policy.keys].sort()).toEqual(run.members.map(m => m.id).sort())
    // The document domain stays final by the owners' votes
    expect(run.world.alice.session.finality('collab').policy?.keys).toHaveLength(2)
    expect(run.carol).toMatchObject({ ok: true })
    expect(run.sent).toEqual({ to: toHex(run.world.p.seller.principalId), amount: 100n })
    // Whoever believes no signer runs the record and comes to the same final state; without the votes nothing is final
    const { logId } = run.world.genesis, record = await exportRecord(run.world.alice), replayed = await replayRecord(record, { logId })
    expect((await replayed.exportCheckpoint())?.base.stateRoot).toBe(run.stateRoot)
    const read = decodeKernelCbor(record) as { domains: { ledger: object } }
    const bare = await replayRecord(encodeKernelCbor({ ...read, domains: { ...read.domains, ledger: { ...read.domains.ledger, votes: [] } } }), { logId })
    expect(await bare.exportCheckpoint()).toBeNull()
  }, 120_000)

  it('stays provisional with two of four members voting and the owners\' votes do not count; final once three have', async () => {
    const members = memberIdentities(4)
    const world = await openPurchase({ ledgerPolicy: committeeFinality(equalWeights(4)), peers: members })
    const { agreement } = await draftAgreement(world)
    const funded = await fund(world, agreement)
    await world.sync()
    const [m0, m1, m2] = world.others
    await world.settle([world.alice, world.bob, m0!, m1!])
    expect(world.alice.status(funded.result.factId)).toBe('provisional')
    expect(world.alice.session.finality('ledger').finalThroughMs).toBeNull()
    await world.settle([m0!, m1!, m2!])
    for (const r of world.replicas) expect(r.status(funded.result.factId)).toBe('final')
  }, 120_000)

  it('rejects a tampered proof, wrong value, or wrong log rule offline', async () => {
    const run = await runCommitteeDemo([...asymmetric])
    expect(run.carol).toMatchObject({ ok: true })
    const badValue = run.value.slice()
    badValue[badValue.length - 1]! ^= 1
    expect(verifyShownPayout(run.packed, run.rule, badValue)).toEqual({ ok: false, code: 'evidence:row_missing' })
    const [part] = run.evidence.rows
    const badProof = (part!.proof as Uint8Array).slice()
    badProof[badProof.length - 1]! ^= 1
    expect(verifyShownPayout(packShown({ ...run.evidence, rows: [{ ...part!, proof: badProof }] }), run.rule, run.value)).toEqual({ ok: false, code: 'shown:proof' })
    expect(verifyShownPayout(run.packed, { ...run.rule, of: ['00'.repeat(32), 'ledger'] }, run.value)).toEqual({ ok: false, code: 'shown:word' })
  }, 120_000)
})

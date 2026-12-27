import { describe, expect, it } from 'vitest'
import { toHex } from '@chronolog-ledger/core'
import { newOnce, pay, signTransition } from '@chronolog-ledger/kit'
import { installLedgerCheckpoint, loadLedgerProgram, openLedger, reconcilePeerSessions, type LedgerSession } from '@chronolog-ledger/runtime'
import { enter, LedgerNetwork, ManualClock } from '@chronolog-ledger/runtime/testing'
import {
  aliceId, bobId, documentDigest, draftAgreement, edit, fund, identity, ledgerRoot, notaryId, openPurchase, ownersPolicy, paidTo, payout, readDocument, runEscrowDemo, settleEscrowed, type Purchase,
} from './escrow-demo.js'

const held = async (r: LedgerSession, who: Uint8Array, { p }: Purchase) => (await r.balances(who)).get(toHex(p.usd.resourceId)) ?? 0n

describe('escrow on a hostless page log', () => {
  it.each(['Release', 'Refund'] as const)('%s: provisional at once, final on both replicas from the owners\' votes', async branch => {
    const { world, agreement, document, after, funded, sent, provisional, final } = await runEscrowDemo(branch), { alice, bob, p } = world
    // The escrow names the merged document both drafted; a later edit changed the document only
    expect(document.paragraphs.map(p => p.text)).toHaveLength(2)
    expect(agreement).toEqual(documentDigest(document))
    expect(after.paragraphs.at(-1)).toMatchObject({ author: bobId.id, text: 'Please deliver on Friday.' })
    expect(provisional).toEqual({ status: 'provisional', payout: 'pending' })
    expect(final).toEqual({ alice: 'final', bob: 'final', payout: 'final' })
    const [winner, other] = branch === 'Release' ? [p.seller, p.buyer] : [p.buyer, p.seller]
    expect(sent).toEqual({ to: toHex(winner.principalId), amount: 100n })
    // The escrow is empty and the money is the beneficiary's, on both replicas
    for (const r of [alice, bob]) {
      expect([await held(r, winner.principalId, world), await held(r, other.principalId, world), await held(r, funded.escrow.thing, world)]).toEqual([100n, 0n, 0n])
      // The document's domain is final under the same owners' votes
      expect(r.session.finality('collab').finalThroughMs).not.toBeNull()
    }
  })

  it('stays provisional while one owner has not voted; turns final once both have', async () => {
    const world = await openPurchase()
    const { agreement } = await draftAgreement(world)
    const funded = await fund(world, agreement)
    expect(funded.result.outcome).toBe('accepted')
    await world.sync()
    // Bob's device doesn't vote: Alice's votes alone close nothing under 'all'
    await world.settle([world.alice])
    expect(world.alice.status(funded.result.factId)).toBe('provisional')
    expect((await world.alice.readFinal(payout(funded.escrow, 'Release'))).kind).toBe('pending')
    expect(world.alice.session.finality('ledger').waitingOn).toEqual([bobId.id])
    await world.settle()
    for (const r of [world.alice, world.bob]) expect(r.status(funded.result.factId)).toBe('final')
  })

  it('refunds only from the deadline on and releases only before it, leaving the escrow as it was', async () => {
    const world = await openPurchase()
    const { agreement } = await draftAgreement(world)
    const { escrow, result } = await fund(world, agreement), rows = () => world.alice.read(payout(escrow, 'Release'), payout(escrow, 'Refund')), before = await rows(), at = async (branch: 'Release' | 'Refund', ms: number) => (await settleEscrowed(world, escrow, branch, ms)).outcome
    expect(result.outcome).toBe('accepted')
    expect([await at('Refund', 499), await at('Release', 500)]).toEqual(['ask:no(4)', 'ask:no(4)'])
    // The log's history lists both, and the escrow knows nothing of them
    expect(await rows()).toEqual(before)
    expect(await at('Refund', 500)).toBe('accepted')
    expect(await rows()).not.toEqual(before)
  })

  it('refuses a double spend: sequentially on one replica, and concurrently on two, where both converge on the earlier spend', async () => {
    const world = await openPurchase()
    const { alice, bob } = world
    const { agreement } = await draftAgreement(world)
    const { escrow } = await fund(world, agreement)
    await world.sync()
    // Concurrently: Alice's replica releases at 300; Bob's, not yet in sync, relays a refund Alice signed, at 500.
    const release = await settleEscrowed(world, escrow, 'Release', 300, alice)
    const refund = await settleEscrowed(world, escrow, 'Refund', 500, bob)
    expect([release.outcome, refund.outcome]).toEqual(['accepted', 'accepted'])
    await world.sync()
    const gone = async (r: LedgerSession) => (await r.read(payout(escrow, 'Release'), payout(escrow, 'Refund'))).map(row => paidTo(row!).amount)
    for (const r of [alice, bob]) {
      expect([r.outcome(release.factId), r.outcome(refund.factId)]).toEqual(['accepted', 'row:too_little'])
      expect(await gone(r)).toEqual([100n, 0n])
    }
    expect(ledgerRoot(bob)).toEqual(ledgerRoot(alice))
    // A third spend on one replica is refused at once
    expect(await settleEscrowed(world, escrow, 'Refund', 600)).toMatchObject({ outcome: 'row:too_little' })
    await world.settle()
    for (const r of [alice, bob]) expect([r.status(refund.factId), r.outcome(refund.factId), await gone(r)]).toEqual(['final', 'row:too_little', [100n, 0n]])
  })

  it('runs the same purchase under a notary policy, where the notary is one signer and the owners\' votes decide nothing', async () => {
    const world = await openPurchase({ finality: 'notary' })
    const [notary] = world.others
    expect(notary!.session.identity.publicKeyHex).toBe(notaryId.publicKeyHex)
    const { agreement } = await draftAgreement(world)
    const funded = await fund(world, agreement)
    await world.sync()
    await world.settle([world.alice, world.bob])
    expect(world.alice.status(funded.result.factId)).toBe('provisional')
    await world.settle([notary!])
    for (const r of world.replicas) expect(r.status(funded.result.factId)).toBe('final')
    expect(world.alice.session.finality('ledger').policy).toMatchObject({ keys: [notaryId.id], quorum: 1 })
  })
})

describe('checkpoints', () => {
  it('starts a fresh replica from an owner-signed checkpoint of the final ledger, and refuses one signed by a writer', async () => {
    const world = await openPurchase(), { alice, p } = world
    const { agreement } = await draftAgreement(world)
    const { escrow } = await fund(world, agreement)
    const paid = await settleEscrowed(world, escrow, 'Release', 300)
    await world.sync()
    await world.settle()
    expect(alice.status(paid.factId)).toBe('final')
    // Bob is a writer, and signs no states
    await expect(installLedgerCheckpoint(alice, await world.open(identity(3)), [world.bob])).rejects.toThrow('CHECKPOINT_UNSIGNED')
    const carol = await world.open(identity(3)), net = new LedgerNetwork(new ManualClock(world.clock.t))
    // Two votes of one key never have the same date
    world.clock.t++
    expect(await installLedgerCheckpoint(alice, carol)).toMatchObject({ installed: ['ledger'], refused: [] })
    // The state's parts come from whoever it is linked with, when they are asked for. Linked before, it would have had the entries themselves
    net.link(carol, alice)
    expect(carol.session.heldEntries('ledger')).toBeNull()
    expect(carol.session.checkpointBaseOf('ledger')?.throughMs).toBe(alice.session.finality('ledger').finalThroughMs)
    const asked = { kind: 'balance', owner: p.seller.principalId, resourceId: p.usd.resourceId } as const
    expect(await carol.readFinal(asked)).toEqual(await alice.readFinal(asked))
    // Later entries reach it peer to peer
    world.clock.t += 10
    const back = signTransition({ ...world.ref, author: alice.author }, { ...pay({ from: p.seller.principalId, to: p.buyer.principalId, resourceId: p.usd.resourceId, amount: 30n }), once: { id: newOnce(undefined, world.clock.t) } }, [p.seller])
    expect((await enter(alice, back, { commandId: 'back' })).outcome).toBe('accepted')
    await reconcilePeerSessions(alice.session, carol.session)
    expect(ledgerRoot(carol)).toEqual(ledgerRoot(alice))
    expect(await held(carol, p.buyer.principalId, world)).toBe(30n)
    await net.close()
  })
})

describe('the ledger on a sovereign domain', () => {
  /** Every ledger read and write of `r` refuses; none falls back to something nobody bound. */
  async function failsClosed(r: LedgerSession, world: Purchase) {
    const code = 'LEDGER_UNBOUND', transition = signTransition(world.ref, { once: { at: world.p.buyer.principalId, id: newOnce(undefined, world.clock.t) } }, [])
    expect(await r.refusal()).toBe(code)
    for (const ask of [() => r.terms(), () => r.things(), () => r.balances(world.p.buyer.principalId), () => r.readFinal({ kind: 'limits' }), () => r.submit(transition, { commandId: 'x' })])
      await expect(ask()).rejects.toThrow(code)
  }

  it('states finality and privacy in the genesis, and who may write only by invitation', async () => {
    const { genesis } = await openPurchase()
    const order = { verifier: 'anchor-quorum', policy: ownersPolicy }
    expect(genesis.settings).toMatchObject({ '/': { order }, collab: { order }, ledger: { order } })
    expect(Object.values(genesis.settings).every(s => s.readers === undefined || s.readers === 'public')).toBe(true)
    expect(genesis.grants).toEqual([])
  })

  it('fails closed on a replica without the entries of the authority, until they reach it peer to peer', async () => {
    const world = await openPurchase(), fresh = await world.open(identity(3))
    await failsClosed(fresh, world)
    await reconcilePeerSessions(world.alice.session, fresh.session)
    expect(await fresh.refusal()).toBeNull()
    expect(ledgerRoot(fresh)).toEqual(ledgerRoot(world.alice))
  })

  it('is bound and changed by its owner; a writer can do neither', async () => {
    const world = await openPurchase(), { alice, bob, clock } = world
    clock.t += 1
    expect(await bob.session.submitAuthority([await bob.change({ config: { maxFuel: 1n } })])).toMatchObject({ ok: false, code: 'AUTHORITY_UNAUTHORIZED' })
    expect(await alice.session.submitAuthority([await alice.change({ config: { maxFuel: 500_000n } })])).toMatchObject({ ok: true })
    await world.sync()
    for (const r of world.replicas) expect((await r.terms()).maxFuel).toBe(500_000n)
    const other = await openLedger({ genesis: world.genesis, identity: bobId, now: () => clock.t })
    await expect(other.bind(await loadLedgerProgram())).rejects.toMatchObject({ code: 'AUTHORITY_UNAUTHORIZED' })
  })
})

describe('the agreement document', () => {
  it('merges concurrent drafts in authored order on both replicas and refuses an edit of a missing paragraph', async () => {
    const world = await openPurchase()
    const { document } = await draftAgreement(world)
    expect(document.paragraphs).toEqual([
      { author: aliceId.id, text: 'Purchase one desk for 100 TEST_USD.' },
      { author: bobId.id, text: 'Delivery included.' }])
    world.clock.t = 140
    const set = await edit(world.bob, 'Delivery included, assembled.', 140, 1)
    expect(set.provisionalOutcome?.status).toBe('accepted')
    const missing = await edit(world.alice, 'Nothing here.', 141, 7)
    expect(missing.provisionalOutcome).toMatchObject({ status: 'rejected', reason: expect.stringContaining('document:no_paragraph') })
    await world.sync()
    expect((await readDocument(world.alice)).paragraphs[1]!.text).toBe('Delivery included, assembled.')
    expect(await readDocument(world.alice)).toEqual(await readDocument(world.bob))
  })
})

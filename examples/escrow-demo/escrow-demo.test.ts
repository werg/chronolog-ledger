import { describe, expect, it } from 'vitest'
import { heldRef, toHex } from '@chronolog-ledger/core'
import { newOnce, pay, signTransition } from '@chronolog-ledger/kit'
import { installLedgerCheckpoint, loadLedgerProgram, openLedger, reconcilePeerSessions, type LedgerSession } from '@chronolog-ledger/runtime'
import { LedgerNetwork, ManualClock } from '@chronolog-ledger/runtime/testing'
import {
  aliceId, bobId, documentDigest, draftAgreement, edit, fund, identity, ledgerRoot, notaryId, openPurchase, ownersPolicy, paidTo, readDocument, runEscrowDemo, settleEscrowed, type Purchase,
} from './escrow-demo.js'

const held = async (r: LedgerSession, who: Uint8Array, { p }: Purchase) => (await r.balances(who)).get(toHex(p.usd.resourceId)) ?? 0n

describe('escrow on a hostless page log', () => {
  it.each(['Release', 'Refund'] as const)('%s: provisional at once with what it owes the outside, final on both replicas from the owners\' anchors', async branch => {
    const { world, agreement, document, after, funded, effect, provisional, final, intention } = await runEscrowDemo(branch), { alice, bob, p } = world
    // The agreement signs the merged document both drafted; a later edit changed the document only
    expect(document.paragraphs.map(p => p.text)).toHaveLength(2)
    expect(agreement.deal.documentDigest).toEqual(documentDigest(document))
    expect(after.paragraphs.at(-1)).toMatchObject({ author: bobId.publicKeyHex, text: 'Please deliver on Friday.' })
    expect(provisional).toEqual({ status: 'provisional', final: null })
    expect(intention).toMatchObject({ id: effect.effectId, topic: 'ledger.consumed' })
    expect(final).toEqual({ alice: 'final', bob: 'final', effect: intention })
    const [winner, other] = branch === 'Release' ? [p.seller, p.buyer] : [p.buyer, p.seller]
    expect(paidTo(intention)).toEqual([toHex(winner.principalId)])
    // The escrow is used up and the payout is the beneficiary's, on both replicas
    for (const r of [alice, bob]) {
      expect(await r.objects()).toEqual([])
      expect([await held(r, winner.principalId, world), await held(r, other.principalId, world)]).toEqual([100n, 0n])
      // The document's domain is final under the same owners' anchors
      expect(r.session.finality('collab').finalThroughMs).not.toBeNull()
    }
    expect(await bob.object(funded.escrow)).toBeNull()
  })

  it('stays provisional while one owner has not anchored; turns final once both have', async () => {
    const world = await openPurchase()
    const { agreement } = await draftAgreement(world)
    const funded = await fund(world, agreement)
    expect(funded.result.outcome).toBe('accepted')
    await world.sync()
    // Bob is offline for anchoring: Alice's statements alone close nothing under 'all'
    await world.settle([world.alice])
    expect(world.alice.status(funded.result.factId)).toBe('provisional')
    expect((await world.alice.readFinal({ kind: 'object', ...heldRef(funded.escrow) })).kind).toBe('pending')
    expect(world.alice.session.finality('ledger').waitingOn).toEqual([bobId.publicKeyHex])
    await world.settle()
    for (const r of [world.alice, world.bob]) expect(r.status(funded.result.factId)).toBe('final')
  })

  it('refunds only from the deadline on and releases only before it, leaving the escrow as it was', async () => {
    const world = await openPurchase()
    const { agreement } = await draftAgreement(world)
    const { escrow, result } = await fund(world, agreement)
    expect(result.outcome).toBe('accepted')
    expect(agreement.deal.deadlineMs).toBe(500n)
    const before = await world.alice.object(escrow)
    expect(await settleEscrowed(world, agreement, escrow, 'Refund', 499)).toMatchObject({ outcome: 'predicate:rejected(1007)', effects: [] })
    expect(await settleEscrowed(world, agreement, escrow, 'Release', 500)).toMatchObject({ outcome: 'predicate:rejected(1005)', effects: [] })
    expect(await world.alice.object(escrow)).toEqual(before)
    const refund = await settleEscrowed(world, agreement, escrow, 'Refund', 500)
    expect(refund).toMatchObject({ outcome: 'accepted' })
    expect(refund.effects).toHaveLength(1)
  })

  it('refuses a double spend: sequentially on one replica, and concurrently on two, where both converge on the earlier spend', async () => {
    const world = await openPurchase()
    const { alice, bob } = world
    const { agreement } = await draftAgreement(world)
    const { escrow } = await fund(world, agreement)
    await world.sync()
    // Concurrently: Alice's replica releases at 300; Bob's, not yet in sync, relays a refund Alice signed, at 500.
    const release = await settleEscrowed(world, agreement, escrow, 'Release', 300, alice)
    const refund = await settleEscrowed(world, agreement, escrow, 'Refund', 500, bob)
    expect([release.outcome, refund.outcome]).toEqual(['accepted', 'accepted'])
    // Both settle the same escrow, but each is a request of its own, and so is what it owes
    expect(refund.effects[0]).not.toEqual(release.effects[0])
    await world.sync()
    for (const r of [alice, bob]) {
      expect([r.outcome(release.factId), r.outcome(refund.factId)]).toEqual(['accepted', 'object:already_consumed'])
      expect((await r.read({ kind: 'intention', ...release.effects[0]! }, { kind: 'intention', ...refund.effects[0]! })).map(x => x !== null)).toEqual([true, false])
    }
    expect(ledgerRoot(bob)).toEqual(ledgerRoot(alice))
    // A third spend on one replica is refused at once
    expect(await settleEscrowed(world, agreement, escrow, 'Refund', 600)).toMatchObject({ outcome: 'object:already_consumed', effects: [] })
    await world.settle()
    for (const r of [alice, bob]) {
      expect([r.status(refund.factId), r.outcome(refund.factId)]).toEqual(['final', 'object:already_consumed'])
      expect(await r.finalEffect(release.effects[0]!)).not.toBeNull()
      expect(await r.finalEffect(refund.effects[0]!)).toBeNull()
    }
  })

  it('runs the same purchase under a notary policy, where the notary is one signer and the owners\' anchors decide nothing', async () => {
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
    expect(world.alice.session.finality('ledger').policy).toMatchObject({ keys: [notaryId.publicKeyHex], quorum: 1 })
  })
})

describe('checkpoints', () => {
  it('starts a fresh replica from an owner-signed checkpoint of the final ledger, and refuses one signed by a writer', async () => {
    const world = await openPurchase(), { alice, p } = world
    const { agreement } = await draftAgreement(world)
    const { escrow } = await fund(world, agreement)
    const paid = await settleEscrowed(world, agreement, escrow, 'Release', 300)
    await world.sync()
    await world.settle()
    expect(alice.status(paid.factId)).toBe('final')
    // Bob is a writer: his claim is not one a replica installs
    const refused = await installLedgerCheckpoint(alice, await world.open(identity(3)), bobId)
    expect(refused).toMatchObject({ installed: [], refused: [{ domain: 'ledger', reason: 'CHECKPOINT_CLAIMER_UNTRUSTED' }] })
    // The state's parts come from whoever it is linked with, when they are asked for
    const carol = await world.open(identity(3)), net = new LedgerNetwork(new ManualClock(world.clock.t))
    net.link(carol, alice)
    const installed = await installLedgerCheckpoint(alice, carol, aliceId)
    expect(installed).toMatchObject({ installed: ['ledger'], refused: [] })
    expect(carol.session.heldFacts('ledger')).toBeNull()
    expect(carol.session.checkpointBaseOf('ledger')?.throughMs).toBe(alice.session.finality('ledger').finalThroughMs)
    const asked = { kind: 'balance', owner: p.seller.principalId, resourceId: p.usd.resourceId } as const
    expect(await carol.readFinal(asked)).toEqual(await alice.readFinal(asked))
    expect(await carol.finalEffect(paid.effects[0]!)).toEqual(await alice.finalEffect(paid.effects[0]!))
    // Later facts reach it peer to peer
    world.clock.t += 10
    const back = signTransition(p.ledger, { ...pay({ from: p.seller.principalId, to: p.buyer.principalId, resourceId: p.usd.resourceId, amount: 30n }), once: { id: newOnce(undefined, world.clock.t) } }, [p.seller])
    expect((await alice.submit(back, { commandId: 'back' })).outcome).toBe('accepted')
    await reconcilePeerSessions(alice.session, carol.session)
    expect(ledgerRoot(carol)).toEqual(ledgerRoot(alice))
    expect(await held(carol, p.buyer.principalId, world)).toBe(30n)
    await net.close()
  })
})

describe('the ledger on a sovereign domain', () => {
  /** Every ledger read and write of `r` refuses; none falls back to something nobody bound. */
  async function failsClosed(r: LedgerSession, world: Purchase) {
    const code = 'LEDGER_UNBOUND', transition = signTransition(world.p.ledger, { signers: [], once: { at: world.p.buyer.principalId, id: newOnce(undefined, world.clock.t) } }, [])
    expect(await r.refusal()).toBe(code)
    for (const ask of [() => r.terms(), () => r.objects(), () => r.balances(world.p.buyer.principalId), () => r.readFinal({ kind: 'limits' }), () => r.submit(transition, { commandId: 'x' })])
      await expect(ask()).rejects.toThrow(code)
  }

  it('states finality and privacy in the genesis, and who may write only by invitation', async () => {
    const { genesis } = await openPurchase()
    expect(genesis.domains).toMatchObject([
      { domain: 'ledger', isDefaultDomain: true, finality: { verifier: 'anchor-quorum', policy: ownersPolicy }, privacy: { content: 'public' } },
      { domain: 'collab', topics: ['document'], isDefaultDomain: false }])
    expect(genesis.grants).toEqual([])
  })

  it('fails closed on a replica without the authority facts, until they reach it peer to peer', async () => {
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
    expect(await alice.session.submitAuthority([await alice.change({ config: { maxFuel: 5_000_000n } })])).toMatchObject({ ok: true })
    await world.sync()
    for (const r of world.replicas) expect((await r.terms()).maxFuel).toBe(5_000_000n)
    const other = await openLedger({ genesis: world.genesis, identity: bobId, now: () => clock.t })
    await expect(other.bind(await loadLedgerProgram())).rejects.toMatchObject({ code: 'AUTHORITY_UNAUTHORIZED' })
  })
})

describe('the agreement document', () => {
  it('merges concurrent drafts in authored order on both replicas and refuses an edit of a missing paragraph', async () => {
    const world = await openPurchase()
    const { document } = await draftAgreement(world)
    expect(document.paragraphs).toEqual([
      { author: aliceId.publicKeyHex, text: 'Purchase one desk for 100 TEST_USD.' },
      { author: bobId.publicKeyHex, text: 'Delivery included.' }])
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

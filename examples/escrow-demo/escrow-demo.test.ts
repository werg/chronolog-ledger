import { describe, expect, it } from 'vitest'
import { fromHex, sha256, toHex, utf8 } from '@chronolog-ledger/core'
import {
  CRL_INTERPRETER_REF, CRL_PROFILE, CRL_REGISTRY_NAME, installLedgerCheckpoint, LEDGER_FACT_FUEL, LedgerSession, openLedger, reconcilePeerSessions,
} from '@chronolog-ledger/runtime'
import { keySigner } from '@chronolog-ledger/kit'
import { purchase } from '@chronolog-ledger/kit/testing'
import { buildLogGenesis, registryAt, STANDARD_USES } from '@chronolog/peer-session'
import {
  aliceId, bobId, DOCUMENT_SOURCE, identity, documentDigest, draftAgreement, edit, fund, notaryId, notaryOnly, openPurchase, paidTo,
  ownersPolicy, readDocument, runEscrowDemo, settleEscrowed,
} from './escrow-demo.js'

describe('escrow on a hostless page log', () => {
  it.each(['Release', 'Refund'] as const)('%s: provisional at once with its effect released in the same fact, final on both replicas from the owners\' anchors', async branch => {
    const run = await runEscrowDemo(branch)
    const { world, agreement, document, provisional, final, intention, effectId } = run
    // The agreement signs the merged document both drafted; a later edit changed the document only
    expect(document.paragraphs.map(p => p.text)).toHaveLength(2)
    expect(agreement.deal.documentDigest).toEqual(documentDigest(document))
    expect(run.after.paragraphs.at(-1)).toMatchObject({ author: bobId.publicKeyHex, text: 'Please deliver on Friday.' })
    expect(provisional).toMatchObject({ status: 'provisional', finalRelease: null,
      release: { effectId, destination: 'payouts', topic: 'ledger.consumed' } })
    expect(paidTo(intention.payload)).toEqual([toHex((branch === 'Release' ? world.p.seller : world.p.buyer).principalId)])
    expect(final).toMatchObject({ alice: 'final', bob: 'final', release: { record: { effectId, payload: intention.payload } } })
    expect(final.state.kind).toBe('final')
    // The escrow is consumed and the payout belongs to the beneficiary, on both replicas
    const state = await world.bob.read()
    expect(await world.bob.object(toHex(run.funded.escrow.objectId))).toBeNull()
    expect(await world.bob.objects()).toHaveLength(1)
    expect(await world.alice.read()).toEqual(state)
    // The document domain is final under the same owners' anchors
    for (const r of [world.alice, world.bob]) expect(r.session.finality('collab').finalThroughMs).not.toBeNull()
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
    expect((await world.alice.readFinal()).kind).toBe('pending')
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
    const before = await world.alice.read()
    expect(await settleEscrowed(world, agreement, escrow, 'Refund', 499)).toMatchObject({ outcome: 'predicate:rejected(1007)', effects: [] })
    expect(await settleEscrowed(world, agreement, escrow, 'Release', 500)).toMatchObject({ outcome: 'predicate:rejected(1005)', effects: [] })
    expect(await world.alice.read()).toEqual(before)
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
    expect(release.outcome).toBe('accepted')
    expect(refund.outcome).toBe('accepted')
    expect(await bob.provisionalRelease(refund.effects[0]!)).not.toBeNull()
    await world.sync()
    for (const r of [alice, bob]) {
      expect(r.outcome(release.factId)).toEqual({ outcome: 'accepted' })
      expect(r.outcome(refund.factId)).toMatchObject({ outcome: 'object:already_consumed' })
      expect(await r.provisionalRelease(refund.effects[0]!)).toBeNull()
      expect(await r.provisionalRelease(release.effects[0]!)).not.toBeNull()
    }
    expect(await bob.read()).toEqual(await alice.read())
    // A third spend on one replica is refused at once
    expect(await settleEscrowed(world, agreement, escrow, 'Refund', 600)).toMatchObject({ outcome: 'object:already_consumed', effects: [] })
    await world.settle()
    for (const r of [alice, bob]) {
      expect(r.status(refund.factId)).toBe('final')
      expect(r.outcome(refund.factId)).toMatchObject({ outcome: 'object:already_consumed' })
      expect(await r.finalRelease(release.effects[0]!)).not.toBeNull()
      expect(await r.finalRelease(refund.effects[0]!)).toBeNull()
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
  it('starts a fresh replica from an owner-signed checkpoint of the final escrow, and refuses one signed by a writer', async () => {
    const world = await openPurchase()
    const { agreement } = await draftAgreement(world)
    const { escrow } = await fund(world, agreement)
    const paid = await settleEscrowed(world, agreement, escrow, 'Release', 300)
    await world.sync()
    await world.settle()
    expect(world.alice.status(paid.factId)).toBe('final')
    const open = async () => {
      const replica = await openLedger({ genesis: world.genesis, identity: identity(3), now: () => world.clock.t })
      await replica.putModule(DOCUMENT_SOURCE)
      return replica
    }
    // Bob is a writer: his claim is not one a replica installs
    const refused = await installLedgerCheckpoint(world.alice, await open(), bobId)
    expect(refused).toMatchObject({ installed: [], refused: [{ domain: 'ledger', reason: 'CHECKPOINT_CLAIMER_UNTRUSTED' }] })
    const carol = await open()
    const installed = await installLedgerCheckpoint(world.alice, carol, aliceId)
    expect(installed).toMatchObject({ installed: ['ledger'], refused: [] })
    expect(carol.session.heldFacts('ledger')).toBeNull()
    expect(carol.session.checkpointBaseOf('ledger')?.throughMs).toBe(world.alice.session.finality('ledger').finalThroughMs)
    const [mine, theirs] = [await world.alice.readFinal(), await carol.readFinal()]
    expect(theirs.kind === 'final' && theirs.value).toEqual(mine.kind === 'final' && mine.value)
    expect((await carol.finalRelease(paid.effects[0]!))!.record).toEqual((await world.alice.finalRelease(paid.effects[0]!))!.record)
    // Later facts reach it peer to peer
    await reconcilePeerSessions(world.alice.session, carol.session)
    expect(await carol.read()).toEqual(await world.alice.read())
  })
})

describe('the ledger on a sovereign domain', () => {
  /** Every ledger read and write of `r` refuses with `code`; none falls back to an unchecked domain. */
  async function failsClosed(r: LedgerSession, code: string) {
    await expect(r.read()).rejects.toThrow(code)
    await expect(r.objects()).rejects.toThrow(code)
    await expect(r.submit({ intent: null as never, keys: [] }, { commandId: 'x' })).rejects.toThrow(code)
    expect(() => r.status('00'.repeat(32))).toThrow(code)
    await expect(r.readFinal()).rejects.toThrow(code)
    expect(() => r.outcome('00'.repeat(32))).toThrow(code)
    await expect(r.finalRelease('00'.repeat(32))).rejects.toThrow(code)
    await expect(r.exportCheckpoint()).rejects.toThrow(code)
  }
  const other = 'cas:sha256-' + toHex(sha256(utf8('other interpreter')))

  it('states lane, finality, privacy and fuel in the genesis and registers its interpreter, sealed, for every replica', async () => {
    const world = await openPurchase()
    expect(world.genesis.domains).toMatchObject([
      { domain: 'ledger', topics: ['ledger', 'effects'], isDefaultDomain: true, lane: 'authored-order', factFuel: LEDGER_FACT_FUEL,
        finality: { verifier: 'anchor-quorum', policy: ownersPolicy }, privacy: { content: 'public' } },
      { domain: 'collab', topics: ['document'], isDefaultDomain: false, lane: 'authored-order' }])
    // By invitation only: nobody but the owner and whom they admit
    expect(world.genesis.grants).toEqual([])
    for (const r of world.replicas) {
      expect(r.registrationRefusal()).toBeNull()
      const now = world.clock.t + 1
      expect(registryAt(r.session.authority!.registersAt(now), CRL_REGISTRY_NAME, now))
        .toMatchObject({ registry: 'interpreter', ref: CRL_INTERPRETER_REF, profile: CRL_PROFILE })
      expect(r.session.authority!.isSealed('registry:crl', 'authority', now)).toBe(true)
      expect(r.session.authority!.isSealed('uses', 'ledger', now)).toBe(true)
    }
    await expect(world.alice.register({ ref: other })).rejects.toThrow('registration refused: AUTHORITY_SEALED')
  })

  it('refuses a genesis whose lane Chronolog does not implement, or whose finality is for another lane', () => {
    const genesis = (domain: object) => () => buildLogGenesis({ creator: aliceId, createdAtMs: 100, finality: ownersPolicy,
      domains: [{ domain: 'ledger', topics: ['ledger', 'effects'], ...domain }] })
    expect(genesis({})().genesis.domains[0]!.finality.verifier).toBe('anchor-quorum')
    expect(genesis({ lane: 'other' })).toThrow('DOMAIN_LANE_INVALID')
    // A lane settled in batches takes a policy that signs batches, not the owner's that closes a cut
    expect(genesis({ lane: 'settled-sequence' })).toThrow('DOMAIN_LANE_FINALITY_MISMATCH')
  })

  it('fails closed on a replica without the authority facts, until they reach it peer to peer', async () => {
    const world = await openPurchase()
    const fresh = await openLedger({ genesis: world.genesis, identity: identity(3), now: () => world.clock.t })
    await fresh.putModule(DOCUMENT_SOURCE)
    await failsClosed(fresh, 'INTERPRETER_UNREGISTERED')
    await reconcilePeerSessions(world.alice.session, fresh.session)
    expect(fresh.registrationRefusal()).toBeNull()
    expect(await fresh.read()).toEqual(await world.alice.read())
  })

  it('stops every replica when the interpreter is rotated to one it does not run or delisted; a writer can do neither', async () => {
    const world = await openPurchase({ seal: false })
    const steps = [[{ ref: other }, 'INTERPRETER_UNSUPPORTED'], [{}, null]] as const
    await expect(world.bob.register({ ref: other })).rejects.toThrow('registration refused: AUTHORITY_UNAUTHORIZED')
    for (const [change, refusal] of steps) {
      world.clock.t += 1
      await world.alice.register({ ...change, seal: false })
      await world.sync()
      for (const r of world.replicas) {
        expect(r.registrationRefusal()).toBe(refusal)
        if (refusal) await failsClosed(r, refusal)
      }
    }
    world.clock.t += 1
    expect(await world.alice.session.submitAuthority([{ relation: 'domain_uses', domain: 'ledger', uses: STANDARD_USES }])).toMatchObject({ ok: true })
    await world.sync()
    for (const r of world.replicas) await failsClosed(r, 'INTERPRETER_UNLISTED')
  })

  it('takes a log not made for it: final cuts from before the registration are not final here, later ones are', async () => {
    const clock = { t: 100 }
    const { genesis, facts } = buildLogGenesis({ creator: aliceId, createdAtMs: clock.t, grants: [],
      finality: { signers: { keys: [aliceId.publicKeyHex] }, slackMs: 1000, intervalMs: 0 },
      domains: [{ domain: 'ledger', topics: ['ledger', 'effects', 'document'], isDefaultDomain: true, factFuel: LEDGER_FACT_FUEL }] })
    const r = await openLedger({ genesis, identity: aliceId, now: () => clock.t })
    await r.session.ingestPeerFacts('authority', facts)
    await failsClosed(r, 'INTERPRETER_UNREGISTERED')
    await r.bindModule({ domain: 'ledger', topic: 'document', source: DOCUMENT_SOURCE })
    clock.t += 1
    await r.session.authorCommand({ domain: 'ledger', topic: 'document', command: 'append', input: { text: 'Before the ledger.' } })
    const settle = async () => { for (const ms of [0, 1010, 0]) { clock.t += ms; await r.session.publishAnchors() } }
    await settle()
    const cut = r.session.finality('ledger').finalThroughMs!
    expect(cut).not.toBeNull()
    clock.t += 1
    await r.register()
    await r.bind(purchase({ logId: fromHex(genesis.logId), domainId: 'ledger', authorityCutMs: 1n }, keySigner(aliceId), keySigner(bobId)).genesis)
    expect(r.registrationRefusal()).toBeNull()
    expect(r.registrationRefusal(cut)).toBe('INTERPRETER_UNREGISTERED')
    expect(await r.readFinal()).toEqual({ kind: 'pending', reason: 'unregistered-at-cut' })
    expect(await r.exportCheckpoint()).toBeNull()
    await settle(); await settle()
    expect((await r.readFinal()).kind).toBe('final')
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

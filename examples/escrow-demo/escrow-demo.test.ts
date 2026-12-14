import { describe, expect, it } from 'vitest'
import { sha256, toHex, utf8, type DomainDeclaration } from '@chronolog-ledger/core'
import {
  CRL_REGISTRY_ENTRY, createLedgerLog, declarationRefusal, installLedgerCheckpoint, ledgerKey, LedgerSession, loadLedgerContent,
  openCheckpointReplica, reconcilePeerSessions,
} from '@chronolog-ledger/runtime'
import {
  aliceId, bobId, declarations, DOCUMENT_SOURCE, identity, documentDigest, draftAgreement, edit, fund, notaryId, notaryOnly, openPurchase,
  ownersPolicy, readDocument, runEscrowDemo, spend,
} from './escrow-demo.js'

describe('escrow on a hostless page log', () => {
  it.each(['Release', 'Refund'] as const)('%s: provisional at once with its payout released in the same fact, final on both replicas from the owners\' anchors', async branch => {
    const run = await runEscrowDemo(branch)
    const { world, agreement, document, provisional, final, intention, effectId } = run
    // Alice's and Bob's log keys are their ledger keys
    expect(aliceId.publicKeyHex).toBe(toHex(ledgerKey(1)))
    expect(bobId.publicKeyHex).toBe(toHex(ledgerKey(2)))
    // The agreement signs the merged document both drafted; a later edit changed the document only
    expect(document.paragraphs.map(p => p.text)).toHaveLength(2)
    expect(agreement.core.documentDigest).toEqual(documentDigest(document))
    expect(run.after.paragraphs.at(-1)).toMatchObject({ author: bobId.publicKeyHex, text: 'Please deliver on Friday.' })
    expect(provisional).toMatchObject({ status: 'provisional', finalRelease: null,
      release: { effectId, destination: 'payouts', topic: branch === 'Release' ? 'escrow.released' : 'escrow.refunded' } })
    expect(intention.payload).toMatchObject({ amount: '100',
      beneficiary: toHex(branch === 'Release' ? world.p.seller : world.p.buyer) })
    expect(final).toMatchObject({ alice: 'final', bob: 'final', release: { effectId, payload: intention.payload } })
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
    expect(world.alice.session.finality('escrow').waitingOn).toEqual([bobId.publicKeyHex])
    await world.settle()
    for (const r of [world.alice, world.bob]) expect(r.status(funded.result.factId)).toBe('final')
  })

  it('refunds only from the deadline on and releases only before it, leaving the escrow as it was', async () => {
    const world = await openPurchase()
    const { agreement } = await draftAgreement(world)
    const { init, result } = await fund(world, agreement)
    expect(result.outcome).toBe('accepted')
    expect(agreement.core.deadlineMs).toBe(500n)
    const before = await world.alice.read()
    expect(await spend(world, agreement, init, 'Refund', 499)).toMatchObject({ outcome: 'escrow:refund_unauthorized_or_early', effects: [] })
    expect(await spend(world, agreement, init, 'Release', 500)).toMatchObject({ outcome: 'escrow:expired', effects: [] })
    expect(await world.alice.read()).toEqual(before)
    const refund = await spend(world, agreement, init, 'Refund', 500)
    expect(refund).toMatchObject({ outcome: 'accepted' })
    expect(refund.effects).toHaveLength(1)
  })

  it('refuses a double spend: sequentially on one replica, and concurrently on two, where both converge on the earlier spend', async () => {
    const world = await openPurchase()
    const { alice, bob } = world
    const { agreement } = await draftAgreement(world)
    const { init } = await fund(world, agreement)
    await world.sync()
    // Concurrently: Alice's replica releases at 300; Bob's, not yet in sync, relays a refund Alice signed, at 500.
    const release = await spend(world, agreement, init, 'Release', 300, alice)
    const refund = await spend(world, agreement, init, 'Refund', 500, bob)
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
    expect(await spend(world, agreement, init, 'Refund', 600)).toMatchObject({ outcome: 'object:already_consumed', effects: [] })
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
    expect(world.alice.session.finality('escrow').policy).toMatchObject({ keys: [notaryId.publicKeyHex], quorum: 1 })
  })
})

describe('checkpoints', () => {
  it('starts a fresh replica from an owner-signed checkpoint of the final escrow, and refuses one signed by a writer', async () => {
    const world = await openPurchase()
    const { agreement } = await draftAgreement(world)
    const { init } = await fund(world, agreement)
    const paid = await spend(world, agreement, init, 'Release', 300)
    await world.sync()
    await world.settle()
    expect(world.alice.status(paid.factId)).toBe('final')
    const open = async () => {
      const replica = await openCheckpointReplica({ genesis: world.genesis, identity: identity(3, 'carol'), now: () => world.clock.t, declarations: world.pins })
      await replica.putModule(DOCUMENT_SOURCE)
      return replica
    }
    // Bob is a writer: his claim is not one a replica installs
    const refused = await installLedgerCheckpoint(world.alice, await open(), bobId)
    expect(refused).toMatchObject({ installed: [], refused: [{ domain: 'escrow', reason: 'CHECKPOINT_CLAIMER_UNTRUSTED' }] })
    const carol = await open()
    const installed = await installLedgerCheckpoint(world.alice, carol, aliceId)
    expect(installed).toMatchObject({ installed: ['escrow'], refused: [] })
    expect(carol.session.heldFacts('escrow')).toBeNull()
    expect(carol.session.checkpointBaseOf('escrow')?.throughMs).toBe(world.alice.session.finality('escrow').finalThroughMs)
    const [mine, theirs] = [await world.alice.readFinal(), await carol.readFinal()]
    expect(theirs.kind === 'final' && theirs.value).toEqual(mine.kind === 'final' && mine.value)
    expect(await carol.finalRelease(paid.effects[0]!)).toEqual(await world.alice.finalRelease(paid.effects[0]!))
    // Later facts reach it peer to peer
    await reconcilePeerSessions(world.alice.session, carol.session)
    expect(await carol.read()).toEqual(await world.alice.read())
  })
})

describe('domain declarations: a replica follows each domain only as declared', () => {
  const { genesis } = createLedgerLog({ creator: aliceId, createdAtMs: 100, settlement: ownersPolicy,
    domains: [{ domain: 'collab', label: 'public', isDefaultDomain: false, topics: ['document'] }] })
  const interpreterSha256 = toHex(CRL_REGISTRY_ENTRY.ref)
  const refusal = (pins: readonly DomainDeclaration[], registry = [CRL_REGISTRY_ENTRY]) =>
    declarationRefusal({ genesis, declarations: pins, registry, ledgerDomain: 'escrow', interpreterSha256 })
  const [escrow, collab] = declarations(ownersPolicy) as [DomainDeclaration, DomainDeclaration]

  it('accepts the honest declarations: both domains authored order, final by the owners\' anchors', () => {
    expect(escrow).toMatchObject({ lane: 'authored-order', finality: { kind: 'anchor-quorum' }, interpreters: ['crl'] })
    expect(refusal([escrow, collab])).toBeNull()
  })

  it('refuses an undeclared or doubly declared domain', () => {
    expect(refusal([escrow])).toBe('DOMAIN_UNDECLARED:collab')
    expect(refusal([escrow, collab, collab])).toBe('DECLARATION_DUPLICATE:collab')
  })

  it('refuses a finality verifier it does not implement, and a lane a page log does not run', () => {
    const committee = { members: [] }
    expect(refusal([{ ...escrow, lane: 'settled-sequence', finality: { kind: 'bft-qc', committee } }, collab]))
      .toBe('FINALITY_VERIFIER_UNSUPPORTED:bft-qc')
    const zk: DomainDeclaration = { ...escrow, lane: 'settled-sequence', proofVerifiers: ['test-zk'],
      finality: { kind: 'zk-validity', proofVerifier: 'test-zk', relationId: sha256(utf8('r')) } }
    expect(refusal([zk, collab])).toBe('FINALITY_VERIFIER_UNSUPPORTED:zk-validity')
    expect(refusal([{ ...escrow, lane: 'settled-sequence', finality: { kind: 'none' } }, collab])).toBe('LANE_UNSUPPORTED:escrow')
    // Anchors decide a time cut, so they cannot finalize a settled sequence, and batch verifiers need one (domains.ts).
    expect(refusal([{ ...escrow, lane: 'settled-sequence' }, collab])).toBe('DECLARATION_INVALID:lane')
    expect(refusal([escrow, { ...collab, domainId: 'collab', lane: 'eventual' as never }])).toBe('DECLARATION_INVALID:lane')
    // Malformed verifier parameters are invalid before they are unsupported
    const settled = (finality: DomainDeclaration['finality']) =>
      refusal([{ ...escrow, lane: 'settled-sequence', proofVerifiers: ['test-zk'], finality }, collab])
    expect(settled({ kind: 'sequencer', sequencer: new Uint8Array(31) })).toBe('DECLARATION_INVALID:finality')
    expect(settled({ kind: 'sequencer', sequencer: new Uint8Array(32) })).toBe('FINALITY_VERIFIER_UNSUPPORTED:sequencer')
    expect(settled({ kind: 'optimistic', challengeWindowMs: -1n, proofVerifier: 'test-zk' })).toBe('DECLARATION_INVALID:finality')
    expect(settled({ kind: 'optimistic', challengeWindowMs: 0n, proofVerifier: 'test-zk' })).toBe('FINALITY_VERIFIER_UNSUPPORTED:optimistic')
    expect(settled({ kind: 'external-anchor', system: '', proofVerifier: 'test-zk' })).toBe('DECLARATION_INVALID:finality')
    expect(settled({ kind: 'zk-validity', proofVerifier: 'test-zk', relationId: new Uint8Array(3) })).toBe('DECLARATION_INVALID:finality')
  })

  it('refuses a declared finality that is not the one Chronolog applies to the domain', () => {
    expect(refusal([escrow, { ...collab, finality: { kind: 'anchor-quorum', policy: notaryOnly } }])).toBe('DECLARATION_MISMATCH:collab')
    expect(refusal([{ ...escrow, finality: { kind: 'none' } }, collab])).toBe('DECLARATION_MISMATCH:escrow')
    const roles = { signers: { roles: ['owner' as const] }, slackMs: 1000 }
    expect(refusal([escrow, { ...collab, finality: { kind: 'anchor-quorum', policy: roles } }])).toBe('DECLARATION_INVALID:finality')
  })

  it('refuses an unregistered interpreter and a ledger domain whose interpreter is not the one it runs', () => {
    expect(refusal([escrow, collab], [])).toBe('DECLARATION_INVALID:unregistered')
    expect(refusal([escrow, collab], [{ ...CRL_REGISTRY_ENTRY, ref: sha256(utf8('other interpreter')) }])).toBe('INTERPRETER_UNSUPPORTED')
    expect(refusal([{ ...escrow, interpreters: [] }, collab])).toBe('INTERPRETER_UNSUPPORTED')
  })

  it('opens a replica only under declarations it can follow', async () => {
    const content = await loadLedgerContent()
    await expect(LedgerSession.open({ genesis, identity: bobId, content, declarations: [escrow] })).rejects.toThrow('DOMAIN_UNDECLARED:collab')
    const zk: DomainDeclaration = { ...collab, lane: 'settled-sequence', proofVerifiers: ['test-zk'],
      finality: { kind: 'zk-validity', proofVerifier: 'test-zk', relationId: sha256(utf8('r')) } }
    await expect(LedgerSession.open({ genesis, identity: bobId, content, declarations: [escrow, zk] }))
      .rejects.toThrow('FINALITY_VERIFIER_UNSUPPORTED:zk-validity')
    const replica = await LedgerSession.open({ genesis, identity: bobId, content, declarations: [escrow, collab] })
    expect(replica.domain).toBe('escrow')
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

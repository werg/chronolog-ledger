import { describe, expect, it } from 'vitest'
import { sha256, toHex, utf8, type DomainRecord } from '@chronolog-ledger/core'
import {
  CRL_REGISTRY_ENTRY, createLedgerLog, declarationRefusal, domainRecordTopic, genesisDomainRecords, registryTopic, installLedgerCheckpoint, ledgerKey,
  LedgerSession, loadLedgerContent, openCheckpointReplica, reconcilePeerSessions,
} from '@chronolog-ledger/runtime'
import {
  aliceId, bobId, DOCUMENT_SOURCE, identity, documentDigest, draftAgreement, edit, fund, notaryId, notaryOnly, openPurchase,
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
      const replica = await openCheckpointReplica({ genesis: world.genesis, identity: identity(3, 'carol'), now: () => world.clock.t })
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

describe('domain records: a replica follows each domain only as its record states', () => {
  const { genesis } = createLedgerLog({ creator: aliceId, createdAtMs: 100, settlement: ownersPolicy,
    domains: [{ domain: 'collab', label: 'public', isDefaultDomain: false, topics: ['document'] }] })
  const interpreterSha256 = toHex(CRL_REGISTRY_ENTRY.ref)
  const refusal = (records: readonly DomainRecord[], registry = [CRL_REGISTRY_ENTRY]) =>
    declarationRefusal({ genesis, records, registry, ledgerDomain: 'escrow', interpreterSha256 })
  const [escrow, collab] = genesisDomainRecords(genesis) as [DomainRecord, DomainRecord]
  const hex32 = (s: string) => toHex(sha256(utf8(s)))

  it('accepts the honest records: both domains authored order, final by the owners\' anchors', () => {
    expect(escrow).toMatchObject({ domain: 'escrow', topics: ['ledger', 'effects'], isDefaultDomain: true, lane: 'authored-order',
      finality: { verifier: 'anchor-quorum', policy: ownersPolicy }, interpreters: ['crl'] })
    expect(refusal([escrow, collab])).toBeNull()
    // Disclosure has no genesis counterpart at a20f857a; Chronolog's default fact fuel may be stated
    expect(refusal([{ ...escrow, privacy: { ...escrow.privacy, disclosure: { exports: 'none' } }, factFuel: 1_000_000 }, collab])).toBeNull()
  })

  it('refuses an undeclared or doubly declared domain', () => {
    expect(refusal([escrow])).toBe('DOMAIN_UNDECLARED:collab')
    expect(refusal([escrow, collab, collab])).toBe('DECLARATION_DUPLICATE:collab')
  })

  it('refuses a finality verifier it does not implement, and a lane a page log does not run', () => {
    expect(refusal([{ ...escrow, lane: 'settled-sequence', finality: { verifier: 'bft-qc', committeeConfigHash: hex32('c') } }, collab]))
      .toBe('FINALITY_VERIFIER_UNSUPPORTED:bft-qc')
    const zk: DomainRecord = { ...escrow, lane: 'settled-sequence', proofVerifiers: ['test-zk'],
      finality: { verifier: 'zk-validity', proofVerifier: 'test-zk', relationId: hex32('r') } }
    expect(refusal([zk, collab])).toBe('FINALITY_VERIFIER_UNSUPPORTED:zk-validity')
    expect(refusal([{ ...escrow, lane: 'settled-sequence', finality: { verifier: 'anchor-quorum', policy: 'none' } }, collab]))
      .toBe('LANE_UNSUPPORTED:escrow')
    // Anchors decide a time cut, so they cannot finalize a settled sequence, and batch verifiers need one (domains.ts).
    expect(refusal([{ ...escrow, lane: 'settled-sequence' }, collab])).toBe('DECLARATION_INVALID:lane')
    expect(refusal([escrow, { ...collab, lane: 'eventual' as never }])).toBe('DECLARATION_INVALID:lane')
    // Malformed verifier parameters are invalid before they are unsupported
    const settled = (finality: DomainRecord['finality']) =>
      refusal([{ ...escrow, lane: 'settled-sequence', proofVerifiers: ['test-zk'], finality }, collab])
    expect(settled({ verifier: 'sequencer', sequencer: hex32('s').slice(2) })).toBe('DECLARATION_INVALID:finality')
    expect(settled({ verifier: 'sequencer', sequencer: hex32('s') })).toBe('FINALITY_VERIFIER_UNSUPPORTED:sequencer')
    expect(settled({ verifier: 'optimistic', challengeWindowMs: -1, proofVerifier: 'test-zk' })).toBe('DECLARATION_INVALID:finality')
    expect(settled({ verifier: 'optimistic', challengeWindowMs: 0, proofVerifier: 'test-zk' })).toBe('FINALITY_VERIFIER_UNSUPPORTED:optimistic')
    expect(settled({ verifier: 'external-anchor', system: '', proofVerifier: 'test-zk' })).toBe('DECLARATION_INVALID:finality')
    expect(settled({ verifier: 'zk-validity', proofVerifier: 'test-zk', relationId: 'ab' })).toBe('DECLARATION_INVALID:finality')
    expect(refusal([{ ...escrow, finality: { verifier: 'anchor-quorum', policy: { signers: {} } as never } }, collab]))
      .toBe('DECLARATION_INVALID:finality')
  })

  it('refuses a record that states the domain otherwise than the genesis Chronolog applies', () => {
    expect(refusal([escrow, { ...collab, finality: { verifier: 'anchor-quorum', policy: notaryOnly } }])).toBe('DECLARATION_MISMATCH:collab')
    expect(refusal([{ ...escrow, finality: { verifier: 'anchor-quorum', policy: 'none' } }, collab])).toBe('DECLARATION_MISMATCH:escrow')
    // The record lives in the authority domain, so signers by role are valid, but not these signers
    const roles = { signers: { roles: ['owner' as const] }, slackMs: 1000 }
    expect(refusal([escrow, { ...collab, finality: { verifier: 'anchor-quorum', policy: roles } }])).toBe('DECLARATION_MISMATCH:collab')
    expect(refusal([escrow, { ...collab, topics: ['document', 'chat'] }])).toBe('DECLARATION_MISMATCH:collab')
    expect(refusal([escrow, { ...collab, isDefaultDomain: true }])).toBe('DECLARATION_MISMATCH:collab')
    expect(refusal([{ ...escrow, factFuel: 2_000_000 }, collab])).toBe('DECLARATION_MISMATCH:escrow')
    expect(refusal([escrow, { ...collab, privacy: { ...collab.privacy, content: { group: 'g' } } }])).toBe('DECLARATION_MISMATCH:collab')
    expect(refusal([escrow, { ...collab, privacy: { ...collab.privacy, authorTime: 'sealed' } }])).toBe('DECLARATION_MISMATCH:collab')
    expect(refusal([escrow, { ...collab, privacy: { ...collab.privacy, hostView: 'opaque' } }])).toBe('DECLARATION_MISMATCH:collab')
  })

  it('refuses an unregistered interpreter and a ledger domain whose interpreter is not the one it runs', () => {
    expect(refusal([escrow, collab], [])).toBe('DECLARATION_INVALID:unregistered')
    expect(refusal([escrow, collab], [{ ...CRL_REGISTRY_ENTRY, ref: sha256(utf8('other interpreter')) }])).toBe('INTERPRETER_UNSUPPORTED')
    expect(refusal([{ ...escrow, interpreters: [] }, collab])).toBe('INTERPRETER_UNSUPPORTED')
  })
})

describe('domain records in the authority domain', () => {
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

  it('declared and sealed by the owner right after genesis, they let every replica follow the log', async () => {
    const world = await openPurchase()
    for (const r of world.replicas) {
      expect(r.declarationRefusal()).toBeNull()
      for (const topic of [domainRecordTopic('escrow'), domainRecordTopic('collab'), registryTopic(CRL_REGISTRY_ENTRY)])
        expect(r.session.authority!.isSealed('bind', topic, world.clock.t + 1)).toBe(true)
    }
    const { agreement } = await draftAgreement(world)
    expect((await fund(world, agreement)).result.outcome).toBe('accepted')
  })

  it('a replica that syncs peer to peer refuses a log with an undeclared domain until its record arrives', async () => {
    const world = await openPurchase({ records: [] })
    for (const r of world.replicas) await failsClosed(r, 'DOMAIN_UNDECLARED:escrow')
    await world.alice.declare(genesisDomainRecords(world.genesis).slice(0, 1))
    await world.sync()
    for (const r of world.replicas) await failsClosed(r, 'DOMAIN_UNDECLARED:collab')
    // A fresh replica that has not synced the authority domain holds no record
    const fresh = await LedgerSession.open({ genesis: world.genesis, identity: identity(3, 'carol'), content: await loadLedgerContent() })
    await failsClosed(fresh, 'DOMAIN_UNDECLARED:escrow')
    await expect(world.bob.submit({ intent: null as never, keys: [] }, { commandId: 'y' })).rejects.toThrow('DOMAIN_UNDECLARED:collab')
    // Bob is a writer: his record of the domain is not one Chronolog accepts
    await expect(world.bob.declare(genesisDomainRecords(world.genesis).slice(1))).rejects.toThrow('declaration refused: AUTHORITY_UNAUTHORIZED')
    await world.sync()
    await failsClosed(world.bob, 'DOMAIN_UNDECLARED:collab')
    // The owner's record reaches Bob's replica peer to peer, and then it follows the log
    await world.alice.declare(genesisDomainRecords(world.genesis).slice(1))
    expect(world.bob.declarationRefusal()).toBe('DOMAIN_UNDECLARED:collab')
    await world.sync()
    expect(world.bob.declarationRefusal()).toBeNull()
    const { agreement } = await draftAgreement(world)
    expect((await fund(world, agreement)).result.outcome).toBe('accepted')
  })

  it('a sealed record cannot be changed; an unsealed one changed against the genesis stops every replica', async () => {
    const sealed = await openPurchase()
    const [escrowRecord, collabRecord] = sealed.records as [DomainRecord, DomainRecord]
    const changed: DomainRecord = { ...collabRecord, finality: { verifier: 'anchor-quorum', policy: notaryOnly } }
    await expect(sealed.alice.declare([changed])).rejects.toThrow('declaration refused: AUTHORITY_SEALED')
    await sealed.sync()
    expect(sealed.bob.declarationRefusal()).toBeNull()

    const open = await openPurchase({ seal: false })
    await open.alice.declare([changed])
    await open.sync()
    for (const r of open.replicas) await failsClosed(r, 'DECLARATION_MISMATCH:collab')
    // A binding of a record topic that is not a record carries none
    await open.alice.declare([collabRecord])
    await open.alice.bindModule({ domain: 'escrow', topic: domainRecordTopic('escrow'), source: DOCUMENT_SOURCE, config: escrowRecord })
    await open.sync()
    await failsClosed(open.bob, 'DECLARATION_INVALID:carrier')
  })

  it('registry entries are records too: a missing or foreign entry fails closed, a writer\'s is refused, a sealed one is fixed', async () => {
    const other = { ...CRL_REGISTRY_ENTRY, ref: sha256(utf8('other interpreter')) }
    const world = await openPurchase({ registry: [], seal: false })
    for (const r of world.replicas) await failsClosed(r, 'DECLARATION_INVALID:unregistered')
    await expect(world.bob.declare([], { registry: [CRL_REGISTRY_ENTRY] })).rejects.toThrow('declaration refused: AUTHORITY_UNAUTHORIZED')
    await world.alice.declare([], { registry: [other] })
    await world.sync()
    for (const r of world.replicas) await failsClosed(r, 'INTERPRETER_UNSUPPORTED')
    // The owner's entry for the interpreter this replica runs, sealed: then nobody changes it
    await world.alice.declare([], { registry: [CRL_REGISTRY_ENTRY], seal: true })
    await world.sync()
    expect(world.bob.declarationRefusal()).toBeNull()
    await expect(world.alice.declare([], { registry: [other] })).rejects.toThrow('declaration refused: AUTHORITY_SEALED')
    const { agreement } = await draftAgreement(world)
    expect((await fund(world, agreement)).result.outcome).toBe('accepted')
  })

  it('a final cut no record covers yet is not final here; once the cut passes the records it is', async () => {
    const world = await openPurchase({ records: [], registry: [] })
    // The domains go final over the document edits while nothing is recorded
    await edit(world.alice, 'Purchase one desk for 100 TEST_USD.', 110)
    await world.sync()
    await world.settle()
    const cut = world.alice.session.finality('escrow').finalThroughMs
    expect(cut).not.toBeNull()
    await world.alice.declare(undefined, { seal: true })
    await world.sync()
    for (const r of world.replicas) {
      expect(r.declarationRefusal()).toBeNull()
      expect(r.declarationRefusal(cut!)).toBe('DOMAIN_UNDECLARED:escrow')
      expect(await r.readFinal()).toEqual({ kind: 'pending', reason: 'undeclared-at-cut' })
      expect(await r.exportCheckpoint()).toBeNull()
      expect(await r.finalRelease('00'.repeat(32))).toBeNull()
    }
    await world.settle()
    expect(world.alice.session.finality('escrow').finalThroughMs).toBeGreaterThan(cut!)
    for (const r of world.replicas) expect((await r.readFinal()).kind).toBe('final')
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

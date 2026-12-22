import { describe, expect, it } from 'vitest'
import { admitAs, createLogIdentity, reconcilePeerSessions } from '@chronolog/peer-session'
import { fromHex, sha256, toHex, utf8 } from '@chronolog-ledger/core'
import { capture, deposit, ESCROW_REF, freshOutput, hold, keySigner, pay, placeHold, signTransition, type IntentPlan, type Signer } from '@chronolog-ledger/kit'
import { capability, owned, purchase } from '@chronolog-ledger/kit/testing'
import { createLedgerLog, LEDGER_DOMAIN, LEDGER_GAS_LIMIT, LedgerSession, transitionPayload } from './ledger-session.js'
import { applicationEffectId, isVerifiedEffectRelease } from '@chronolog/peer-session/effects'

const SLACK = 1_000

async function setup(predicates: 'reference' | 'wasm' = 'wasm') {
  const clock = { t: 100 }
  const owner = createLogIdentity()
  const peer = createLogIdentity()
  // Trust model: the ledger domain is final when both owners' anchors close a window; no notary.
  const { genesis, facts } = createLedgerLog({ creator: owner, createdAtMs: clock.t,
    finality: { signers: { roles: ['owner', 'admin'] }, slackMs: SLACK, intervalMs: 0 },
    initialAuthority: admitAs(peer.publicKeyHex, 'admin') })
  const a = await LedgerSession.open({ genesis, identity: owner, now: () => clock.t })
  const b = await LedgerSession.open({ genesis, identity: peer, now: () => clock.t })
  await a.session.ingestPeerFacts('authority', facts)
  // One key per person: the log identity signs facts and intents
  const buyer = keySigner(owner), seller = keySigner(peer)
  const p = purchase({ logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN, authorityCutMs: 1n }, buyer, seller, { coins: 2 })
  await a.bind({ ...p.genesis, programs: [...p.genesis.programs, hold] }, { config: a.config({ predicates }) })
  await reconcilePeerSessions(a.session, b.session)
  const deal = p.agree(sha256(utf8('Purchase one desk for 100 TEST_USD.')))
  // Each signer lists what it holds, then, once the window has passed, closes it (docs/FINALITY.md)
  const round = async (ms: number) => {
    clock.t += ms
    for (const s of [a, b]) await s.session.publishAnchors()
    await reconcilePeerSessions(a.session, b.session)
  }
  const settle = async () => { await round(0); await round(SLACK + 10); await round(0) }
  const sign = (plan: IntentPlan, others: readonly Signer[] = []) => signTransition(p.ledger, plan, [buyer, seller, ...others])
  const submit = (plan: IntentPlan, commandId: string, authorTimeMs: number) => {
    clock.t = Math.max(clock.t, authorTimeMs)
    return a.submit(sign(plan), { commandId, authorTimeMs })
  }
  const lock = p.lock(p.coins[0]!, deal), escrowed = freshOutput(sign(lock).intent.body, 0)
  return { clock, a, b, p, deal, settle, owner, sign, submit, lock, escrowed }
}

describe('the ledger on a page log', () => {
  it('funds and releases an escrow provisionally, releases its effect in the same fact, and turns final on both replicas', async () => {
    const { a, b, p, deal, settle, owner, submit, lock, escrowed } = await setup()
    // The genesis reads before any transition commits it to the tree
    expect(await a.object(toHex(p.coins[0]!.objectId))).toEqual(p.coins[0])
    expect(await a.objects()).toHaveLength(2)
    expect(await a.session.query(LEDGER_DOMAIN, 'ledger', { query: 'programs' })).toContain(toHex(ESCROW_REF[1]))
    const funded = await submit(lock, 'fund-1', 200)
    expect(funded, funded.detail).toMatchObject({ outcome: 'accepted', effects: [] })
    // Provisional at once: no wait for finality
    expect(a.status(funded.factId)).toBe('provisional')
    expect(await a.object(toHex(escrowed.objectId))).toMatchObject({ ownership: { kind: 'sharedByPredicate' }, resources: [deal.deal.asset] })

    const released = await submit(p.settle(escrowed, deal, 'Release'), 'release-1', 300)
    expect(released, released.detail).toMatchObject({ outcome: 'accepted' })
    // The id Chronolog's `ctx.effectId` gave the effect is the one a verifier without a session derives
    const request = { logId: a.session.logId, topic: 'application', partition: 'public', author: owner.publicKeyHex, commandId: 'release-1' } as const
    expect(released.effects).toEqual([applicationEffectId(request, toHex(escrowed.objectId) + ':0')])
    const effectId = released.effects[0]!
    const intention = await a.intention(effectId)
    expect(intention).toMatchObject({ id: effectId, topic: 'ledger.consumed', payload: { objectId: toHex(escrowed.objectId),
      outputs: [{ owner: toHex(p.seller.principalId), resources: [{ quantity: '100' }] }] } })
    expect(await a.provisionalRelease(effectId)).toMatchObject({ effectId, destination: 'payouts', topic: 'ledger.consumed' })
    expect(await a.finalRelease(effectId)).toBeNull()

    await settle()
    for (const s of [a, b]) {
      expect(s.status(funded.factId)).toBe('final')
      expect(s.status(released.factId)).toBe('final')
      const release = await s.finalRelease(effectId)
      expect(isVerifiedEffectRelease(release)).toBe(true)
      expect(release!.record).toMatchObject({ effectId, payload: intention!.payload })
      const final = await s.readFinal()
      expect(final.kind).toBe('final')
    }
    expect(await b.read()).toEqual(await a.read())
  })

  it('refuses a second spend of a consumed escrow and a forged signature, leaving the state as it was', async () => {
    const { clock, a, p, deal, sign, submit, lock, escrowed } = await setup()
    expect((await submit(lock, 'fund-1', 200)).outcome).toBe('accepted')
    expect((await submit(p.settle(escrowed, deal, 'Release'), 'release-1', 300)).outcome).toBe('accepted')
    const before = await a.read()
    expect(await submit(p.settle(escrowed, deal, 'Refund'), 'refund-1', 600)).toMatchObject({ outcome: 'object:already_consumed', effects: [] })

    // A second coin, the buyer's signature replaced by one of the seller's
    const other = sign(p.lock(p.coins[1]!, deal)), theirs = sign({ ...p.lock(p.coins[1]!, deal), signers: [p.seller.principalId] })
    clock.t = 700
    expect((await a.submit({ ...other, intent: { ...other.intent, signatures: theirs.intent.signatures } }, { commandId: 'fund-2', authorTimeMs: 700 })).outcome)
      .toBe('auth:invalid_signature')
    expect(await a.read()).toEqual(before)
  })

  it('refuses the whole fact when its release names the wrong payload, so no effect is decided without its transition', async () => {
    const { clock, a, p, deal, owner, sign, submit, lock, escrowed } = await setup()
    expect((await submit(lock, 'fund-1', 200)).outcome).toBe('accepted')
    const before = await a.read()
    const input = transitionPayload(sign(p.settle(escrowed, deal, 'Release')))
    const effectId = applicationEffectId({ logId: a.session.logId, topic: 'application', partition: 'public', author: owner.publicKeyHex,
      commandId: 'release-1' }, toHex(escrowed.objectId) + ':0')
    clock.t = 300
    const res = await a.session.authorCommand({ domain: LEDGER_DOMAIN, topic: 'ledger', command: 'transition', input, commandId: 'release-1',
      authorTimeMs: 300, gasLimit: LEDGER_GAS_LIMIT,
      more: [{ topic: 'effects', command: 'release', input: { command: 'release', arguments: { effectId, payloadDigest: 'ab'.repeat(32), destination: 'payouts' } } }] })
    expect(res.provisionalOutcomes.map(o => o.reason ?? o.status)).toEqual(['ATOMIC_FACT_ROLLED_BACK', 'effect_payload_mismatch'])
    expect(await a.read()).toEqual(before)
    expect(await a.provisionalRelease(effectId)).toBeNull()
  })

  it('decides an escrow alike on the pinned wasm interpreter (the default) and the reference evaluator', async () => {
    const seen = []
    for (const predicates of ['wasm', 'reference'] as const) {
      const { a, p, deal, submit, lock, escrowed } = await setup(predicates)
      expect((await submit(lock, 'fund-1', 200)).outcome).toBe('accepted')
      // Refund before the deadline: the predicate refuses, with the same code on both
      expect((await submit(p.settle(escrowed, deal, 'Refund'), 'early-1', 300)).outcome).toBe('predicate:rejected(1007)')
      const released = await submit(p.settle(escrowed, deal, 'Release'), 'release-1', 301)
      expect(released.outcome).toBe('accepted')
      seen.push(((await a.intention(released.effects[0]!))!.payload as { outputs: { resources: object[] }[] }).outputs.map(o => o.resources.length))
    }
    expect(seen).toEqual([[1], [1]])
  })

  it('pays between accounts and settles a hold, final on both replicas', async () => {
    const { p, a, b, submit, sign, settle } = await setup()
    const usd = toHex(p.usd.resourceId), [buyer, seller] = [p.buyer, p.seller].map(s => toHex(s.principalId)) as [string, string]
    const terms = { from: p.buyer.principalId, to: p.seller.principalId, resourceId: p.usd.resourceId }
    expect((await submit(deposit(p.coins[0]!, p.buyer.principalId), 'deposit-1', 200)).outcome).toBe('accepted')
    // Two payments signed before either was sent
    const plans = [pay({ ...terms, amount: 10n }), pay({ ...terms, amount: 10n })]
    for (const [i, plan] of plans.entries()) expect((await submit(plan, 'pay-' + i, 210 + i)).outcome).toBe('accepted')
    expect((await submit(pay({ ...terms, amount: 81n }), 'pay-9', 220)).outcome).toBe('account:insufficient')
    const place = placeHold({ ...terms, amount: 30n, expiresMs: 100_000n }), held = freshOutput(sign(place).intent.body, 0)
    expect((await submit(place, 'hold-1', 230)).outcome).toBe('accepted')
    const box = (await a.object(toHex(held.objectId)))!
    expect((await submit(capture(box, { payer: terms.from, payee: terms.to, expiresMs: 100_000n }, 25n), 'capture-1', 240)).outcome).toBe('accepted')
    await settle()
    for (const s of [a, b]) {
      expect(await s.balances(buyer)).toEqual(new Map([[usd, 55n]]))
      expect(await s.balances(seller)).toEqual(new Map([[usd, 45n]]))
      expect((await s.readFinal()).kind).toBe('final')
    }
  })

  it('takes a capability grant and its use as ordinary facts', async () => {
    const { p, a, submit, sign } = await setup()
    const grant: IntentPlan = { signers: [p.buyer.principalId], outputs: [{ ownership: owned(p.seller), capability: capability(
      { kind: 'SpendCap', grantor: p.buyer.principalId, resourceIds: [p.usd.resourceId], allowedRecipients: null }) }] }
    const cap = freshOutput(sign(grant).intent.body, 0), coin = p.coins[0]!
    expect((await submit(grant, 'grant-1', 200)).outcome).toBe('accepted')
    const spend: IntentPlan = { signers: [p.seller.principalId], inputs: [{ object: coin }], refs: [cap],
      outputs: [{ ownership: owned(p.seller), resources: coin.resources }] }
    expect((await submit(spend, 'spend-1', 210)).outcome).toBe('auth:missing_owner_signature')
    const uses = [{ capability: cap, spend: coin, resourceId: p.usd.resourceId }]
    expect((await submit({ ...spend, uses }, 'spend-2', 220)).outcome).toBe('accepted')
    expect(await a.object(toHex(coin.objectId))).toBeNull()
  })
})

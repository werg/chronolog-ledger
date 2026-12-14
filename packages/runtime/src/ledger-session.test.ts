import { describe, expect, it } from 'vitest'
import { createLogIdentity, reconcilePeerSessions } from '@chronolog/peer-session'
import { fromHex, toHex } from '@chronolog-ledger/core'
import { createLedgerLog, LEDGER_GAS_LIMIT, LedgerSession, transitionPayload } from './ledger-session.js'
import { effectIds } from './witness.js'
import {
  cash, escrowGenesis, escrowIntent, escrowParties, escrowTransition, hash, outputRef, signedAgreement,
} from './ledger-test-kit.js'

const SLACK = 1_000

async function setup(predicates: 'reference' | 'wasm' = 'reference') {
  const clock = { t: 100 }
  const owner = createLogIdentity({ accountId: 'alice' })
  const peer = createLogIdentity({ accountId: 'bob' })
  // Trust model: the ledger domain is final when both owners' anchors close a window; no notary.
  const { genesis, facts } = createLedgerLog({ creator: owner, createdAtMs: clock.t,
    settlement: { signers: { roles: ['owner', 'admin'] }, slackMs: SLACK, intervalMs: 0 },
    initialAuthority: [{ relation: 'admit', principalHex: peer.publicKeyHex, role: 'admin' }] })
  const a = await LedgerSession.open({ genesis, identity: owner, now: () => clock.t })
  const b = await LedgerSession.open({ genesis, identity: peer, now: () => clock.t })
  await a.session.ingestPeerFacts('authority', facts)
  // The owner records how each domain is run, in the authority domain, and seals the records
  await a.declare(undefined, { seal: true })
  const p = escrowParties(fromHex(genesis.logId))
  await a.bind(escrowGenesis(p, 2), { config: a.config({ predicates }) })
  await reconcilePeerSessions(a.session, b.session)
  const agreement = signedAgreement(p, hash('Purchase one desk for 100 TEST_USD.'))
  // Each signer lists what it holds, then, once the window has passed, closes it (docs/FINALITY.md)
  const round = async (ms: number) => {
    clock.t += ms
    for (const s of [a, b]) await s.session.publishAnchors()
    await reconcilePeerSessions(a.session, b.session)
  }
  const settle = async () => { await round(0); await round(SLACK + 10); await round(0) }
  return { clock, a, b, p, agreement, settle, owner }
}

describe('the ledger on a page log', () => {
  it('funds and releases an escrow provisionally, releases the payout in the same fact, and turns final on both replicas', async () => {
    const { clock, a, b, p, agreement, settle, owner } = await setup()
    const init = escrowIntent(p, agreement, cash(0), { kind: 'Init' })
    // The genesis objects read before any transition commits them to the tree
    expect(await a.object(toHex(cash(0).objectId))).toBeTypeOf('string')
    expect(await a.objects()).toHaveLength(2)
    clock.t = 200
    const funded = await a.submit(escrowTransition(p, init, agreement), { commandId: 'fund-1', authorTimeMs: 200 })
    expect(funded).toMatchObject({ outcome: 'accepted', effects: [] })
    // Provisional at once: no wait for finality
    expect(a.status(funded.factId)).toBe('provisional')
    expect(await a.object(toHex(outputRef(init).objectId))).toBeTypeOf('string')

    const release = escrowIntent(p, agreement, outputRef(init), { kind: 'Release', agreementSignedByBoth: true })
    clock.t = 300
    const released = await a.submit(escrowTransition(p, release, agreement), { commandId: 'release-1', authorTimeMs: 300 })
    expect(released, released.detail).toMatchObject({ outcome: 'accepted' })
    expect(released.effects).toHaveLength(1)
    const [effectId] = released.effects
    // The id Chronolog's `ctx.effectId` gave the payout is the one proof statements bind (witness.ts `effectIds`)
    expect(effectIds([{ slot: 'escrow:' + toHex(outputRef(init).objectId) + ':0', topic: 'escrow.released', payload: null }],
      { logId: a.session.logId, topic: 'application', partition: 'public', author: owner.publicKeyHex, commandId: 'release-1' }))
      .toEqual([effectId])
    const intention = (await a.read()).intentions[effectId!]!
    expect(intention.payload).toMatchObject({ kind: 'escrow.released', beneficiary: toHex(p.seller), amount: '100' })
    expect(await a.provisionalRelease(effectId!)).toMatchObject({ effectId, destination: 'payouts', topic: 'escrow.released' })
    expect(await a.finalRelease(effectId!)).toBeNull()

    await settle()
    for (const s of [a, b]) {
      expect(s.status(funded.factId)).toBe('final')
      expect(s.status(released.factId)).toBe('final')
      expect(await s.finalRelease(effectId!)).toMatchObject({ effectId, payload: intention.payload })
      const final = await s.readFinal()
      expect(final.kind).toBe('final')
    }
    expect(await b.read()).toEqual(await a.read())
  })

  it('refuses a second spend of a consumed escrow and a forged signature, leaving the state as it was', async () => {
    const { clock, a, p, agreement } = await setup()
    const init = escrowIntent(p, agreement, cash(0), { kind: 'Init' })
    clock.t = 200
    expect((await a.submit(escrowTransition(p, init, agreement), { commandId: 'fund-1', authorTimeMs: 200 })).outcome).toBe('accepted')
    const release = escrowIntent(p, agreement, outputRef(init), { kind: 'Release', agreementSignedByBoth: true })
    clock.t = 300
    expect((await a.submit(escrowTransition(p, release, agreement), { commandId: 'release-1', authorTimeMs: 300 })).outcome).toBe('accepted')
    const before = await a.read()

    // The same escrow refunded after release: consumed
    const refund = escrowIntent(p, agreement, outputRef(init), { kind: 'Refund' })
    clock.t = 600
    const second = await a.submit(escrowTransition(p, refund, agreement), { commandId: 'refund-1', authorTimeMs: 600 })
    expect(second).toMatchObject({ outcome: 'object:already_consumed', effects: [] })

    // A second coin funded with the buyer's signature replaced by the seller's
    const other = escrowIntent(p, agreement, cash(1), { kind: 'Init' })
    const forged = escrowTransition(p, other, agreement)
    const swapped = { ...forged, intent: { ...forged.intent, signatures: [escrowTransition(p, { ...other, requiredSigners: [p.seller] }, agreement).intent.signatures[0]!] } }
    clock.t = 700
    expect((await a.submit(swapped, { commandId: 'fund-2', authorTimeMs: 700 })).outcome).toBe('auth:invalid_signature')
    expect(await a.read()).toEqual(before)
  })

  it('refuses the whole fact when its payout release names the wrong payload, so no payout is decided without its transition', async () => {
    const { clock, a, p, agreement } = await setup()
    const init = escrowIntent(p, agreement, cash(0), { kind: 'Init' })
    clock.t = 200
    expect((await a.submit(escrowTransition(p, init, agreement), { commandId: 'fund-1', authorTimeMs: 200 })).outcome).toBe('accepted')
    const before = await a.read()
    const release = escrowIntent(p, agreement, outputRef(init), { kind: 'Release', agreementSignedByBoth: true })
    const input = transitionPayload(escrowTransition(p, release, agreement))
    const sim = await a.session.simulateCommand({ domain: 'escrow', parts: [{ topic: 'ledger', command: 'transition', input }], commandId: 'release-1', gasLimit: LEDGER_GAS_LIMIT } as never)
    const [effectId] = Object.keys((sim.topicStates.ledger as { intentions: object }).intentions)
    clock.t = 300
    const res = await a.session.authorCommand({ domain: 'escrow', topic: 'ledger', command: 'transition', input, commandId: 'release-1',
      authorTimeMs: 300, gasLimit: LEDGER_GAS_LIMIT,
      more: [{ topic: 'effects', command: 'release', input: { command: 'release', arguments: { effectId, payloadDigest: 'ab'.repeat(32), destination: 'payouts' } } }] })
    expect(res.provisionalOutcomes.map(o => o.reason ?? o.status)).toEqual(['ATOMIC_FACT_ROLLED_BACK', 'effect_payload_mismatch'])
    expect(await a.read()).toEqual(before)
    expect(await a.provisionalRelease(effectId!)).toBeNull()
  })

  // Why page-log bindings run `predicates: 'reference'` (reducer.ts, TODO(upstream: a page-log fact
  // fuel budget that admits a CRL wasm call)). When this starts accepting, drop the interim.
  it('refuses an escrow funded through the pinned wasm CRL: one fuel per instruction exceeds the per-fact budget', async () => {
    const { clock, a, p, agreement } = await setup('wasm')
    const init = escrowIntent(p, agreement, cash(0), { kind: 'Init' })
    clock.t = 200
    const funded = await a.submit(escrowTransition(p, init, agreement), { commandId: 'fund-1', authorTimeMs: 200 })
    expect(funded.outcome).toBe('vm:fuel_exhausted')
    expect(funded.detail).toContain('budget 1000000 exceeded')
    expect(await a.object(toHex(outputRef(init).objectId))).toBeNull()
  })
})

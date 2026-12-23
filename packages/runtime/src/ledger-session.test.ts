import { describe, expect, it } from 'vitest'
import { admitAs, createLogIdentity, reconcilePeerSessions } from '@chronolog/peer-session'
import { encodeLedgerCbor, fromHex, sha256, text, toHex, utf8, type LedgerImport } from '@chronolog-ledger/core'
import { accountOf, allow, approve, asPerson, changeNow, person, PERSON_REF, personOf, readPerson, revoke, buildIntent, capture, deposit, ESCROW_REF, freshOutput, hold, keySigner, office, OFFICE_REF, officeOf, pay, asTreasury, payAll, placeHold, readOffice, signTransition, type IntentPlan, type Signer } from '@chronolog-ledger/kit'
import { capability, owned, purchase } from '@chronolog-ledger/kit/testing'
import { genesisState, type LedgerGenesis, type LedgerStateJson } from '@chronolog-ledger/ledger-program'
import { LEDGER_BUILTINS, LEDGER_DOMAIN, transitionPayload, type LedgerSession } from './ledger-session.js'
import { createLedgerLog, openLedger } from './replica.js'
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
  const a = await openLedger({ genesis, identity: owner, now: () => clock.t })
  const b = await openLedger({ genesis, identity: peer, now: () => clock.t })
  await a.session.ingestPeerFacts('authority', facts)
  // One key per person: the log identity signs facts and intents
  const buyer = keySigner(owner), seller = keySigner(peer)
  const p = purchase({ logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN, authorityCutMs: 1n, maxFuel: 10_000_000n }, buyer, seller, { coins: 2 })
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
      authorTimeMs: 300,
      more: [{ topic: 'effects', command: 'release', input: { command: 'release', arguments: { effectId, payloadDigest: 'ab'.repeat(32), destination: 'payouts' } } }] })
    expect(res.provisionalOutcomes.map(o => o.reason ?? o.status)).toEqual(['ATOMIC_FACT_ROLLED_BACK', 'effect_payload_mismatch'])
    expect(await a.read()).toEqual(before)
    expect(await a.provisionalRelease(effectId)).toBeNull()
  })

  it('writes no intent, statement, import or evidence that every replica would refuse for its size', async () => {
    const { p, sign, lock } = await setup()
    const t = sign(lock), statement = t.statements![0]!, most = 1024 * 1024
    const at = (n: number) => ({ ...t, evidence: [new Uint8Array(n)] })
    expect(transitionPayload(at(most)).evidence![0]).toHaveLength(2 * most)
    const large = encodeLedgerCbor(text('x'.repeat(most)))
    const id = new Uint8Array(32), imported: LedgerImport = { attestation: { logId: id, domainId: 'l', contractHash: id, committeeConfigHash: id, executedThroughMs: 0n, executedInputFrontierHash: id, executionFrontierHash: id, domainStateRoot: id },
      certificate: { format: 'chronolog-settlement-qc/v1', qcKind: 'execution', committeeConfigHash: id, signerBitmap: id, signatures: [] }, committee: { members: [] }, row: { kind: 'object', object: p.coins[0]! }, proof: large }
    const body = { ...t.intent.body, redeemersByTarget: [{ target: { kind: 'input' as const, index: 0 }, redeemer: large, fuelLimit: 0n }] }
    for (const over of [at(most + 1), { ...t, intent: { ...t.intent, body } }, { ...t, statements: [{ ...statement, core: { ...statement.core, payload: large } }] },
      { ...t, imports: [imported] }]) expect(() => transitionPayload(over)).toThrow('LEDGER_PART_TOO_LARGE:')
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

describe('an office on a page log', () => {
  it('is used by whoever the log gives the role, until it takes the role away', async () => {
    const clock = { t: 100 }, owner = createLogIdentity(), peer = createLogIdentity(), writer = createLogIdentity(), [alice, bob, carol] = [owner, peer, writer].map(keySigner) as [Signer, Signer, Signer]
    const { genesis: log, facts } = createLedgerLog({ creator: owner, createdAtMs: clock.t, finality: { signers: { roles: ['owner'] }, slackMs: SLACK, intervalMs: 0 },
      initialAuthority: [...admitAs(peer.publicKeyHex, 'admin'), ...admitAs(writer.publicKeyHex, 'writer')] })
    const a = await openLedger({ genesis: log, identity: owner, now: () => clock.t }), b = await openLedger({ genesis: log, identity: peer, now: () => clock.t })
    await a.session.ingestPeerFacts('authority', facts)
    const ledger = { logId: fromHex(log.logId), domainId: LEDGER_DOMAIN, authorityCutMs: 1n, maxFuel: 10_000_000n }, { usd, coins } = purchase(ledger, alice, bob)
    await a.bind({ ...ledger, programs: [office], resources: [usd], objects: coins }, { config: a.config({ roles: ['administrator'] }) })
    const signers = [alice, bob, carol], run = async (plan: IntentPlan) => {
      clock.t += 10
      return (await a.submit(signTransition(ledger, plan, signers), { commandId: 'at-' + clock.t })).outcome
    }
    const seat = officeOf({ role: 'administrator', threshold: 2n }, {}), opening: IntentPlan = { signers: [alice.principalId], outputs: [seat], commandId: new Uint8Array(32).fill(7) }
    expect(await run(opening)).toBe('accepted')
    const held = (await a.objects({ guard: OFFICE_REF })).find(readOffice)!
    expect(await run(deposit(coins[0]!, alice.principalId))).toBe('accepted')
    expect(await run(pay({ from: alice.principalId, to: accountOf(held), resourceId: usd.resourceId, amount: 90n }))).toBe('accepted')
    const spend = (...who: Signer[]) => payAll(asTreasury(held, who.map(s => s.principalId)), [{ to: carol.principalId, resourceId: usd.resourceId, amount: 30n }])
    expect(await run(spend(alice, carol))).toBe('predicate:rejected(1323)')
    expect(await run(spend(alice, bob))).toBe('accepted')
    // Agreed apart, and carried out by someone who has another role
    const apart = spend(carol), given = [alice, bob].map(s => approve(buildIntent(ledger, apart), s))
    expect(await run({ ...apart, statements: given })).toBe('accepted')
    const last = spend(carol), late = { ...last, statements: [alice, bob].map(s => approve(buildIntent(ledger, last), s)) }
    clock.t += 10
    expect(await a.session.submitAuthority([{ relation: 'revoke_device', principalHex: peer.publicKeyHex }])).toMatchObject({ ok: true })
    expect(await run(late)).toBe('predicate:rejected(1323)')
    expect(await run(spend(alice, bob))).toBe('predicate:rejected(1323)')
    await reconcilePeerSessions(a.session, b.session)
    expect(await b.read()).toEqual(await a.read())
  }, 30_000)
})

describe('a genesis too large for a fact', () => {
  it('is refused before anybody signs it', async () => {
    const owner = createLogIdentity(), alice = keySigner(owner), { genesis: log, facts } = createLedgerLog({ creator: owner, createdAtMs: 100, finality: { signers: { roles: ['owner'] }, slackMs: SLACK, intervalMs: 0 } })
    const a = await openLedger({ genesis: log, identity: owner, now: () => 100 })
    await a.session.ingestPeerFacts('authority', facts)
    const ledger = { logId: fromHex(log.logId), domainId: LEDGER_DOMAIN, authorityCutMs: 1n, maxFuel: 10_000_000n }, { usd, coins } = purchase(ledger, alice, alice)
    // Its rows take twice their bytes: 240 objects of 4 KB
    const objects = Array.from({ length: 240 }, (_, i) => ({ ...coins[0]!, objectId: sha256(utf8('large ' + i)), resources: [], datum: encodeLedgerCbor(text('x'.repeat(4000))) }))
    await expect(a.bind({ ...ledger, resources: [usd], objects })).rejects.toThrow(/^LEDGER_GENESIS_TOO_LARGE:/)
    // Nothing was bound, so a smaller one still can be
    await a.bind({ ...ledger, resources: [usd], objects: objects.slice(0, 2) })
    expect(await a.objects()).toHaveLength(2)
  }, 30_000)
})

describe('one person on two devices', () => {
  it('acts from each, on the same money, and either undoes what the other did', async () => {
    const clock = { t: 100 }, phone = createLogIdentity(), laptop = createLogIdentity(), [p, l, friend] = [phone, laptop, createLogIdentity()].map(keySigner) as [Signer, Signer, Signer]
    const { genesis: log, facts } = createLedgerLog({ creator: phone, createdAtMs: clock.t, finality: { signers: { roles: ['owner'] }, slackMs: SLACK, intervalMs: 0 }, initialAuthority: admitAs(laptop.publicKeyHex, 'admin') })
    const a = await openLedger({ genesis: log, identity: phone, now: () => clock.t }), b = await openLedger({ genesis: log, identity: laptop, now: () => clock.t })
    await a.session.ingestPeerFacts('authority', facts)
    const ledger = { logId: fromHex(log.logId), domainId: LEDGER_DOMAIN, authorityCutMs: 1n, maxFuel: 10_000_000n }, { usd, coins } = purchase(ledger, p, l)
    await a.bind({ ...ledger, programs: [person], resources: [usd], objects: coins }, { config: a.config() })
    let sent = 0
    const run = async (on: LedgerSession, plan: IntentPlan) => {
      clock.t += 10
      const result = await on.submit(signTransition(ledger, plan, [p, l, friend]), { commandId: 'device-' + ++sent })
      await reconcilePeerSessions(a.session, b.session)
      return result.outcome
    }
    const find = async (on: LedgerSession) => (await on.objects({ guard: PERSON_REF })).find(o => readPerson(o)!.devices.length)!
    await reconcilePeerSessions(a.session, b.session)
    expect(await run(a, { signers: [p.principalId], outputs: [personOf({ devices: [p.principalId, l.principalId], waitMs: 5_000n, recovery: { threshold: 1n, members: [{ who: friend.principalId, weight: 1n }] } })] })).toBe('accepted')
    const mine = await find(b), account = accountOf(mine), entry = { resourceId: usd.resourceId, amount: 40n }
    expect(await run(a, deposit(coins[0]!, p.principalId, account))).toBe('accepted')
    expect(await run(b, pay({ from: asPerson(mine, l.principalId), to: l.principalId, ...entry }))).toBe('accepted')
    // The phone lets the laptop's own key draw on the account, and the laptop takes that back
    expect(await run(a, allow({ from: asPerson(mine, p.principalId), to: l.principalId, resourceIds: [usd.resourceId], limits: { total: 10n } }))).toBe('accepted')
    const cap = (await b.objects({ grantor: account }))[0]!
    const draw = () => pay({ from: account, to: l.principalId, resourceId: usd.resourceId, amount: 5n, allowance: { capability: cap, by: l.principalId } })
    expect(await run(b, draw())).toBe('accepted')
    expect(await b.allowances(account)).toMatchObject([{ object: cap, ended: false, record: { used: 5n, limits: { total: 10n } } }])
    expect(await run(b, revoke(asPerson(mine, l.principalId), cap))).toBe('accepted')
    expect(await a.allowances(account)).toMatchObject([{ object: cap, ended: true }])
    expect(await a.allowances(p.principalId)).toEqual([])
    expect(await run(b, draw())).toBe('capability:revoked')
    expect(await run(b, changeNow(mine, { devices: [l.principalId] }, [l.principalId, friend.principalId]))).toBe('accepted')
    expect(await run(a, pay({ from: asPerson(await find(a), p.principalId), to: p.principalId, ...entry }))).toBe('predicate:rejected(1332)')
    expect(await a.balances(toHex(account))).toEqual(await b.balances(toHex(account)))
    expect(await b.read()).toEqual(await a.read())
  }, 30_000)
})

describe('a ledger someone else bound', () => {
  /** Its owner binds the ledger topic as `bind` states; a member receives that and judges it. */
  async function bound(change: (of: { ledger: LedgerSession; genesis: LedgerGenesis; state: LedgerStateJson }) => Record<string, unknown>) {
    const clock = { t: 100 }, owner = createLogIdentity(), peer = createLogIdentity()
    const { genesis: log, facts } = createLedgerLog({ creator: owner, createdAtMs: clock.t, finality: { signers: { roles: ['owner'] }, slackMs: SLACK, intervalMs: 0 },
      initialAuthority: admitAs(peer.publicKeyHex, 'writer') })
    const a = await openLedger({ genesis: log, identity: owner, now: () => clock.t }), b = await openLedger({ genesis: log, identity: peer, now: () => clock.t })
    await a.session.ingestPeerFacts('authority', facts)
    const { genesis } = purchase({ logId: fromHex(log.logId), domainId: LEDGER_DOMAIN, authorityCutMs: 1n, maxFuel: 10_000_000n }, keySigner(owner), keySigner(peer), { coins: 2 })
    const state = genesisState(genesis)
    const act = async (assertion: Record<string, unknown>) => {
      clock.t += 1
      expect(await a.session.submitAuthority([{ topic: 'ledger', module: a.refs.program, exportName: 'default', imports: {}, builtins: LEDGER_BUILTINS,
        config: a.config(), ...assertion }] as never)).toMatchObject({ ok: true })
      await reconcilePeerSessions(a.session, b.session)
    }
    await act({ relation: 'bind', domain: LEDGER_DOMAIN, initialState: state, ...change({ ledger: a, genesis, state }) })
    return { a, b, act, state }
  }
  const entries = (state: LedgerStateJson, table: string) => Object.keys(state.pending!).filter(k => k.startsWith(table + '/'))
  const with_ = (state: LedgerStateJson, more: Record<string, string>) => ({ initialState: { ...state, pending: { ...state.pending, ...more } } })

  it('is followed when its genesis is one the rules make', async () => {
    const { a, b } = await bound(() => ({}))
    expect([a.registrationRefusal(), b.registrationRefusal()]).toEqual([null, null])
    expect(await b.objects()).toHaveLength(2)
  })
  it.each<[string, Parameters<typeof bound>[0], string]>([
    ['more in accounts than was issued', ({ state }) => {
      const resource = entries(state, 'supply')[0]!.slice('supply/'.length)
      return with_(state, { ['accounts/' + '11'.repeat(32) + resource]: 'a16762616c616e63655820' + '00'.repeat(31) + '05' })
    }, 'LEDGER_GENESIS_INVALID'],
    ['a supply that differs from what is held', ({ state }) => {
      const key = entries(state, 'supply')[0]!, value = state.pending![key]!
      return with_(state, { [key]: value.replace(/..$/, x => x === '00' ? '01' : '00') })
    }, 'LEDGER_GENESIS_INVALID'],
    ['a transition already marked as done', ({ state }) => with_(state, { ['receipts/' + '22'.repeat(32)]: 'a0' }), 'LEDGER_GENESIS_INVALID'],
    ['tables that are only named by their root', ({ state }) => ({ initialState: { format: state.format, tables: 'cas:sha256-' + '33'.repeat(32) } }), 'LEDGER_GENESIS_INVALID'],
    ['the config of another log', ({ ledger }) => ({ config: ledger.config({ logId: '44'.repeat(32) }) }), 'LEDGER_CONFIG_INVALID'],
    ['another program', () => ({ module: 'cas:sha256-' + '55'.repeat(32) }), 'LEDGER_PROGRAM_UNSUPPORTED'],
  ])('is refused by every replica: %s', async (_name, change, refusal) => {
    const { a, b } = await bound(change)
    for (const r of [a, b]) {
      expect(r.registrationRefusal()).toBe(refusal)
      await expect(r.read()).rejects.toThrow(refusal)
    }
  })
  it('stays refused after its binding is replaced by a sound one, and a raised authority cut is no reason to refuse', async () => {
    const forged = await bound(({ state }) => with_(state, { ['receipts/' + '22'.repeat(32)]: 'a0' }))
    const rebind = async (w: typeof forged, more: Record<string, unknown>) => {
      const { programHash, revision } = w.a.session.authority!.bindings(Number.MAX_SAFE_INTEGER).get('ledger')!
      await w.act({ relation: 'rebind', from: { programHash, revision }, ...more })
    }
    await rebind(forged, { config: forged.a.config({ authorityCutMs: '2' }), initialState: forged.state })
    expect(forged.b.registrationRefusal()).toBe('LEDGER_GENESIS_INVALID')
    const sound = await bound(() => ({}))
    await rebind(sound, { config: sound.a.config({ authorityCutMs: '2' }) })
    expect(sound.b.registrationRefusal()).toBeNull()
  })
})

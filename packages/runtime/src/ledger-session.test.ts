import { describe, expect, it } from 'vitest'
import { admitAs, createLogIdentity, reconcilePeerSessions } from '@chronolog/peer-session'
import { effectId, encodeGenesis, encodeLedgerCbor, fromHex, sha256, text, toHex, txId, utf8, type Capability, type LedgerImport } from '@chronolog-ledger/core'
import {
  accountOf, addDevices, allow, asPerson, asset, capture, changeNow, defineAsset, forDays, freshOutput, hold, keySigner, onceFor, pay, person, PERSON_REF, personOf, readPerson, revoke, setAside, signTransition, takeFrom,
  type IntentPlan, type LedgerTerms, type Signer,
} from '@chronolog-ledger/kit'
import { purchase } from '@chronolog-ledger/kit/testing'
import { loadLedgerProgram } from './content.js'
import { LEDGER_DOMAIN, transitionPayload, type LedgerSession } from './ledger-session.js'
import { onceNo } from './ordered.fixture.js'
import { createLedgerLog, openLedger } from './replica.js'
import { enter, genesisOf } from './testing.js'

const SLACK = 1_000
type Genesis = Parameters<LedgerSession['bind']>[1]

/** A log of an owner and an admin, whose anchors make it final together: no notary. Both hold a replica; nothing is bound yet. */
async function log() {
  const clock = { t: 100_000 }, now = () => clock.t, owner = createLogIdentity(), peer = createLogIdentity()
  const { genesis, facts } = createLedgerLog({ creator: owner, createdAtMs: clock.t, finality: { signers: { roles: ['owner', 'admin'] }, slackMs: SLACK, intervalMs: 0 },
    initialAuthority: admitAs(peer.id, 'admin') })
  const a = await openLedger({ genesis, identity: owner, now }), b = await openLedger({ genesis, identity: peer, now })
  await a.session.ingestPeerFacts('authority', facts)
  const ref: LedgerTerms = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN, authorityCutMs: 0n, maxFuel: 10_000_000n }
  // One key per person: the log identity signs entries and intents
  const alice = keySigner(owner), bob = keySigner(peer), sync = () => reconcilePeerSessions(a.session, b.session)
  // Each signer lists what it holds, then, once the window has passed, closes it (docs/FINALITY.md)
  const round = async (ms: number) => {
    clock.t += ms
    for (const s of [a, b]) await s.session.publishAnchors()
    await sync()
  }
  const settle = async () => { await round(0); await round(SLACK + 10); await round(0) }
  const bind = async (genesis: Exclude<Genesis, undefined>) => {
    const program = await loadLedgerProgram()
    // Nothing here brings a replica content: that takes a link or a service
    for (const content of [program, genesis instanceof Uint8Array ? genesis : encodeGenesis(genesis)]) await b.putContent(content)
    await a.bind(program, genesis)
    await sync()
  }
  let count = 0
  const sign = (plan: IntentPlan, others: readonly Signer[] = [], on = a) => signTransition({ ...ref, author: on.author }, { ...plan, once: { id: onceNo(++count), ...plan.once } }, [alice, bob, ...others])
  const submit = (on: LedgerSession, transition: ReturnType<typeof sign>) => enter(on, transition, { commandId: toHex(transition.intent.body.once.id), authorTimeMs: ++clock.t })
  const run = (plan: IntentPlan, on = a, others: readonly Signer[] = []) => submit(on, sign(plan, others, on))
  return { clock, a, b, ref, alice, bob, owner, bind, sync, settle, sign, submit, run }
}
const root = (l: LedgerSession): string => {
  const s = l.session.captureSnapshot()
  try { return s.stateRoot } finally { l.session.releaseSnapshot(s.pinId) }
}

/** Alice has 200 dollars; she and Bob agreed on a purchase for 100. */
async function setup() {
  const w = await log(), p = purchase(w.ref, w.alice, w.bob, { purchases: 2, deadlineMs: BigInt(w.clock.t + 60_000) })
  await w.bind(genesisOf(p.start))
  const deal = p.agree(sha256(utf8('Purchase one desk for 100 TEST_USD.'))), fund = w.sign(p.lock(deal)), escrowed = freshOutput(fund.intent.body, 0)
  return { ...w, p, deal, fund, escrowed, usd: toHex(p.usd.resourceId) }
}

describe('the ledger on a page log', () => {
  it('funds and releases an escrow at once, and turns final on both replicas with what it owes the outside', async () => {
    const { a, b, p, deal, settle, sync, submit, run, fund, escrowed, usd } = await setup()
    for (const l of [a, b]) expect([await l.refusal(), await l.balances(p.buyer.principalId)]).toEqual([null, new Map([[usd, 200n]])])
    const funded = await submit(a, fund)
    expect(funded).toMatchObject({ outcome: 'accepted', effects: [] })
    // Provisional at once: no wait for finality
    expect(a.status(funded.factId)).toBe('provisional')
    expect((await a.balances(accountOf(escrowed))).get(usd)).toBe(100n)
    const released = await run(p.settle(escrowed, deal, 'Release'))
    expect(released).toMatchObject({ outcome: 'accepted', effects: [{ holder: accountOf(escrowed) }] })
    const [effect] = released.effects
    // Whoever knows the entry's request can say the id without a session
    expect(effect!.effectId).toEqual(effectId(fromHex(a.session.requestOf(LEDGER_DOMAIN, released.factId)!), { objectId: escrowed.objectId, version: 0n }))
    expect((await a.read({ kind: 'intention', ...effect! }))[0]).toMatchObject({ id: effect!.effectId })
    expect(await a.finalEffect(effect!)).toBeNull()
    expect((await a.readFinal({ kind: 'balance', owner: p.seller.principalId, resourceId: p.usd.resourceId })).kind).toBe('pending')

    await settle()
    for (const l of [a, b]) {
      expect([funded, released].map(r => l.status(r.factId))).toEqual(['final', 'final'])
      expect(await l.finalEffect(effect!)).toEqual((await a.read({ kind: 'intention', ...effect! }))[0])
      expect(await l.readFinal({ kind: 'balance', owner: p.seller.principalId, resourceId: p.usd.resourceId })).toMatchObject({ kind: 'final', answers: [100n] })
    }
    await sync()
    expect(root(b)).toBe(root(a))
  })

  it('refuses a second use of an escrow and a forged signature, leaving the state as it was', async () => {
    const { a, b, p, deal, sign, submit, run, fund, escrowed } = await setup()
    expect((await submit(a, fund)).outcome).toBe('accepted')
    expect((await run(p.settle(escrowed, deal, 'Release'))).outcome).toBe('accepted')
    const before = await a.balances(p.buyer.principalId)
    expect(await run(p.settle(escrowed, deal, 'Refund'))).toMatchObject({ outcome: 'object:already_consumed', effects: [] })
    // The buyer's signature replaced by one of the seller's
    const onB = sign(p.lock(deal), [], b), theirs = sign({ signers: [p.seller.principalId] }), as = (t: typeof onB, { signatures }: typeof onB.intent) => ({ ...t, intent: { ...t.intent, signatures } })
    expect((await submit(b, as(onB, theirs.intent))).outcome).toBe('auth:invalid_signature')
    // Whoever enters it has signed by that, and nobody else has
    const onA = sign(p.lock(deal))
    expect([onA.intent.signatures, (await submit(b, as(onB, onA.intent))).outcome, (await submit(a, as(onA, onB.intent))).outcome]).toEqual([[null], 'auth:not_signed', 'auth:signed_twice'])
    // The same intention twice is one
    expect((await enter(a, fund, { commandId: 'again' })).outcome).toBe('once:done')
    expect(await a.balances(p.buyer.principalId)).toEqual(before)
  })

  it('writes no intent, statement, import or evidence that every replica would refuse for its size', async () => {
    const { a, fund: t } = await setup(), statement = t.statements[0]!, most = 1024 * 1024, large = encodeLedgerCbor(text('x'.repeat(most))), id = new Uint8Array(32)
    const imported: LedgerImport = { attestation: { logId: id, domainId: 'l', contractHash: id, committeeConfigHash: id, executedThroughMs: 0n, domainStateRoot: id },
      certificate: { format: 'chronolog-settlement-qc/v1', qcKind: 'execution', committeeConfigHash: id, signerBitmap: id, signatures: [] }, committee: { members: [] },
      row: { kind: 'account', principalId: id, resourceId: id, balance: 1n }, proof: large }
    expect(transitionPayload({ ...t, evidence: [new Uint8Array(most)] }).length).toBeGreaterThan(most)
    const before = a.session.provisionalCommands(LEDGER_DOMAIN).length
    for (const over of [{ ...t, evidence: [new Uint8Array(most + 1)] }, { ...t, statements: [{ ...statement, core: { ...statement.core, payload: large } }] }, { ...t, imports: [imported] }]) {
      await expect(enter(a, over, { commandId: 'large' })).rejects.toThrow('LEDGER_PART_TOO_LARGE:')
    }
    expect(a.session.provisionalCommands(LEDGER_DOMAIN)).toHaveLength(before)
  })

  it('enters nothing in its person\'s name that they did not agree to', async () => {
    const { a, b, p, fund, sign } = await setup(), before = a.session.provisionalCommands(LEDGER_DOMAIN).length, other = sign({ signers: [p.buyer.principalId] })
    for (const approved of [undefined, txId(other.intent.body)]) await expect(a.submit(fund, { commandId: 'unseen', ...approved && { approved } })).rejects.toMatchObject({ code: 'LEDGER_NOT_APPROVED' })
    expect(a.session.provisionalCommands(LEDGER_DOMAIN)).toHaveLength(before)
    // What only others signed is entered for them
    const theirs = sign({ signers: [p.buyer.principalId] }, [], b)
    expect((await b.submit(theirs, { commandId: 'for-alice' })).outcome).toBe('accepted')
  })

  it('refuses what could need more memory than a device gives it, on every device alike and before anything is read', async () => {
    const { a, b, p, run, sign, submit, settle, sync, usd } = await setup(), [from, to] = [p.buyer.principalId, p.seller.principalId]
    const many = Array.from({ length: 32 }, (_, i) => ({ objectId: sha256(utf8('capability ' + i)), version: 0n, capability: { giver: sha256(utf8('giver ' + i)) } as Capability })), one = pay({ from, to, resourceId: p.usd.resourceId, amount: 1n })
    expect((await run(one)).outcome).toBe('accepted')
    const large = await submit(a, sign({ ...one, uses: many.map(capability => ({ capability, act: { take: 0 }, amount: 1n })), revoke: many }))
    expect(large.outcome).toBe('program:work_limit')
    expect((await run(one)).outcome).toBe('accepted')
    // The one has the state and the module already, the other begins with all three at once
    await sync()
    expect([b.outcome(large.factId), root(b)]).toEqual(['program:work_limit', root(a)])
    await settle()
    for (const l of [a, b]) expect([l.status(large.factId), l.outcome(large.factId), (await l.balances(from)).get(usd)]).toEqual(['final', 'program:work_limit', 198n])
  })

  it('tells what a payload can count, also one that is no transaction', async () => {
    const { a, fund } = await setup(), payload = transitionPayload(fund), { maxFuel } = await a.terms()
    const bound = await a.bound(payload)
    expect(bound > 0n && bound <= maxFuel).toBe(true)
    expect(await a.bound(new Uint8Array(5))).toBe(5n)
  })

  it('pays between accounts and settles a hold, final on both replicas', async () => {
    const { p, a, b, sign, submit, run, settle, usd } = await setup(), [from, to] = [p.buyer.principalId, p.seller.principalId], sum = (amount: bigint) => ({ resourceId: p.usd.resourceId, amount })
    // Two payments signed before either was sent
    const signed = [10n, 10n].map(n => sign(pay({ from, to, ...sum(n) })))
    for (const t of signed) expect((await submit(a, t)).outcome).toBe('accepted')
    expect((await run(pay({ from, to, ...sum(181n) }))).outcome).toBe('row:too_little')
    expect((await run({ ...pay({ from, to, ...sum(1n) }), signers: [to] })).outcome).toBe('row:not_signed')
    expect((await run(hold({ from, to, sum: sum(30n), until: forDays(3) }))).outcome).toBe('accepted')
    const [[rowId, row]] = await a.rows({ owner: from }) as unknown as [[string, NonNullable<Awaited<ReturnType<LedgerSession['row']>>>]]
    expect([row, await a.rows({ named: to }), (await a.balances(from)).get(usd)]).toEqual([await a.row(rowId), new Map([[rowId, row]]), 150n])
    expect((await run(capture({ rowId: fromHex(rowId), row }, to, 25n))).outcome).toBe('accepted')
    expect([await a.row(rowId), (await a.rows()).size]).toEqual([null, 0])
    await settle()
    for (const l of [a, b]) expect([(await l.balances(from)).get(usd), (await l.balances(to)).get(usd)]).toEqual([155n, 45n])
  })

  it('finds what was given, by whom, and what is defined', async () => {
    const { p, a, b, sync, run, alice, bob } = await setup(), points = asset((await a.terms()), bob.principalId, { name: 'points' })
    expect((await run(defineAsset(points, [{ to: alice.principalId, amount: 7n }], { mint: { to: alice.principalId } }))).outcome).toBe('accepted')
    expect((await run(setAside({ from: alice.principalId, sum: { resourceId: points.resourceId, amount: 5n }, by: bob.principalId, until: forDays(2) }))).outcome).toBe('accepted')
    await sync()
    for (const l of [a, b]) {
      expect((await l.assets()).sort((x, y) => Number(x.supply.circulating - y.supply.circulating))).toMatchObject([{ definition: points, supply: { circulating: 7n } }, { definition: p.usd, supply: { circulating: 200n } }])
      expect((await l.objects({ asset: points.resourceId })).map(o => o.capability!.spec.kind)).toEqual(['MintCap'])
      expect((await l.rows({ asset: points.resourceId })).size).toBe(1)
      expect((await l.rows({ asset: p.usd.resourceId })).size).toBe(0)
    }
    const [[rowId, row]] = await b.rows({ named: bob.principalId }) as unknown as [[string, NonNullable<Awaited<ReturnType<LedgerSession['row']>>>]]
    expect((await run(takeFrom({ rowId: fromHex(rowId), row }, 5n, bob.principalId), b)).outcome).toBe('accepted')
    expect((await b.balances(bob.principalId)).get(toHex(points.resourceId))).toBe(5n)
    // What only one device has is on the other's tables too, once it hears of it
    expect((await a.balances(bob.principalId)).size).toBe(0)
    await sync()
    expect((await a.balances(bob.principalId)).get(toHex(points.resourceId))).toBe(5n)
  })

  it('pays one invoice once, whichever device pays it', async () => {
    const { p, a, b, sync, run } = await setup(), bill = { ...pay({ from: p.buyer.principalId, to: p.seller.principalId, resourceId: p.usd.resourceId, amount: 40n }), once: { id: onceFor(utf8('invoice 7')) } }
    const both = [await run(bill, a), await run(bill, b)]
    expect(both.map(r => r.outcome)).toEqual(['accepted', 'accepted'])
    await sync()
    for (const l of [a, b]) {
      expect(both.map(r => l.outcome(r.factId))).toEqual(['accepted', 'once:done'])
      expect((await l.balances(p.seller.principalId)).get(toHex(p.usd.resourceId))).toBe(40n)
    }
  })
})

describe('one person on two devices', () => {
  it('acts from each, on the same money, and either undoes what the other did', async () => {
    const w = await log(), { a, b, clock, alice: phone, bob: laptop } = w, friend = keySigner(createLogIdentity()), [p, l] = [phone.principalId, laptop.principalId]
    const usd = asset(w.ref, p, { name: 'usd', supply: 'fixed' })
    await w.bind(genesisOf({ programs: [person], resources: [usd], accounts: [{ owner: p, resourceId: usd.resourceId, amount: 100n }] }))
    const run = async (on: LedgerSession, plan: IntentPlan) => { const { outcome } = await w.run(plan, on, [friend]); await w.sync(); return outcome }
    const find = async (on: LedgerSession) => (await on.objects({ program: PERSON_REF })).find(o => readPerson(o))!
    expect(await run(a, { signers: [p], outputs: [personOf({ devices: [p], waitMs: 5_000n, recovery: { threshold: 1n, members: [{ who: friend.principalId, weight: 1n }] } })] })).toBe('accepted')
    expect(await run(a, addDevices(await find(a), [l], p))).toBe('accepted')
    const mine = await find(b), account = accountOf(mine), entry = { resourceId: usd.resourceId, amount: 40n }
    expect(await run(a, pay({ from: p, to: account, ...entry, amount: 100n }))).toBe('accepted')
    expect(await run(b, pay({ from: asPerson(mine, l), to: l, ...entry }))).toBe('accepted')
    // The phone lets the laptop's own key draw on the account, and the laptop takes that back
    expect(await run(a, allow({ from: asPerson(mine, p), to: l, resourceId: usd.resourceId, limits: { total: 10n } }))).toBe('accepted')
    const [cap] = await b.objects({ grantor: account })
    const draw = () => pay({ from: { ...asPerson(mine, l), signers: [] }, to: l, resourceId: usd.resourceId, amount: 5n, allowance: { capability: cap!, by: l } })
    expect(await run(b, draw())).toBe('accepted')
    expect(await b.allowances(account)).toMatchObject([{ object: cap, ended: false, left: 5n, record: { used: 5n, limits: { total: 10n } } }])
    expect(await run(b, revoke(asPerson(mine, l), cap!))).toBe('accepted')
    expect(await a.allowances(account)).toMatchObject([{ object: cap, ended: true }])
    expect(await a.allowances(p)).toEqual([])
    expect(await run(b, draw())).toBe('capability:revoked')
    clock.t += 10
    expect(await run(b, changeNow(mine, { devices: [l] }, [l, friend.principalId]))).toBe('accepted')
    expect(await run(a, pay({ from: asPerson(await find(a), p), to: p, ...entry }))).toBe('predicate:rejected(1332)')
    expect(await a.balances(account)).toEqual(await b.balances(account))
    expect(root(b)).toBe(root(a))
  }, 30_000)
})

describe('a ledger that a log binds', () => {
  it('is none until then, and says so', async () => {
    const { a, b, ref, alice, sign, submit } = await log()
    for (const l of [a, b]) {
      expect([l.binding, await l.refusal()]).toEqual([null, 'LEDGER_UNBOUND'])
      await expect(l.read({ kind: 'limits' })).rejects.toMatchObject({ code: 'LEDGER_UNBOUND' })
      await expect(l.objects()).rejects.toMatchObject({ code: 'LEDGER_UNBOUND' })
    }
    expect(ref.logId).toEqual(fromHex(a.session.logId))
    await expect(submit(a, sign({ signers: [alice.principalId] }))).rejects.toMatchObject({ code: 'LEDGER_UNBOUND' })
  })

  it('has the same bytes for its genesis in every log', async () => {
    const at = async () => { const w = await log(); await w.bind({}); return w.b.binding!.initialState }
    expect(await at()).toBe(await at())
  })

  it('starts from nothing that its rules refuse: nothing is written, and it can be bound rightly after that', async () => {
    const { a, bind } = await log()
    await expect(bind(encodeLedgerCbor(text('no genesis')))).rejects.toMatchObject({ code: 'BATCH_GENESIS_REFUSED' })
    expect(await a.refusal()).toBe('LEDGER_UNBOUND')
    await bind({})
    expect(await a.refusal()).toBeNull()
  })

  it('goes on by other rules with the state it has', async () => {
    const { a, b, p, clock, bind: _, sync, run, settle } = await setup(), before = await a.balances(p.buyer.principalId)
    expect((await a.terms()).maxFuel).toBe(10_000_000n)
    clock.t += 10
    expect(await a.session.submitAuthority([await a.change({ config: { maxFuel: 5_000_000n } })])).toMatchObject({ ok: true })
    await sync()
    await settle()
    for (const l of [a, b]) expect([(await l.terms()).maxFuel, l.config.maxFuel, await l.balances(p.buyer.principalId)]).toEqual([5_000_000n, 5_000_000n, before])
    expect((await run(pay({ from: p.buyer.principalId, to: p.seller.principalId, resourceId: p.usd.resourceId, amount: 1n }), b)).outcome).toBe('accepted')
  })
})

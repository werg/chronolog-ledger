import { describe, expect, it } from 'vitest'
import { admitAs, BATCH_LIMITS, createLogIdentity, reconcilePeerSessions } from '@chronolog/peer-session'
import { encodeGenesis, encodeLedgerCbor, fromHex, ledgerConfig, sha256, text, toHex, txId, utf8, type LedgerImport } from '@chronolog-ledger/core'
import {
  acting, approve, asset, byRight, capture, change, decide, defineAsset, ESCROW_RIGHTS, forDays, group, hold, join, keySigner, newAccount, noteKey, onceFor, pay, payAll, Right, right, rightKey, rules, setAside, signTransition, takeFrom,
  type IntentPlan, type LedgerTerms, type Signer,
} from '@chronolog-ledger/kit'
import { boundOf, rulesOf } from '@chronolog-ledger/ledger-program/world'
import { loadLedgerProgram } from './content.js'
import { LEDGER_DOMAIN, transitionPayload, type LedgerSession } from './ledger-session.js'
import { onceNo } from './ordered.fixture.js'
import { createLedgerLog, openLedger } from './replica.js'
import { program } from '@chronolog-ledger/kit/testing'
import { beginning, enter, genesisOf, give, purchase } from './testing.js'

const QUIET = 1_000
type Genesis = Parameters<LedgerSession['bind']>[1]

/** A log of an owner and an admin, whose anchors make it final together: no notary. Both hold a replica; nothing is bound yet. */
async function log() {
  const clock = { t: 100_000 }, now = () => clock.t, owner = createLogIdentity(), peer = createLogIdentity()
  const { genesis, entries } = createLedgerLog({ creator: owner, createdAtMs: clock.t, finality: { signers: { roles: ['owner', 'admin'] }, quietMs: QUIET, intervalMs: 0 },
    initialAuthority: admitAs(peer.id, 'admin') })
  const a = await openLedger({ genesis, identity: owner, now }), b = await openLedger({ genesis, identity: peer, now })
  await give(a, entries)
  const ref: LedgerTerms = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN, maxFuel: 10_000_000n }
  // One key per person: the log identity signs entries and intents
  const alice = keySigner(owner), bob = keySigner(peer), sync = () => reconcilePeerSessions(a.session, b.session)
  // Each signer lists what it holds, then, once nothing more came for a moment, closes its time (docs/FINALITY.md)
  const round = async (ms: number) => {
    clock.t += ms
    for (const s of [a, b]) await s.session.publishVotes()
    await sync()
  }
  const settle = async () => { await round(0); await round(QUIET + 10); await round(0) }
  const bind = async (genesis: Exclude<Genesis, undefined>) => {
    const program = await loadLedgerProgram()
    // Nothing here brings a replica content: that takes a link or a service
    for (const content of [program, genesis instanceof Uint8Array ? genesis : encodeGenesis(genesis)]) await b.putContent(content)
    await a.bind(program, genesis)
    await sync()
  }
  let count = 0
  const sign = (plan: IntentPlan, others: readonly Signer[] = [], on = a) => signTransition({ ...ref, author: on.author }, { ...plan, once: { id: onceNo(++count), ...plan.once } }, [alice, bob, ...others])
  const submit = (on: LedgerSession, transition: ReturnType<typeof sign>, others: readonly Signer[] = []) => enter(on, transition, { commandId: toHex(transition.intent.body.once.id), authorTimeMs: ++clock.t, keys: [alice, bob, ...others].map(s => s.publicKey) })
  const run = (plan: IntentPlan, on = a, others: readonly Signer[] = []) => submit(on, sign(plan, others, on), others)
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
  const document = sha256(utf8('Purchase one desk for 100 TEST_USD.')), fund = w.sign(p.lock(document))
  return { ...w, p, document, fund, escrow: beginning(fund), usd: toHex(p.usd.resourceId) }
}

describe('the ledger on a page log', () => {
  it('funds and releases an escrow at once, and turns final on both replicas with what others may act on', async () => {
    const { a, b, p, document, settle, sync, submit, run, fund, escrow, usd } = await setup()
    for (const l of [a, b]) expect([await l.refusal(), await l.balances(p.buyer.principalId)]).toEqual([null, new Map([[usd, 200n]])])
    const funded = await submit(a, fund)
    expect(funded.outcome).toBe('accepted')
    // Provisional at once: no wait for finality
    expect(a.status(funded.factId)).toBe('provisional')
    expect([(await a.balances(escrow.thing)).get(usd), await a.state(escrow.thing, noteKey('document'))]).toEqual([100n, document])
    const released = await run(p.release(escrow))
    expect(released.outcome).toBe('accepted')
    // What somebody outside acts on, such as whoever sends the desk, is a row of the final state
    const paid = { kind: 'state', thing: escrow.thing, rowKey: rightKey(ESCROW_RIGHTS.release) } as const, [row] = await a.read(paid)
    expect(Right.decode(row!)).toMatchObject({ terms: { to: p.seller.principalId }, taken: { all: 100n } })
    expect((await a.readFinal(paid)).kind).toBe('pending')

    await settle()
    for (const l of [a, b]) {
      expect([funded, released].map(r => l.status(r.factId))).toEqual(['final', 'final'])
      expect(await l.readFinal(paid, { kind: 'balance', owner: p.seller.principalId, resourceId: p.usd.resourceId })).toMatchObject({ kind: 'final', answers: [row, 100n] })
    }
    await sync()
    expect(root(b)).toBe(root(a))
  })

  it('refuses a second use of an escrow and a forged signature, leaving the state as it was', async () => {
    const { a, b, p, document, sign, submit, run, fund, escrow } = await setup()
    expect((await submit(a, fund)).outcome).toBe('accepted')
    expect((await run(p.release(escrow))).outcome).toBe('accepted')
    const before = await a.balances(p.buyer.principalId)
    expect((await run(p.release(escrow))).outcome).toBe('row:too_little')
    // The buyer's signature replaced by one of the seller's
    const onB = sign(p.lock(document), [], b), theirs = sign({ signers: [p.seller.principalId] }), as = (t: typeof onB, { signatures }: typeof onB.intent) => ({ ...t, intent: { ...t.intent, signatures } })
    expect((await submit(b, as(onB, theirs.intent))).outcome).toBe('auth:invalid_signature')
    // Whoever enters it has signed by that, and nobody else has
    const onA = sign(p.lock(document))
    expect([onA.intent.signatures, (await submit(b, as(onB, onA.intent))).outcome, (await submit(a, as(onA, onB.intent))).outcome]).toEqual([[null], 'auth:not_signed', 'auth:signed_twice'])
    // The same intention twice is one
    expect((await enter(a, fund, { commandId: 'again' })).outcome).toBe('once:done')
    expect(await a.balances(p.buyer.principalId)).toEqual(before)
  })

  it('writes no intent, statement, import or evidence that every replica would refuse for its size', async () => {
    const { a, ref, alice, fund } = await setup(), statement = approve(ref, fund.intent.body, alice), t = { ...fund, statements: [statement] }, most = 1024 * 1024, large = encodeLedgerCbor(text('x'.repeat(most))), id = new Uint8Array(32)
    const imported: LedgerImport = { certified: { attestation: { logId: id, domainId: 'l', contractHash: id, committeeConfigHash: id, executedThroughMs: 0n, domainStateRoot: id },
      certificate: { signerBitmap: id, signatures: [] }, committee: { members: [] } },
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

  it('takes nothing that could need more memory than a device gives it, and comes to the same with the largest entry there can be on every device', async () => {
    const { a, b, p, ref, run, sign, submit, settle, sync, usd } = await setup(), [from, to] = [p.buyer.principalId, p.seller.principalId], pays = (n: number) => payAll(from, Array.from({ length: n }, () => ({ to, resourceId: p.usd.resourceId, amount: 1n })))
    // An entry says before anything is read how much room it takes: for each of its bytes, and for the nodes above each row that it may reach
    const nobody = { thing: new Uint8Array(32).fill(1), program: new Uint8Array(32).fill(2), input: new Uint8Array(), reads: Array.from({ length: 4 }, (_, i) => new Uint8Array(64).fill(i)) }
    const filled = (kilobytes: readonly number[]) => ({ ...sign({ ...pays(16), asks: Array.from({ length: 16 }, () => nobody) }), evidence: kilobytes.map(k => new Uint8Array(k * 1024)) })
    const large = filled([1000, 950]), { room } = boundOf(rulesOf(ref, ledgerConfig({ maxFuel: ref.maxFuel, programs: 'genesis', checkable: null })), transitionPayload(large))
    expect(room > 36n * 2n ** 20n && room < BigInt(BATCH_LIMITS.memoryBytes)).toBe(true)
    await expect(submit(a, filled([1000, 1000, 100]))).rejects.toThrow('ENTRY_TOO_LARGE')
    const { outcome, factId } = await submit(a, large)
    expect(outcome).toBe('ask:absent')
    expect((await run(pays(2))).outcome).toBe('accepted')
    // The one has the state and the module already, the other begins with all of them at once
    await sync()
    await expect.poll(() => [b.outcome(factId), b.status(factId), root(b)]).toEqual([outcome, 'provisional', root(a)])
    await settle()
    for (const l of [a, b]) expect([l.status(factId), l.outcome(factId), (await l.balances(from)).get(usd)]).toEqual(['final', outcome, 198n])
  })

  it('tells what a payload can count, also one that is no transaction', async () => {
    const { a, fund } = await setup(), payload = transitionPayload(fund), { maxFuel } = await a.terms()
    const bound = await a.bound(payload)
    expect(bound > 0n && bound <= maxFuel).toBe(true)
    expect(await a.bound(new Uint8Array(5))).toBe(5_005n)
  })

  it('pays between accounts and settles a hold, final on both replicas', async () => {
    const { p, a, b, sign, submit, run, settle, usd } = await setup(), [from, to] = [p.buyer.principalId, p.seller.principalId], sum = (amount: bigint) => ({ resourceId: p.usd.resourceId, amount })
    // Two payments signed before either was sent
    const signed = [10n, 10n].map(n => sign(pay({ from, to, ...sum(n) })))
    for (const t of signed) expect((await submit(a, t)).outcome).toBe('accepted')
    expect((await run(pay({ from, to, ...sum(181n) }))).outcome).toBe('row:too_little')
    expect((await run({ takes: [{ from: { owner: from, ...sum(1n) }, amount: 1n, to, by: to }] })).outcome).toBe('row:not_allowed')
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
    expect((await run(defineAsset(points, bob.principalId, [{ to: alice.principalId, amount: 7n }]))).outcome).toBe('accepted')
    expect((await run(setAside({ from: alice.principalId, sum: { resourceId: points.resourceId, amount: 5n }, by: bob.principalId, until: forDays(2) }))).outcome).toBe('accepted')
    await sync()
    for (const l of [a, b]) {
      expect((await l.assets()).sort((x, y) => Number(x.supply.circulating - y.supply.circulating))).toMatchObject([{ definition: points.definition, supply: { circulating: 7n } }, { definition: p.usd.definition, supply: { circulating: 200n } }])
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
    const w = await log(), { a, b, clock, alice: phone, bob: laptop } = w, friend = keySigner(createLogIdentity()), [p, l] = [phone.principalId, laptop.principalId], account = program('account')
    const usd = asset(w.ref, p, { name: 'usd', supply: 'fixed' }), sum = (amount: bigint) => ({ resourceId: usd.resourceId, amount }), LIMIT = new Uint8Array(32).fill(1)
    await w.bind(genesisOf({ programs: [account.bytes], assets: [usd], accounts: [{ owner: p, ...sum(100n) }] }))
    const run = async (on: LedgerSession, plan: IntentPlan) => { const { outcome } = await w.run(plan, on, [friend]); await w.sync(); return outcome }
    const own = rules(group(1, p), { waitMs: 5_000n, helpers: group(1, friend.principalId) })
    expect(await run(a, pay({ from: p, to: newAccount(account.id, own), ...sum(100n) }))).toBe('accepted')
    // The other device finds it by whom it names
    const [[id, itsProgram]] = await b.things({ named: p }) as unknown as [[string, string]], mine = { thing: fromHex(id), program: fromHex(itsProgram) }, by = (who: Uint8Array) => acting(mine, { signers: [who] })
    expect([mine.program, (await b.things({ named: p, program: usd.resourceId })).size, (await b.things({ thing: mine.thing })).size]).toEqual([account.id, 0, 1])
    expect(await run(b, pay({ from: by(l), to: l, ...sum(40n) }))).toBe('ask:no(3)')
    expect(await run(a, join(mine, { signers: [p] }, { who: l, weight: 1n }))).toBe('accepted')
    expect(await run(b, pay({ from: by(l), to: l, ...sum(40n) }))).toBe('accepted')
    // The phone lets the laptop's own key draw on the account, and the laptop takes that back
    expect(await run(a, decide(mine, { signers: [p] }, { rights: [right(LIMIT, usd.resourceId, l, { total: 10n })] }))).toBe('accepted')
    const draw = () => pay({ from: byRight(mine, { signers: [l] }, usd.resourceId, [LIMIT]), to: l, ...sum(5n) })
    expect(await run(b, draw())).toBe('accepted')
    expect(Right.decode((await b.state(mine.thing, rightKey(LIMIT)))!)).toMatchObject({ taken: { all: 5n }, terms: { total: 10n } })
    expect(await run(b, decide(mine, { signers: [l] }, { revokes: [LIMIT] }))).toBe('accepted')
    expect([await a.state(mine.thing, rightKey(LIMIT)), await run(b, draw())]).toEqual([null, 'ask:no(6)'])
    clock.t += 10
    expect(await run(b, change(mine, { signers: [l, friend.principalId] }, rules(group(1, l))))).toBe('accepted')
    expect(await run(a, pay({ from: by(p), to: p, ...sum(40n) }))).toBe('ask:no(3)')
    expect(await a.balances(mine.thing)).toEqual(await b.balances(mine.thing))
    expect(root(b)).toBe(root(a))
  }, 30_000)
})

describe('a ledger that a log binds', () => {
  it('is none until then, and says so', async () => {
    const { a, b, ref, alice, sign, submit } = await log()
    for (const l of [a, b]) {
      expect([l.binding, await l.refusal()]).toEqual([null, 'LEDGER_UNBOUND'])
      await expect(l.read({ kind: 'limits' })).rejects.toMatchObject({ code: 'LEDGER_UNBOUND' })
      await expect(l.things()).rejects.toMatchObject({ code: 'LEDGER_UNBOUND' })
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

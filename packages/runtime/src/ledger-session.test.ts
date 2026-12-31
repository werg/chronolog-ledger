import { describe, expect, it } from 'vitest'
import { admitAs, BATCH_LIMITS, createLogIdentity, reconcilePeerSessions } from '@chronolog/peer-session'
import { BookConfig, encodeGenesis, encodeLedgerCbor, fromHex, sha256, text, toHex, utf8 } from '@chronolog-ledger/core'
import {
  acting, approve, asset, byRight, change, decide, defineAsset, draw, ESCROW_RIGHTS, group, idOf, join, keySigner, newAccount, noteKey, onceFor, pay, payAll, Right, right, rightKey, rules, signDrawn, terms,
  type IntentPlan, type LedgerId, type SignedEntry, type Signer,
} from '@chronolog-ledger/kit'
import { loadLedgerPrograms } from './content.js'
import { LEDGER_DOMAIN, type LedgerSession } from './ledger-session.js'
import { onceNo } from './ordered.fixture.js'
import { createLedgerLog, openLedger } from './replica.js'
import { program } from '@chronolog-ledger/kit/testing'
import { beginning, enter, genesisOf, give, purchase, signed, type Start } from './testing.js'

const QUIET = 1_000
const under = program('terms')

/** A log of an owner and an admin, whose anchors make it final together: no notary. Both hold a replica; nothing is bound yet. */
async function log() {
  const clock = { t: 100_000 }, now = () => clock.t, owner = createLogIdentity(), peer = createLogIdentity()
  const { genesis, entries } = createLedgerLog({ creator: owner, createdAtMs: clock.t, finality: { signers: { roles: ['owner', 'admin'] }, quietMs: QUIET, intervalMs: 0 },
    initialAuthority: admitAs(peer.id, 'admin') })
  const a = await openLedger({ genesis, identity: owner, now, termsProgram: under.id }), b = await openLedger({ genesis, identity: peer, now, termsProgram: under.id })
  await give(a, entries)
  const ref: LedgerId = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN }
  // One key per person: the log identity signs entries and intents
  const alice = keySigner(owner), bob = keySigner(peer), sync = () => reconcilePeerSessions(a.session, b.session)
  // Each signer lists what it holds, then, once nothing more came for a moment, closes its time (docs/FINALITY.md)
  const round = async (ms: number) => {
    clock.t += ms
    for (const s of [a, b]) await s.session.publishVotes()
    await sync()
  }
  const settle = async () => { await round(0); await round(QUIET + 10); await round(0) }
  const bind = async (start: Start | Uint8Array) => {
    const programs = await loadLedgerPrograms(), genesis = start instanceof Uint8Array ? start : encodeGenesis(genesisOf(start)), contracts = start instanceof Uint8Array ? [] : start.contracts ?? []
    // Nothing here brings a replica content: that takes a link or a service
    for (const content of [programs.rules, programs.book, genesis, ...contracts]) await b.putContent(content)
    await a.bind({ ...programs, contracts }, genesis)
    await sync()
  }
  let count = 0
  const sign = (plan: IntentPlan, others: readonly Signer[] = [], on = a) => signed(on, { ...plan, once: { id: onceNo(++count), ...plan.once } }, [alice, bob, ...others])
  const submit = (on: LedgerSession, entry: SignedEntry, others: readonly Signer[] = [], commandId = toHex(entry.deal.once.id)) => enter(on, entry, { commandId, authorTimeMs: ++clock.t, keys: [alice, bob, ...others].map(s => s.publicKey) })
  const run = async (plan: IntentPlan, on = a, others: readonly Signer[] = []) => submit(on, await sign(plan, others, on), others)
  return { clock, a, b, ref, alice, bob, owner, bind, sync, settle, sign, submit, run }
}
const root = (l: LedgerSession): string => l.session.captureSnapshot().stateRoot

/** Alice has 200 dollars; she and Bob agreed on a purchase for 100. */
async function setup() {
  const w = await log(), p = purchase(w.ref, w.alice, w.bob, { purchases: 2, deadlineMs: BigInt(w.clock.t + 60_000) })
  await w.bind({ ...p.start, contracts: [...p.start.contracts, under.bytes] })
  const document = sha256(utf8('Purchase one desk for 100 TEST_USD.')), fund = await w.sign(p.lock(document))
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
    expect([(await a.balances(escrow.at)).get(usd), await a.state(escrow.at, noteKey('document'))]).toEqual([100n, document])
    const released = await run(p.release(escrow))
    expect(released.outcome).toBe('accepted')
    // What somebody outside acts on, such as whoever sends the desk, is a row of the final state
    const paid = { kind: 'state', account: escrow.at, rowKey: rightKey(ESCROW_RIGHTS.release) } as const, [row] = await a.read(paid)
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
    const first = await submit(a, fund)
    expect(first.outcome).toBe('accepted')
    expect((await run(p.release(escrow))).outcome).toBe('accepted')
    const before = await a.balances(p.buyer.principalId)
    expect((await run(p.release(escrow))).outcome).toBe('deal:too_little')
    // The buyer's signature replaced by one of the seller's
    const onB = await sign(p.lock(document), [], b), theirs = await sign({ signers: [p.seller.principalId] }), as = (t: SignedEntry, { signatures }: SignedEntry) => ({ ...t, signatures })
    expect((await submit(b, as(onB, theirs))).outcome).toBe('auth:invalid_signature')
    // Whoever enters it has signed by that, and nobody else has
    const onA = await sign(p.lock(document))
    expect([onA.signatures, (await submit(b, as(onB, onA), [], 'unsigned')).outcome, (await submit(a, as(onA, onB))).outcome]).toEqual([[null], 'auth:not_signed', 'auth:signed_twice'])
    // The same deal twice is one, and the same request twice is one entry
    expect((await enter(a, fund, { commandId: 'again' })).outcome).toBe('once:done')
    expect(await submit(a, fund)).toMatchObject({ outcome: 'accepted', factId: first.factId })
    expect(await a.balances(p.buyer.principalId)).toEqual(before)
  })

  it('writes no entry that every replica would refuse for its size', async () => {
    const { a, fund } = await setup(), before = a.session.provisionalCommands(LEDGER_DOMAIN).length
    await expect(enter(a, { ...fund, brings: [new Uint8Array(1024 * 1024)] }, { commandId: 'large' })).rejects.toThrow('LEDGER_ENTRY_TOO_LARGE:')
    expect(a.session.provisionalCommands(LEDGER_DOMAIN)).toHaveLength(before)
  })

  it('enters nothing in its person\'s name that they did not agree to', async () => {
    const { a, b, p, fund, sign } = await setup(), before = a.session.provisionalCommands(LEDGER_DOMAIN).length, other = await sign({ signers: [p.buyer.principalId] })
    for (const approved of [undefined, idOf(other)]) await expect(a.submit(fund, { commandId: 'unseen', ...approved && { approved } })).rejects.toMatchObject({ code: 'LEDGER_NOT_APPROVED' })
    expect(a.session.provisionalCommands(LEDGER_DOMAIN)).toHaveLength(before)
    // What only others signed is entered for them
    const theirs = await sign({ signers: [p.buyer.principalId] }, [], b)
    expect((await b.submit(theirs, { commandId: 'for-alice' })).outcome).toBe('accepted')
  })

  it('comes to the same with the largest entry there can be on every device', async () => {
    const { a, b, p, run, sign, submit, settle, sync, usd, escrow } = await setup(), [from, to] = [p.buyer.principalId, p.seller.principalId], pays = (n: number) => payAll(from, Array.from({ length: n }, () => ({ to, resourceId: p.usd.resourceId, amount: 1n })))
    const nobody = (i: number, bytes: number) => ({ at: new Uint8Array(32).fill(i + 1), program: escrow.program, input: new Uint8Array(), brings: new Uint8Array(bytes).fill(i) })
    const filled = (kilobytes: number) => sign({ ...pays(16), asks: Array.from({ length: 8 }, (_, i) => nobody(i, kilobytes * 128)) })
    const large = await filled(960), { maxFuel } = await a.terms(), { payload } = await a.entryOf(large)
    expect([payload.length > 960 * 1024, await a.bound(payload) <= maxFuel]).toEqual([true, true])
    await expect(filled(1024).then(entry => submit(a, entry))).rejects.toThrow('LEDGER_ENTRY_TOO_LARGE')
    const { outcome, factId } = await submit(a, large)
    expect(outcome).not.toBe('accepted')
    expect((await run(pays(2))).outcome).toBe('accepted')
    // The one has the state and the modules already, the other begins with all of them at once
    await sync()
    await expect.poll(() => [b.outcome(factId), b.status(factId), root(b)]).toEqual([outcome, 'provisional', root(a)])
    await settle()
    for (const l of [a, b]) expect([l.status(factId), l.outcome(factId), (await l.balances(from)).get(usd)]).toEqual(['final', outcome, 198n])
  })

  it('tells what an entry can count, also one that is none', async () => {
    const { a, fund } = await setup(), { payload } = await a.entryOf(fund), { maxFuel } = await a.terms(), bound = await a.bound(payload)
    expect(bound > 0n && bound <= maxFuel).toBe(true)
    expect(await a.bound(new Uint8Array(5)) < bound).toBe(true)
  })

  it('pays between accounts and settles a hold, final on both replicas', async () => {
    const w = await setup(), { p, a, b, sign, submit, run, settle, usd } = w, [from, to] = [p.buyer.principalId, p.seller.principalId], sum = (amount: bigint) => ({ resourceId: p.usd.resourceId, amount })
    // Two payments signed before either was sent
    const both = [await sign(pay({ from, to, ...sum(10n) })), await sign(pay({ from, to, ...sum(10n) }))]
    for (const t of both) expect((await submit(a, t)).outcome).toBe('accepted')
    expect((await run(pay({ from, to, ...sum(181n) }))).outcome).toBe('deal:too_little')
    // The payee signs alone for money that isn't theirs
    const current = await a.terms(), drawn = await draw(current, { gives: [{ from: { owner: from, resourceId: p.usd.resourceId }, amount: 1n, to }], once: { id: onceNo(99) } }, below => a.needs(below))
    const alone = signDrawn(current, { ...drawn, deal: { ...drawn.deal, signers: [to], once: { ...drawn.deal.once, at: to } } }, [w.bob])
    expect((await enter(a, alone, { commandId: 'not-theirs' })).outcome).toBe('intent:no_say')
    const held = terms.aside(under.id, terms.hold({ owner: from, to, sum: sum(30n), until: terms.forDays(3) }))
    expect((await run(terms.setAside(held, from))).outcome).toBe('accepted')
    const [lot] = await a.lots(from)
    expect([lot!.aside.at, lot!.has, await a.lots(to), (await a.balances(from)).get(usd)]).toEqual([held.at, 30n, [lot], 150n])
    expect((await run(terms.capture(lot!, 25n, to))).outcome).toBe('accepted')
    expect([await a.balances(held.at), await a.lots()]).toEqual([new Map(), []])
    await settle()
    for (const l of [a, b]) expect([(await l.balances(from)).get(usd), (await l.balances(to)).get(usd)]).toEqual([155n, 45n])
  })

  it('lists no account that a late entry undid', async () => {
    const { p, a, b, sync, run, usd } = await setup(), [from, to] = [p.buyer.principalId, p.seller.principalId], sum = { resourceId: p.usd.resourceId, amount: 150n }
    // Paid out on the one device first, then set aside on the other, which has not heard of that
    expect((await run(pay({ from, to, ...sum }), b)).outcome).toBe('accepted')
    const held = terms.aside(under.id, terms.hold({ owner: from, to, sum, until: terms.forDays(3) }))
    expect((await run(terms.setAside(held, from))).outcome).toBe('accepted')
    expect([(await a.lots()).map(x => x.has), (await a.contracts({ program: under.id })).size]).toEqual([[150n], 1])
    await sync()
    expect((await a.balances(from)).get(usd)).toBe(50n)
    expect([await a.lots(), (await a.contracts({ program: under.id })).size, await a.lots(to)]).toEqual([[], 0, []])
  })

  it('finds what was given, by whom, and what is defined', async () => {
    const { p, a, b, sync, run, alice, bob } = await setup(), points = asset((await a.terms()), bob.principalId, { name: 'points' })
    expect((await run(defineAsset(points, bob.principalId, [{ to: alice.principalId, amount: 7n }]))).outcome).toBe('accepted')
    const purse = terms.aside(under.id, terms.said({ owner: alice.principalId, of: points.resourceId, amount: 5n, takers: [bob.principalId], until: terms.forDays(2) }))
    expect((await run(terms.setAside(purse, alice.principalId))).outcome).toBe('accepted')
    await sync()
    for (const l of [a, b]) {
      expect((await l.assets()).sort((x, y) => Number(x.supply.circulating - y.supply.circulating))).toMatchObject([{ definition: points.definition, supply: { circulating: 7n } }, { definition: p.usd.definition, supply: { circulating: 200n } }])
      expect((await l.lots()).map(x => [x.aside.terms.of, x.has])).toEqual([[points.resourceId, 5n]])
    }
    const termsTopic = `${LEDGER_DOMAIN}/book/state/${toHex(purse.at)}`
    expect((await a.session.held(termsTopic, a.session.nowMs()))?.program).toBe(toHex(under.id))
    const [lot] = await b.lots(bob.principalId)
    expect((await run(terms.takeAside(lot!.aside, 5n, { taker: bob.principalId, by: terms.speaking(bob.principalId) }), b)).outcome).toBe('accepted')
    expect((await b.balances(bob.principalId)).get(toHex(points.resourceId))).toBe(5n)
    // What only one device has is on the other's tables too, once it hears of it
    expect((await a.balances(bob.principalId)).size).toBe(0)
    await sync()
    expect((await a.balances(bob.principalId)).get(toHex(points.resourceId))).toBe(5n)
    // C11: once a terms account is fully spent, its child topic row is completely reclaimed (`over: true`)
    for (const l of [a, b]) {
      expect(await l.session.held(termsTopic, l.session.nowMs())).toBeNull()
      expect(await l.lots()).toEqual([])
    }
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
    await w.bind({ contracts: [account.bytes], assets: [usd], accounts: [{ owner: p, ...sum(100n) }] })
    const run = async (on: LedgerSession, plan: IntentPlan) => { const { outcome } = await w.run(plan, on, [friend]); await w.sync(); return outcome }
    const own = rules(group(1, p), { waitMs: 5_000n, helpers: group(1, friend.principalId) })
    expect(await run(a, pay({ from: p, to: newAccount(account.id, own), ...sum(100n) }))).toBe('accepted')
    // The other device finds it by whom it names
    const [[id, itsProgram]] = await b.contracts({ named: p }) as unknown as [[string, string]], mine = { at: fromHex(id), program: fromHex(itsProgram) }, by = (who: Uint8Array) => acting(mine, { signers: [who] })
    expect([mine.program, (await b.contracts({ named: p, program: usd.resourceId })).size, (await b.contracts({ at: mine.at })).size]).toEqual([account.id, 0, 1])
    expect(await run(b, pay({ from: by(l), to: l, ...sum(40n) }))).toBe('no:3')
    expect(await run(a, join(mine, { signers: [p] }, { who: l, weight: 1n }))).toBe('accepted')
    expect(await run(b, pay({ from: by(l), to: l, ...sum(40n) }))).toBe('accepted')
    // The phone lets the laptop's own key draw on the account, and the laptop takes that back
    expect(await run(a, decide(mine, { signers: [p] }, { rights: [right(LIMIT, usd.resourceId, l, { total: 10n })] }))).toBe('accepted')
    const draw = () => pay({ from: byRight(mine, { signers: [l] }, usd.resourceId, LIMIT), to: l, ...sum(5n) })
    expect(await run(b, draw())).toBe('accepted')
    expect(Right.decode((await b.state(mine.at, rightKey(LIMIT)))!)).toMatchObject({ taken: { all: 5n }, terms: { total: 10n } })
    expect(await run(b, decide(mine, { signers: [l] }, { revokes: [LIMIT] }))).toBe('accepted')
    expect([await a.state(mine.at, rightKey(LIMIT)), await run(b, draw())]).toEqual([null, 'no:6'])
    clock.t += 10
    expect(await run(b, change(mine, { signers: [l, friend.principalId] }, rules(group(1, l))))).toBe('accepted')
    expect(await run(a, pay({ from: by(p), to: p, ...sum(40n) }))).toBe('no:3')
    expect(await a.balances(mine.at)).toEqual(await b.balances(mine.at))
    expect(root(b)).toBe(root(a))
  }, 30_000)
})

describe('a ledger that a log binds', () => {
  it('is none until then, and says so', async () => {
    const { a, b, ref, alice, sign, submit } = await log()
    for (const l of [a, b]) {
      expect([l.binding, await l.refusal()]).toEqual([null, 'LEDGER_UNBOUND'])
      await expect(l.read({ kind: 'limits' })).rejects.toMatchObject({ code: 'LEDGER_UNBOUND' })
      await expect(l.contracts()).rejects.toMatchObject({ code: 'LEDGER_UNBOUND' })
    }
    expect(ref.logId).toEqual(fromHex(a.session.logId))
    await expect(sign({ signers: [alice.principalId] }).then(entry => submit(a, entry))).rejects.toMatchObject({ code: 'LEDGER_UNBOUND' })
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
    expect((await a.terms()).maxFuel).toBe(800_000n)
    clock.t += 10
    expect(await a.session.submitAuthority([await a.change({ config: { maxFuel: 500_000n } })])).toMatchObject({ ok: true })
    await sync()
    await settle()
    for (const l of [a, b]) expect([(await l.terms()).maxFuel, l.config.maxFuel, await l.balances(p.buyer.principalId)]).toEqual([500_000n, 500_000n, before])
    expect((await run(pay({ from: p.buyer.principalId, to: p.seller.principalId, resourceId: p.usd.resourceId, amount: 1n }), b)).outcome).toBe('accepted')
  })

  it('goes over to the money book that its rules name once somebody has announced it and its time has come', async () => {
    const { a, b, p, clock, sync, run } = await setup(), DAY = 86_400_000, limits = async () => Promise.all([a, b].map(async l => BookConfig.decode((await l.book()).config).maxFuel))
    const one = pay({ from: p.buyer.principalId, to: p.seller.principalId, resourceId: p.usd.resourceId, amount: 1n })
    // The rules that are there name the one that stands
    expect((await run({ book: true, signers: [p.seller.principalId] }, b)).outcome).toBe('book:stays')
    clock.t += 10
    const to = async () => { expect(await a.session.submitAuthority([await a.change({ config: { bookMaxFuel: 600_000n } })])).toMatchObject({ ok: true }); clock.t += 10; await sync() }
    await to()
    const from = Number(a.config.bookFrom)
    expect(from - clock.t).toBeGreaterThan(4 * DAY)
    // Nobody announced it in time: then it can't stand by then, and the one before goes on
    clock.t = from - 4 * DAY + 10
    expect([(await run({ book: true, signers: [p.seller.principalId] }, b)).outcome, (await run(one, b)).outcome, await limits()]).toEqual(['program:early', 'accepted', [800_000n, 800_000n]])
    clock.t = from + 10
    expect((await run(one, b)).outcome).toBe('accepted')
    // With a new time anybody can, also twice
    const { config } = a
    expect(await a.session.submitAuthority([await a.change({ config: { bookFrom: BigInt(clock.t + 5 * DAY) } })])).toMatchObject({ ok: true })
    clock.t += 10
    await sync()
    expect(a.config).toMatchObject({ book: config.book, bookConfig: config.bookConfig })
    for (let i = 0; i < 2; i++) expect((await run({ book: true, signers: [p.seller.principalId] }, b)).outcome).toBe('accepted')
    await sync()
    expect([(await run(one, b)).outcome, await limits()]).toEqual(['accepted', [800_000n, 800_000n]])
    await sync()
    clock.t = Number(a.config.bookFrom)
    expect([await limits(), (await run(one, a)).outcome]).toEqual([[600_000n, 600_000n], 'accepted'])
    await sync()
    expect(root(b)).toBe(root(a))
  })
})

import { afterEach, describe, expect, it } from 'vitest'
import { asset, byRight, escrow, ESCROW_RIGHTS, keySigner, pay, signTransition, type IntentPlan, type LedgerTerms, type Signer } from '@chronolog-ledger/kit'
import { program } from '@chronolog-ledger/kit/testing'
import { fromHex, toHex, type LogIdentity } from '@chronolog-ledger/core'
import { AUTHORITY_DOMAIN } from '@chronolog/peer-session'
import { MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { admitAs, createLedgerLog, createLogIdentity, LEDGER_DOMAIN, letIn, loadLedgerProgram, members, openLedger, VOTER, type LedgerSession } from './index.js'
import { onceNo } from './ordered.fixture.js'
import { beginning, enter, genesisOf, give, LedgerNetwork, ManualClock } from './testing.js'

/** Who votes is fixed for an hour, five minutes before it begins. */
const HOUR = 3_600_000, NEXT = 490_667 * HOUR, FIXED = NEXT - 300_000
const networks: LedgerNetwork[] = []
type Identity = LogIdentity
afterEach(async () => { for (const n of networks.splice(0)) await n.close() })

/** A ledger that its members settle: `voters` people with a device each, of whom the first `first` begin, and 100 coins at each of them. */
async function ledger(voters: number, first = voters, startMs = NEXT - HOUR / 2, most = 1) {
  const clock = new ManualClock(startMs), net = new LedgerNetwork(clock), owner = createLogIdentity(), people = Array.from({ length: voters }, () => createLogIdentity()), governors = Array.from({ length: 3 }, () => createLogIdentity()), confirms = createLogIdentity()
  networks.push(net)
  const { genesis, entries } = createLedgerLog({ creator: owner, createdAtMs: clock.t - 1_000, ...members({ first: people.slice(0, first).map(p => p.publicKeyHex), governors: governors.map(g => g.publicKeyHex), confirms: [{ key: confirms.publicKeyHex, most, untilMs: startMs + 24 * HOUR }] }),
    initialAuthority: [...people.flatMap((p, i) => admitAs(p.publicKeyHex, VOTER, `person-${i}`)), ...governors.flatMap((g, i) => admitAs(g.publicKeyHex, 'reader', `governor-${i}`))] })
  const stores = new Map([owner, ...people].map(p => [p, new MemoryBytesStore()] as const))
  const open = (who: typeof owner, store = stores.get(who)!) => openLedger({ genesis, identity: who, now: clock.now, after: clock.after, store })
  const o = await open(owner), all: LedgerSession[] = []
  for (const p of people) all.push(await open(p))
  await give(o, entries)
  const signers = people.map(p => keySigner(p)), ref: LedgerTerms = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN, maxFuel: 10_000_000n }
  const coin = asset(ref, signers[0]!.principalId, { name: 'coin', supply: 'fixed' })
  const account = program('account')
  await o.bind(await loadLedgerProgram(), genesisOf({ programs: [account.bytes], assets: [coin], accounts: signers.map(s => ({ owner: s.principalId, resourceId: coin.resourceId, amount: 100n })) }))
  net.linkAll(o, ...all)
  await net.exchange()
  let count = 0
  /** Member `by` enters this from their own device. */
  const plan = async (by: number, what: IntentPlan, on = all[by]!) => {
    const transition = signTransition({ ...ref, author: on.author }, { ...what, once: { id: onceNo(++count) } }, [signers[by]!])
    return { transition, id: (await enter(on, transition, { commandId: `entry-${count}` })).factId }
  }
  const send = async (from: number, to: number, amount: bigint, on = all[from]!) =>
    (await plan(from, pay({ from: signers[from]!.principalId, to: signers[to]!.principalId, resourceId: coin.resourceId, amount }), on)).id
  const balances = (on: LedgerSession) => Promise.all(signers.map(async s => (await on.balances(s.principalId)).get(toHex(coin.resourceId)) ?? 0n))
  return { clock, net, owner: o, genesis, governors, confirms, all, open, people, signers, coin, account: account.id, plan, send, balances }
}
const everywhere = (on: readonly LedgerSession[], id: string, status: string) => () => on.every(r => r.status(id) === status)

const votes = (on: LedgerSession, domain = LEDGER_DOMAIN) => on.session.votesOn(domain).length
const votersAt = (r: LedgerSession, ms: number) => {
  const { session } = r, policy = session.finality(AUTHORITY_DOMAIN).policy!
  return [...session.authority!.signerSegments(policy, Number.NEGATIVE_INFINITY).findLast(s => s.from <= ms)!.signers].sort()
}

/** The clock goes on to `until`, a second at a time where nobody has anything to do. */
async function pass(net: LedgerNetwork, clock: ManualClock, until: number) {
  while (clock.t < until) { await net.run(until - clock.t); clock.t = Math.min(until, clock.t + 1_000) }
}

describe('a ledger that its members settle', () => {
  it('settles a payment by one vote of each who is there, and for good once the minute is over', async () => {
    const { net, all, send, balances, owner } = await ledger(5)
    await net.run(20_000)
    const id = await send(0, 1, 30n)
    await net.exchange()
    expect(await net.run(1_000, everywhere([owner, ...all], id, 'accepted'))).toBe(true)
    expect(votes(all[0]!)).toBe(5)
    for (const r of all) expect([r.outcome(id), await balances(r)]).toEqual(['accepted', [70n, 130n, 100n, 100n, 100n]])
    expect(await net.run(70_000, everywhere(all, id, 'final'))).toBe(true)
  }, 240_000)

  it('says after one exchange that a payment lasts, and of none while an earlier one, for which there was too little, could still go through', async () => {
    const { net, clock, all, send, balances } = await ledger(5, 5, FIXED - 180_000)
    // In the hour in which the program was bound, a payment lasts only once the log's authority is final past it
    await pass(net, clock, NEXT + 60_000)
    const much = await send(0, 1, 130n), some = await send(0, 1, 60n), other = await send(2, 1, 10n), ids = [much, some, other]
    await net.exchange()
    expect(await net.run(5_000, () => all.every(r => ids.every(id => r.status(id) === 'accepted') && r.lasts(other)))).toBe(true)
    // 40 more for the payer, dated before both, would let the first one through and leave too little for the second
    for (const r of all) expect([r.outcome(much), r.outcome(some), r.lasts(much), r.lasts(some)]).toEqual(['row:too_little', 'accepted', false, false])
    expect(await net.run(70_000, () => all.every(r => r.lasts(some)))).toBe(true)
    expect(await balances(all[0]!)).toEqual([40n, 170n, 90n, 100n, 100n])
  }, 240_000)

  it('pays the same money once, also where it is spent on two devices at the same time; payments that cross all count', async () => {
    const { net, clock, all, people, open, send, balances } = await ledger(5), twin = await open(people[0]!, new MemoryBytesStore())
    net.linkAll(twin, all[1]!)
    await net.exchange()
    await net.run(20_000)
    clock.t++
    const twice = [await send(0, 1, 80n), await send(0, 2, 80n, twin)], others = [await send(3, 4, 60n), await send(4, 3, 50n)]
    await net.exchange()
    const ok = await net.run(30_000, () => [...twice, ...others].every(id => all.every(r => ['accepted', 'refused'].includes(r.status(id)!))))
    if (!ok) console.log('ST', clock.t, JSON.stringify([...twice, ...others].map(id => [all[0]!, all[1]!, twin].map(r => [r.status(id), r.outcome(id), r.stopped]))), JSON.stringify(all.map(r => [votes(r), r.session.nextVoteDueAt()! - clock.t])))
    expect(ok).toBe(true)
    const [one, two] = twice.map(id => all.map(r => r.outcome(id)))
    for (const of of [one!, two!]) expect(new Set(of).size).toBe(1)
    expect([one![0], two![0]].filter(o => o === 'accepted')).toHaveLength(1)
    const after = await Promise.all(all.map(balances)), paid = one![0] === 'accepted' ? [20n, 180n, 100n] : [20n, 100n, 180n]
    for (const b of after) expect(b).toEqual([...paid, 90n, 110n])
  }, 240_000)

  it('goes on while one is away; who is there an hour votes in the next one, and nobody else', async () => {
    const { net, clock, all, people, send, owner } = await ledger(6, 5, FIXED - 180_000)
    // The fifth goes, and the sixth, who never voted, is there
    net.cut(all[4]!)
    const there = all.filter(r => r !== all[4])
    await net.run(10_000)
    const before = await send(0, 5, 10n)
    await net.exchange()
    expect(await net.run(60_000, everywhere(there, before, 'accepted'))).toBe(true)
    const ids = (...at: number[]) => at.map(i => people[i]!.id).sort()
    expect(votersAt(all[0]!, clock.t)).toEqual(ids(0, 1, 2, 3, 4))
    await pass(net, clock, NEXT + 1_000)
    for (const r of [owner, ...there]) expect(votersAt(r, clock.t)).toEqual(ids(0, 1, 2, 3, 5))
    const mine = votes(all[5]!), after = await send(5, 0, 105n)
    await net.exchange()
    expect(await net.run(20_000, everywhere(there, after, 'accepted'))).toBe(true)
    const by = new Set(all[5]!.session.votesOn(LEDGER_DOMAIN).slice(mine).map(v => toHex(v.head.by)))
    expect([...by].sort()).toEqual(ids(0, 1, 2, 3, 5))
  }, 280_000)

  it('lets in whom somebody confirms, without a vote; a person has one vote however many devices, and the one who confirms has no other say', async () => {
    const { net, clock, all, open, confirms, genesis, owner, governors } = await ledger(5, 5, FIXED - 240_000), [phone, laptop, late] = Array.from({ length: 3 }, () => createLogIdentity()) as [Identity, Identity, Identity]
    const word = (who: Identity, accountId: string) => letIn(confirms, { logId: genesis.logId, deviceHex: who.publicKeyHex, accountId, nowMs: clock.t, untilMs: clock.t + HOUR })
    const come = async (who: Identity, says: ReturnType<typeof word>) => {
      const r = await open(who, new MemoryBytesStore())
      net.linkAll(r, ...all)
      await net.exchange()
      return { r, said: await r.session.submitAuthority(says) }
    }
    await net.run(5_000)
    const a = await come(phone, word(phone, 'ann')), b = await come(laptop, word(laptop, 'ann'))
    expect([a.said, b.said]).toMatchObject([{ ok: true }, { ok: true }])
    // The word for one device is none for another, and the number of accounts is used up
    expect((await come(late, word(phone, 'ann'))).said).toMatchObject({ ok: false, code: 'AUTHORITY_ATTESTATION_INVALID' })
    expect((await come(late, word(late, 'ben'))).said).toMatchObject({ ok: false, code: 'AUTHORITY_INVITE_EXHAUSTED' })
    await net.exchange()
    await pass(net, clock, NEXT + 1_000)
    const now = votersAt(all[0]!, clock.t), before = votersAt(all[0]!, NEXT - 1)
    expect([now.length, before.length]).toEqual([6, 5])
    expect(now.filter(id => !before.includes(id))).toHaveLength(1)
    expect([phone.id, laptop.id]).toEqual(expect.arrayContaining(now.filter(id => !before.includes(id))))
    for (const r of [owner, ...all, a.r, b.r]) expect(votersAt(r, clock.t)).toEqual(now)
    // Nor do they get a say in the rules by it
    expect(Object.keys(owner.session.authority!.latest().registers.signers.devices).sort()).toEqual(governors.map(g => g.id).sort())
    const own = await come(confirms, [{ relation: 'grant', subject: 'acct:ann', role: 'admin', target: 'page' }])
    expect(own.said.ok).toBe(false)
  }, 280_000)

  it('settles what a contract does like a payment, and a device that starts with nothing comes to the same state', async () => {
    const { net, clock, all, open, signers, plan, balances, coin, account } = await ledger(5), [buyer, seller] = signers as [Signer, Signer]
    const terms = { buyer: buyer.principalId, seller: seller.principalId, resourceId: coin.resourceId, amount: 40n, deadlineMs: BigInt(NEXT), document: new Uint8Array(32).fill(7) }
    const locked = await plan(0, escrow(account, buyer.principalId, terms))
    expect(await net.run(20_000, everywhere(all, locked.id, 'accepted'))).toBe(true)
    expect(all.map(r => r.outcome(locked.id))).toEqual(all.map(() => 'accepted'))
    const at = beginning(locked.transition), money = byRight(at, { signers: [buyer.principalId] }, coin.resourceId, [ESCROW_RIGHTS.release])
    const released = await plan(0, pay({ from: money, to: seller.principalId, resourceId: coin.resourceId, amount: 40n }))
    expect(await net.run(70_000, everywhere(all, released.id, 'final'))).toBe(true)
    const fresh = await open(createLogIdentity(), new MemoryBytesStore())
    net.linkAll(fresh, all[2]!)
    await net.exchange()
    await net.run(1_000)
    expect([fresh.status(released.id), fresh.outcome(released.id)]).toEqual(['final', 'accepted'])
    for (const r of [...all, fresh]) expect(await balances(r)).toEqual([60n, 140n, 100n, 100n, 100n])
    expect(clock.t).toBeLessThan(FIXED)
  }, 240_000)
})

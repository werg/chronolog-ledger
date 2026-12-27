import { describe, expect, it } from 'vitest'
import { asset, drawUp, keySigner, pay, signDrawn, signFee, signTransition, unsignedPayload, Wallet, type IntentPlan } from '@chronolog-ledger/kit'
import { sha256, toHex, utf8, type Cost, type Fees } from '@chronolog-ledger/core'
import { BFT, ONE, onceNo, openLog, OWNED, type Kind } from './ordered.fixture.js'
import { createLogIdentity } from './index.js'
import { enter, genesisOf } from './testing.js'
import { transitionPayload, type LedgerSession, type LedgerTransition } from './ledger-session.js'

/** A ledger that takes fees (Spec 20 §2.5), on real sessions: members by their share, strangers by their money. The rule itself is in `conformance/fee-scenarios.ts`. */
const DAY = 86_400_000, TILL = sha256(utf8('the till')), PRICE = 2n, HAVE = 10_000_000n
/** What a payment costs that shows the log's word for its author, and what one costs that doesn't have to. */
const SHOWS = 20_000n

async function setup(kind: Kind, units = 300_000n) {
  const log = await openLog(kind, 0, 1_000 * DAY), { alice, bob, ref, a, b, net, clock, m } = log, [mine, theirs] = [keySigner(alice), keySigner(bob)]
  const stranger = createLogIdentity(), outside = keySigner(stranger), coin = asset(ref, mine.principalId, { name: 'coin', supply: 'fixed' })
  const fees: Fees = { to: TILL, asset: coin.resourceId, price: PRICE, share: { units, lastsMs: BigInt(4 * DAY), audience: 'writer', windowMs: BigInt(DAY) } }
  await log.start(genesisOf({ assets: [coin], accounts: [mine, theirs, outside].map(p => ({ owner: p.principalId, resourceId: coin.resourceId, amount: HAVE })) }), m, { fees })
  const s = await log.open(stranger), all = [a, b, s, ...m]
  net.linkAll(s, a, b)
  await net.settle()
  let count = 0
  const plan = (on: LedgerSession, amount: bigint): IntentPlan => ({ ...pay({ from: on.author, to: theirs.principalId, resourceId: coin.resourceId, amount }), once: { id: onceNo(++count) } })
  /** `on` pays bob out of the account of its own key. */
  const drawn = (on: LedgerSession, amount: bigint) => { clock.t++; return signTransition({ ...ref, author: on.author }, plan(on, amount), [mine, theirs, outside]) }
  const has = async (on: LedgerSession, who: Uint8Array) => (await on.balances(who)).get(toHex(coin.resourceId)) ?? 0n
  /** Time goes by, and whoever signs for the log does so where that is due. */
  const wait = async (ms: number) => { clock.t += ms; for (let i = 0; i < 2; i++) { for (const r of [a, b, ...m]) await r.session.signRights(); await net.settle(); clock.t += 20_000 } }
  const cost = async (on: LedgerSession, t: LedgerTransition) => (await on.cost(transitionPayload(t)))?.most ?? 0n
  /** Enters it at whatever it costs, up to `most`, and says how much that is. */
  const entered = async (on: LedgerSession, t: LedgerTransition, most = 0n) => {
    const it = await cost(on, t), { outcome, factId } = await enter(on, t, { commandId: `entry-${++count}`, most })
    await net.settle()
    return { outcome, cost: it, factId }
  }
  return { ...log, s, all, mine, theirs, outside, coin, plan, drawn, has, wait, cost, entered }
}

describe('a ledger that takes fees', () => {
  it.each([ONE, OWNED, BFT])('takes nothing from a member within their share: $name', async kind => {
    const { a, b, all, drawn, has, wait, theirs, cost, entered } = await setup(kind)
    // Until the log's signers have signed who its members are, nobody can show that they are one. Bob's device asks them to
    const first = await cost(b, drawn(b, 1n))
    expect(first).toBeGreaterThan(0n)
    await wait(20_000)
    expect(await entered(b, drawn(b, 2n))).toMatchObject({ outcome: 'accepted', cost: 0n })
    expect(await entered(a, drawn(a, 5n))).toMatchObject({ outcome: 'accepted', cost: 0n })
    expect(await Promise.all(all.map(on => has(on, TILL)))).toEqual(all.map(() => 0n))
    expect(await Promise.all(all.map(on => has(on, theirs.principalId)))).toEqual(all.map(() => HAVE + 5n))
  }, 120_000)

  it('takes from a member what is beyond their share, if they agreed to it, and nothing on the next day', async () => {
    const { a, b, all, drawn, has, wait, mine, cost, entered } = await setup(ONE, 30_000n)
    await cost(b, drawn(b, 1n))
    await wait(20_000)
    const t = drawn(a, 5n), work = await a.bound(transitionPayload(t))
    // The first one brings the log's word too
    expect(work + SHOWS).toBeLessThan(30_000n)
    expect(await entered(a, t)).toMatchObject({ outcome: 'accepted', cost: 0n })
    const next = drawn(a, 5n), due = await cost(a, next)
    expect(due).toBe((2n * work + SHOWS - 30_000n) * PRICE)
    await expect(enter(a, next, { commandId: 'too-dear', most: due - 1n })).rejects.toMatchObject({ code: 'LEDGER_COSTS_MORE' })
    expect(await entered(a, next, due)).toMatchObject({ outcome: 'accepted', cost: due })
    expect(await Promise.all(all.map(on => has(on, TILL)))).toEqual(all.map(() => due))
    expect(await has(b, mine.principalId)).toBe(HAVE - 10n - due)
    await wait(DAY)
    expect(await entered(a, drawn(a, 1n))).toMatchObject({ outcome: 'accepted', cost: 0n })
  }, 120_000)

  it('shows the log\'s word again before it is too old', async () => {
    const { a, b, clock, drawn, wait, cost, entered } = await setup(ONE)
    await cost(b, drawn(b, 1n))
    await wait(20_000)
    const number = a.session.showRight({ asker: '', question: 'writer', action: null, account: null, channel: null, until: null })!.right.seat
    const until = async () => (await a.read({ kind: 'share', seat: number, nowMs: BigInt(clock.t), device: a.author }))[0]!.until
    expect(await until()).toBe(null)
    await entered(a, drawn(a, 1n))
    const first = (await until())!
    // Four days from when the signers signed it
    expect(Number(first)).toBeGreaterThan(clock.t + 3 * DAY)
    await wait(DAY)
    expect(await entered(a, drawn(a, 1n))).toMatchObject({ outcome: 'accepted', cost: 0n })
    expect(await until()).toBe(first)
    await wait(1.5 * DAY)
    expect(await entered(a, drawn(a, 1n))).toMatchObject({ outcome: 'accepted', cost: 0n })
    expect(await until()).toBeGreaterThan(first + BigInt(DAY))
  }, 120_000)

  it('goes by no word of the signers that is too old, and by a new one once they are back', async () => {
    const { a, b, clock, drawn, wait, cost, entered } = await setup(ONE)
    await cost(b, drawn(b, 1n))
    await wait(20_000)
    expect(await entered(b, drawn(b, 1n))).toMatchObject({ outcome: 'accepted', cost: 0n })
    // Nobody signs anything for days: what there is wouldn't make it free, and isn't shown for nothing
    clock.t += 5 * DAY
    const t = drawn(b, 1n)
    expect(await cost(b, t)).toBe(await b.bound(transitionPayload(t)) * PRICE)
    await wait(1_000)
    expect(await entered(b, drawn(b, 1n))).toMatchObject({ outcome: 'accepted', cost: 0n })
    expect(await cost(a, drawn(a, 1n))).toBe(0n)
  }, 120_000)

  it('takes a request that is made again for the same one, though the share is used up by it', async () => {
    const { s, all, drawn, has, cost } = await setup(ONE), t = drawn(s, 1n), most = await cost(s, t), first = await enter(s, t, { commandId: 'twice', most })
    expect(await enter(s, t, { commandId: 'twice', most })).toEqual(first)
    const { a, b, wait, ...m } = await setup(ONE, 30_000n), free = m.drawn(b, 1n)
    await m.cost(b, free)
    await wait(20_000)
    const one = await enter(b, free, { commandId: 'twice' })
    expect(one.outcome).toBe('accepted')
    expect(await m.cost(b, free)).toBeGreaterThan(0n)
    expect(await enter(b, free, { commandId: 'twice' })).toEqual(one)
    expect([await has(all[2]!, TILL), await m.has(b, TILL)]).toEqual([most, 0n])
  }, 120_000)

  it('takes from a stranger who pays, also for what it refuses then, and lets nobody else in', async () => {
    const { s, a, all, net, open, ref, drawn, has, outside, cost, entered } = await setup(BFT)
    const t = drawn(s, 7n), due = await cost(s, t)
    expect(due).toBe(await s.bound(transitionPayload(t)) * PRICE)
    await expect(enter(s, t, { commandId: 'for-nothing' })).rejects.toMatchObject({ code: 'LEDGER_COSTS_MORE' })
    expect((await entered(s, t, due)).outcome).toBe('accepted')
    // It has the money for the work, and not for what it wants to pay
    const over = drawn(s, HAVE), more = await cost(s, over), { outcome, factId } = await entered(s, over, more)
    expect(outcome).toBe('row:too_little')
    await net.settle()
    expect(all.map(on => on.outcome(factId))).toEqual(all.map(() => 'row:too_little'))
    expect(await Promise.all(all.map(on => has(on, TILL)))).toEqual(all.map(() => due + more))
    expect(await has(a, outside.principalId)).toBe(HAVE - 7n - due - more)
    // Of somebody without any money nothing stays anywhere
    const other = createLogIdentity(), poor = await open(other)
    net.linkAll(poor, a)
    await net.settle()
    const nothing = signTransition({ ...ref, author: poor.author }, { signers: [poor.author], once: { id: onceNo(5_000) } }, [keySigner(other)])
    const written = await entered(poor, nothing, 10n ** 9n)
    expect(written.outcome).toBe('fee:not_covered')
    expect(all.filter(on => on.session.knownFact(on.domain, written.factId))).toEqual([])
  }, 120_000)

  it('gives no share to somebody who left the log, once the last word for them is too old, and leaves them all their money', async () => {
    const { a, b, bob, net, drawn, has, wait, theirs, cost, entered } = await setup(ONE)
    await cost(b, drawn(b, 1n))
    await wait(20_000)
    expect(await entered(b, drawn(b, 1n))).toMatchObject({ outcome: 'accepted', cost: 0n })
    expect(await a.session.submitAuthority([{ relation: 'revoke_device', principalHex: bob.id }])).toMatchObject({ ok: true })
    await net.settle()
    await wait(5 * DAY)
    const t = drawn(b, 1n), due = await cost(b, t)
    expect(due).toBe(await b.bound(transitionPayload(t)) * PRICE)
    expect((await entered(b, t, due)).outcome).toBe('accepted')
    expect(await has(a, theirs.principalId)).toBe(HAVE - due)
  }, 120_000)

  it('is said to the person before they sign', async () => {
    const { s, outside, coin, plan, net } = await setup(ONE), asked: (Cost | null)[] = [], wallet = new Wallet(s, outside, (_, __, cost) => { asked.push(cost); return true })
    expect((await wallet.send(plan(s, 3n)))?.outcome).toBe('accepted')
    await net.settle()
    expect(asked).toEqual([{ asset: coin.resourceId, most: expect.any(BigInt), by: outside.principalId, number: null }])
  }, 60_000)

  it('is paid by whose money it is, where another key writes the entry, once for each signature', async () => {
    const { s, all, outside, mine, theirs, coin, plan, has, net, wait } = await setup(ONE), costs: bigint[] = []
    // Alice's key is a passkey here, say. The stranger's device writes for her and has a purse of its own, which stays as it is
    const wallet = new Wallet(s, mine, (_, __, cost) => { expect(cost?.by).toEqual(mine.principalId); costs.push(cost!.most); return true })
    const hers = (amount: bigint): IntentPlan => ({ ...plan(s, amount), ...pay({ from: mine.principalId, to: theirs.principalId, resourceId: coin.resourceId, amount }) })
    // One after the other, before anybody else has seen the first
    for (const n of [3n, 4n]) expect((await wallet.send(hers(n)))?.outcome).toBe('accepted')
    await net.settle()
    const paid = costs.reduce((a, b) => a + b)
    expect(costs).toHaveLength(2)
    for (const on of all) expect([await has(on, outside.principalId), await has(on, mine.principalId), await has(on, TILL)]).toEqual([HAVE, HAVE - 7n - paid, paid])
    // Her signature is for that entry alone. What is brought again with it is refused, and costs nobody anything
    const drawn = drawUp(await s.terms(), hers(5n)), body = drawn.body, cost = (await s.cost(unsignedPayload(await s.terms(), drawn), mine.principalId))!, fee = signFee(mine, body, cost)!
    const intent = signDrawn(await s.terms(), drawn, [mine]), other = signDrawn(await s.terms(), drawUp(await s.terms(), hers(6n)), [mine])
    expect((await enter(s, other, { commandId: 'other', fee })).outcome).toBe('fee:not_agreed')
    expect((await enter(s, intent, { commandId: 'own', fee })).outcome).toBe('accepted')
    expect((await enter(s, other, { commandId: 'late', fee: signFee(mine, other.intent.body, cost) })).outcome).toBe('fee:other_number')
    await wait(0)
    for (const on of all) expect([await has(on, outside.principalId), await has(on, TILL)]).toEqual([HAVE, paid + cost.most])
    // Several are drawn up at once, and entered the last one first
    const terms = await s.terms(), drafts = await Promise.all([1n, 2n, 3n, 4n, 5n].map(async n => {
      const drawn = drawUp(terms, hers(n)), cost = await s.cost(unsignedPayload(terms, drawn), mine.principalId)
      return { intent: signDrawn(terms, drawn, [mine]), fee: signFee(mine, drawn.body, cost) }
    }))
    expect(new Set(drafts.map(d => d.fee!.number)).size).toBe(5)
    for (const [i, { intent, fee }] of drafts.reverse().entries()) expect((await enter(s, intent, { commandId: 'draft ' + i, fee })).outcome).toBe('accepted')
  }, 60_000)
})

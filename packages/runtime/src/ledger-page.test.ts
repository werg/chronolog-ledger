import { afterEach, describe, expect, it } from 'vitest'
import { admitAs, createLogIdentity, notaryPolicy, type DomainOptions } from '@chronolog/peer-session'
import { MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { createLog, generateEpochKey, groupEpoch, LogApplicationSession, LogService } from '@chronolog/peer-session/log-service'
import { fromHex, sha256, toHex, utf8 } from '@chronolog-ledger/core'
import { ESCROW_RIGHTS, keySigner, newOnce, pay, rightKey, signTransition, Wallet, type IntentPlan, type IntentReview } from '@chronolog-ledger/kit'
import { loadLedgerProgram } from './content.js'
import { LEDGER_DOMAIN, ledgerPageTopics, LedgerSession, transitionPayload } from './ledger-session.js'
import { beginning, enter, genesisOf, purchase } from './testing.js'

const open: LogApplicationSession[] = []
afterEach(async () => { await Promise.all(open.splice(0).map(app => app.close())) })

/** A page as Tendriller makes one: its log at the page's service, the app's topics in one domain, the ledger's in its own, two people's devices. */
async function page(sealed: boolean) {
  const host = new LogService({ identity: createLogIdentity(), store: new MemoryBytesStore() })
  const owner = createLogIdentity(), member = createLogIdentity(), group = 'a1'.repeat(32), key = generateEpochKey()
  const domain = (domain: string, topics: string[], more: Partial<DomainOptions> = {}): DomainOptions =>
    ({ domain, topics, isDefaultDomain: false, ...(sealed ? { privacy: { content: { group } } } : {}), ...more })
  const genesis = await createLog(host, { creator: owner, finality: notaryPolicy(host.info().voterId, { quietMs: 1_500, intervalMs: 0 }),
    domains: [domain('app', ['notes'], { isDefaultDomain: true }), domain(LEDGER_DOMAIN, Object.keys(ledgerPageTopics()))],
    initialAuthority: admitAs(member.id, 'writer'), ...(sealed ? { initialGroups: [groupEpoch(group, key)] } : {}) })
  const device = async (identity: typeof owner) => {
    const app = await LogApplicationSession.open({ genesis, host, identity, store: new MemoryBytesStore(), syncIntervalMs: 0, checkpoints: { trust: 'none', publishEvery: 0 } })
    open.push(app)
    if (sealed) app.session.setGroupKey(group, key)
    await app.sync()
    return { app, ledger: LedgerSession.on(app) }
  }
  const a = await device(owner), b = await device(member), people = [owner, member].map(keySigner), [mine, theirs] = people
  const ref = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN, maxFuel: 10_000_000n }, p = purchase(ref, mine!, theirs!, { purchases: 2, deadlineMs: BigInt(Date.now() + 3_600_000) })
  const sync = async () => { for (const { app } of [a, b, a]) await app.sync() }
  return { a, b, p, sync, owner: mine!, member: theirs!, sign: (on: LedgerSession, plan: IntentPlan) => signTransition({ ...ref, author: on.author }, { ...plan, once: { id: newOnce(), ...plan.once } }, people) }
}

describe('the ledger of an app\'s page', () => {
  it.each([['public', false], ['encrypted', true]])('is bound by the owner and used from two devices: a %s page', async (_, sealed) => {
    const { a, b, p, sync, sign } = await page(sealed)
    // The page reserved the domain; until its owner makes the ledger there is none
    expect(await a.ledger.refusal()).toBe('LEDGER_UNBOUND')
    await a.ledger.bind(await loadLedgerProgram(), genesisOf(p.start))
    await sync()
    expect([await a.ledger.refusal(), await b.ledger.refusal()]).toEqual([null, null])
    const lock = sign(a.ledger, p.lock(sha256(utf8('Purchase one desk.')))), escrow = beginning(lock)
    expect((await enter(a.ledger, lock, { commandId: 'fund-1' })).outcome).toBe('accepted')
    await sync()
    expect(await b.ledger.balances(escrow.thing)).toEqual(new Map([[toHex(p.usd.resourceId), 100n]]))
    // The other device enters what the buyer signed
    const released = await enter(b.ledger, sign(b.ledger, p.release(escrow)), { commandId: 'release-1', keys: [p.buyer.publicKey] })
    expect(released.outcome).toBe('accepted')
    expect((await enter(b.ledger, sign(b.ledger, p.release(escrow)), { commandId: 'release-2', keys: [p.buyer.publicKey] })).outcome).toBe('row:too_little')
    await sync()
    expect(await a.ledger.balances(p.seller.principalId)).toEqual(await b.ledger.balances(p.seller.principalId))
    const paid = { kind: 'state', thing: escrow.thing, rowKey: rightKey(ESCROW_RIGHTS.release) } as const
    expect([a.ledger.status(released.factId), (await a.ledger.readFinal(paid)).kind]).toEqual(['provisional', 'pending'])
    // The page's service makes it final; nobody waited for it above
    await expect.poll(async () => { await sync(); return [a, b].map(x => x.ledger.status(released.factId)) }, { timeout: 60_000 }).toEqual(['final', 'final'])
    expect(await a.ledger.readFinal(paid)).toMatchObject({ kind: 'final', answers: await b.ledger.read(paid) })
  }, 120_000)

  it('has a share of free work for its members, by what the page\'s service brings of them', async () => {
    const { a, b, p, sync, sign, member } = await page(false), till = sha256(utf8('the till')), usd = p.usd.resourceId, day = 86_400_000n
    await a.ledger.bind(await loadLedgerProgram(), genesisOf(p.start), { fees: { to: till, asset: usd, price: 1n, share: { units: 1_000_000n, lastsMs: 7n * day, audience: 'writer', windowMs: day } } })
    await sync()
    const cost = () => b.ledger.cost(transitionPayload(sign(b.ledger, { signers: [member.principalId] })))
    // The first question tells the log that somebody goes by its members, and the next syncs bring the signers' word
    await expect.poll(async () => { const it = await cost(); await sync(); return it }, { timeout: 60_000, interval: 500 }).toBe(null)
    expect((await enter(b.ledger, sign(b.ledger, { signers: [member.principalId] }), { commandId: 'free' })).outcome).toBe('accepted')
    await sync()
    expect((await a.ledger.balances(till)).size).toBe(0)
  }, 120_000)

  it('signs only what its person approved', async () => {
    const { a, b, p, sync, owner, member } = await page(true)
    await a.ledger.bind(await loadLedgerProgram(), genesisOf(p.start))
    await sync()
    const shown: IntentReview[] = [], answers = [true, false], wallet = new Wallet(a.ledger, owner, review => { shown.push(review); return answers.shift()! })
    const entry = { resourceId: p.usd.resourceId, amount: 30n }, payment = pay({ from: owner.principalId, to: member.principalId, ...entry })
    expect((await wallet.send(payment))?.outcome).toBe('accepted')
    expect(await wallet.send(payment)).toBeNull()
    expect(shown.map(s => s.gives)).toEqual([[entry], [entry]])
    await sync()
    expect((await b.ledger.balances(member.principalId)).get(toHex(p.usd.resourceId))).toBe(30n)
  }, 60_000)
})

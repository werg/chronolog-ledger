import { afterEach, describe, expect, it } from 'vitest'
import { admitAs, createLogIdentity, notaryPolicy, readSessionEffects, type DomainOptions } from '@chronolog/peer-session'
import { MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { createLog, generateEpochKey, groupEpoch, LogApplicationSession, LogService } from '@chronolog/peer-session/log-service'
import { fromHex, sha256, toHex, utf8 } from '@chronolog-ledger/core'
import { deposit, freshOutput, keySigner, pay, signTransition, Wallet, type IntentReview } from '@chronolog-ledger/kit'
import { purchase } from '@chronolog-ledger/kit/testing'
import { loadLedgerContent } from './content.js'
import { LEDGER_DOMAIN, ledgerPageTopics, LedgerSession } from './ledger-session.js'

const open: LogApplicationSession[] = []
afterEach(async () => { await Promise.all(open.splice(0).map(app => app.close())) })

/** A page as Tendriller makes one: its log at the page's service, the app's topics in one domain, the ledger's in its own, two people's devices. */
async function page(sealed: boolean) {
  const host = new LogService({ identity: createLogIdentity(), store: new MemoryBytesStore() })
  const owner = createLogIdentity(), member = createLogIdentity(), group = 'a1'.repeat(32), key = generateEpochKey()
  const domain = (domain: string, topics: string[], more: Partial<DomainOptions> = {}): DomainOptions =>
    ({ domain, topics, isDefaultDomain: false, ...(sealed ? { privacy: { content: { group } } } : {}), ...more })
  const topics = Object.keys(ledgerPageTopics())
  const genesis = await createLog(host, { creator: owner, finality: notaryPolicy(host.info().anchorKeyHex, { slackMs: 1_500, intervalMs: 0 }),
    domains: [domain('app', ['notes'], { isDefaultDomain: true }), domain(LEDGER_DOMAIN, topics)],
    initialAuthority: admitAs(member.publicKeyHex, 'writer'), ...(sealed ? { initialGroups: [groupEpoch(group, key)] } : {}) })
  const device = async (identity: typeof owner) => {
    const app = await LogApplicationSession.open({ genesis, host, identity, store: new MemoryBytesStore(), syncIntervalMs: 0, checkpoints: { trust: 'none', publishEvery: 0 } })
    open.push(app)
    if (sealed) app.session.setGroupKey(group, 1, key)
    await app.sync()
    return { app, ledger: await LedgerSession.on(app, { content: await loadLedgerContent() }) }
  }
  const a = await device(owner), b = await device(member)
  const p = purchase({ logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN, authorityCutMs: 1n, maxFuel: 10_000_000n }, keySigner(owner), keySigner(member), { coins: 2, deadlineMs: BigInt(Date.now() + 3_600_000) })
  const sync = async () => { for (const { app } of [a, b, a]) await app.sync() }
  return { a, b, p, sync, owner: keySigner(owner), member: keySigner(member), sign: (plan: Parameters<typeof signTransition>[1]) => signTransition(p.ledger, plan, [keySigner(owner), keySigner(member)]) }
}

describe('the ledger of an app\'s page', () => {
  it.each([['public', false], ['encrypted', true]])('is bound by the owner and used from two devices: a %s page', async (_, sealed) => {
    const { a, b, p, sync, sign } = await page(sealed)
    // The page reserved the domain; until its owner sets the ledger up there is none
    expect(a.ledger.registrationRefusal()).toBe('INTERPRETER_UNREGISTERED')
    await a.ledger.register()
    await a.ledger.bind(p.genesis)
    await sync()
    expect([a, b].map(x => x.ledger.registrationRefusal())).toEqual([null, null])
    const deal = p.agree(sha256(utf8('Purchase one desk.'))), lock = p.lock(p.coins[0]!, deal), escrowed = freshOutput(sign(lock).intent.body, 0)
    const funded = await a.ledger.submit(sign(lock), { commandId: 'fund-1' })
    expect(funded, funded.detail).toMatchObject({ outcome: 'accepted', effects: [] })
    await sync()
    expect(await b.ledger.object(toHex(escrowed.objectId))).toMatchObject({ resources: [deal.deal.asset] })
    // The other device settles it, and what the escrow owes the outside is released in the same fact
    const released = await b.ledger.submit(sign(p.settle(escrowed, deal, 'Release')), { commandId: 'release-1' })
    expect(released, released.detail).toMatchObject({ outcome: 'accepted' })
    expect(released.effects).toHaveLength(1)
    const twice = await b.ledger.submit(sign(p.settle(escrowed, deal, 'Refund')), { commandId: 'refund-1' })
    expect(twice.outcome).toBe('object:already_consumed')
    await sync()
    expect(await a.ledger.read()).toEqual(await b.ledger.read())
    expect(a.ledger.status(released.factId)).toBe('provisional')
    expect(await a.ledger.finalRelease(released.effects[0]!)).toBeNull()
    // The page's service closes the window; nobody waited for it above
    await new Promise(r => setTimeout(r, 1_700))
    await sync(); await sync()
    expect([a, b].map(x => x.ledger.status(released.factId))).toEqual(['final', 'final'])
    expect(await a.ledger.finalRelease(released.effects[0]!)).toMatchObject({ record: { destination: 'payouts' } })
  }, 60_000)

  it('signs only what its person approved', async () => {
    const { a, b, p, sync, owner, member } = await page(true)
    await a.ledger.register()
    await a.ledger.bind(p.genesis)
    await sync()
    const shown: IntentReview[] = [], answers = [true, true, false]
    const wallet = new Wallet(a.ledger, owner, review => { shown.push(review); return answers.shift()! })
    const { resourceId } = p.coins[1]!.resources[0]!, payment = pay({ from: owner.principalId, to: member.principalId, resourceId, amount: 30n })
    expect((await wallet.send(deposit(p.coins[1]!, owner.principalId)))?.outcome).toBe('accepted')
    expect((await wallet.send(payment))?.outcome).toBe('accepted')
    expect(await wallet.send(payment)).toBeNull()
    expect(shown.map(s => s.gives)).toEqual([[], [{ resourceId, amount: 30n }], [{ resourceId, amount: 30n }]])
    await sync()
    expect((await b.ledger.balances(toHex(member.principalId))).get(toHex(resourceId))).toBe(30n)
  }, 60_000)
})

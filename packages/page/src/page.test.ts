import { afterEach, beforeAll, describe, expect, it } from 'vitest'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { MessageChannel } from 'node:worker_threads'
import { admitAs, createLogIdentity, notaryPolicy, type DomainOptions } from '@chronolog/peer-session'
import { MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { connectLogApplication, createLog, LogApplicationSession, LogService, serveLogApplication, type LogOwnerAccess, type LogOwnerPort } from '@chronolog/peer-session/log-service'
import type * as Client from './client.js'
import type { ledgerExtension } from './worker.js'
import { buildPageFiles } from './build.js'

/** What a page gets: the built files, and nothing of this repository's sources. */
let page: typeof Client, extension: ReturnType<typeof ledgerExtension>, program: Uint8Array
beforeAll(async () => {
  const dir = await mkdtemp(join(tmpdir(), 'ledger-page-')), files = await buildPageFiles()
  try {
    for (const [name, content] of Object.entries(files)) await writeFile(join(dir, name), content)
    program = files['ledger.wasm']
    // Every visit loads them. With Chronolog's process compiler in it the first was 15 MB
    expect(files['worker-extensions.mjs'].length).toBeLessThan(5_000_000)
    page = await import(/* @vite-ignore */ join(dir, 'ledger.mjs')) as typeof Client
    extension = (await import(/* @vite-ignore */ join(dir, 'worker-extensions.mjs')) as { default: typeof extension }).default
  } finally { await rm(dir, { recursive: true }) }
}, 120_000) // building the two files takes over 10 s on a busy machine
const closing: (() => unknown)[] = []
afterEach(async () => { for (const close of closing.splice(0).reverse()) await close() })

type Identity = ReturnType<typeof createLogIdentity>
async function devices(...others: Identity[]) {
  const host = new LogService({ identity: createLogIdentity(), store: new MemoryBytesStore() }), owner = createLogIdentity()
  const domain = (domain: string, topics: string[], isDefaultDomain: boolean): DomainOptions => ({ domain, topics, isDefaultDomain, ...(isDefaultDomain ? {} : { factFuel: page.LEDGER_FACT_FUEL }) })
  const genesis = await createLog(host, { creator: owner, finality: notaryPolicy(host.info().anchorKeyHex, { slackMs: 1_500, intervalMs: 0 }),
    domains: [domain('app', ['notes'], true), domain(page.LEDGER_DOMAIN, Object.keys(page.ledgerPageTopics()), false)],
    initialAuthority: others.flatMap(o => admitAs(o.publicKeyHex, 'writer')) })
  const open = async (identity: Identity, access: LogOwnerAccess = 'admin', store = new MemoryBytesStore()) => {
    const app = await LogApplicationSession.open({ genesis, host, identity, store, syncIntervalMs: 0, checkpoints: { trust: 'none', publishEvery: 0 } })
    await app.sync()
    const { port1, port2 } = new MessageChannel(), served = await extension({ app, identity })
    const stop = serveLogApplication(app, port1 as unknown as LogOwnerPort, { access, extensions: served as never })
    const tab = await connectLogApplication(port2 as unknown as LogOwnerPort)
    closing.push(() => app.close(), () => { stop(); served.close(); port1.close(); port2.close() })
    return { app, store, ledger: page.ledgerClient(tab as unknown as Client.PageSession) }
  }
  const all = [await open(owner), ...await Promise.all(others.map(o => open(o)))]
  return { all, open, identity: owner, sync: async () => { for (const { app } of [...all, all[0]!]) await app.sync() } }
}

describe('the ledger a page ships', () => {
  it('is set up by the page\'s owner, issues money and pays with it, each after its person agreed', async () => {
    const { all: [a, b], sync } = await devices(createLogIdentity())
    expect(await a!.ledger.status()).toMatchObject({ refusal: 'LEDGER_UNBOUND', ref: null })
    await expect(b!.ledger.setUp(program)).rejects.toThrow()
    const { ref, me: owner } = await a!.ledger.setUp(program)
    await expect(a!.ledger.setUp(program)).rejects.toMatchObject({ code: 'LEDGER_EXISTS' })
    await sync()
    const { me: member, refusal } = await b!.ledger.status()
    expect(refusal).toBeNull()

    const points = page.asset(ref!, owner.principalId, { name: 'points' }), id = page.toHex(points.resourceId)
    const issued = await a!.ledger.send(page.defineAsset(points, [{ to: owner.principalId, amount: 100n }]), () => true)
    expect(issued).toMatchObject({ outcome: 'accepted' })
    const pay = page.pay({ from: owner.principalId, to: member.principalId, resourceId: points.resourceId, amount: 30n })
    // Declined: nothing is signed, and the proposal is gone
    let shown = ''
    expect(await a!.ledger.send(pay, (review, proposal) => { shown = proposal.id; expect(review.gives).toEqual([{ resourceId: points.resourceId, amount: 30n }]); return false })).toBeNull()
    await expect(a!.ledger.approve(shown)).rejects.toMatchObject({ code: 'LEDGER_PROPOSAL_UNKNOWN' })
    await expect(a!.ledger.send(pay, () => { throw new Error('dialog') })).rejects.toThrow('dialog')
    await expect(a!.ledger.approve(shown)).rejects.toMatchObject({ code: 'LEDGER_PROPOSAL_UNKNOWN' })
    const paid = await a!.ledger.send(pay, () => true)
    expect(paid).toMatchObject({ outcome: 'accepted' })
    await a!.ledger.send(page.setAside({ from: owner.principalId, by: member.principalId, sum: { resourceId: points.resourceId, amount: 5n }, until: page.forDays(3) }), () => true)
    await sync()
    expect([await b!.ledger.balances(owner.principalId), await b!.ledger.balances(member.principalId)]).toEqual([new Map([[id, 65n]]), new Map([[id, 30n]])])
    const [[rowId, row]] = await b!.ledger.rows({ named: member.principalId }) as unknown as [[string, Client.LaidRow]]
    expect(row).toMatchObject({ owner: owner.principalId, amount: 5n })
    expect(await b!.ledger.row(rowId)).toEqual(row)
    expect(await b!.ledger.assets()).toMatchObject([{ definition: points, supply: { circulating: 100n } }])
    expect(await b!.ledger.fact(paid!.factId)).toEqual({ status: 'provisional', outcome: 'accepted' })
  })
  it('settles between two people who each sign on their own device', async () => {
    const { all: [a, b], sync } = await devices(createLogIdentity())
    const { ref, me: x } = await a!.ledger.setUp(program)
    await sync()
    const { me: y } = await b!.ledger.status(), points = page.asset(ref!, x.principalId, { name: 'points' }), entry = { resourceId: points.resourceId }
    await a!.ledger.send(page.defineAsset(points, [{ to: x.principalId, amount: 10n }, { to: y.principalId, amount: 10n }]), () => true)
    await sync()
    // Both put in 4 for a third account: one transition, two signatures
    const shared = new Uint8Array(32).fill(7), part = (who: Uint8Array) => page.pay({ from: who, to: shared, ...entry, amount: 4n })
    const plan = { signers: [x.principalId, y.principalId].sort((p, q) => Buffer.compare(p, q)), takes: [x, y].flatMap(w => part(w.principalId).takes!) }
    const mine = await a!.ledger.propose(plan), theirs = await b!.ledger.consider(mine.body)
    expect([theirs.id, theirs.review.gives]).toEqual([mine.id, [{ ...entry, amount: 4n }]])
    await expect(a!.ledger.approve(mine.id)).rejects.toThrow('missing signer')
    const done = await a!.ledger.approve(mine.id, [await b!.ledger.sign(theirs.id)])
    expect(done).toMatchObject({ outcome: 'accepted' })
    expect([...(await a!.ledger.balances(shared)).values()]).toEqual([8n])
    const other = await b!.ledger.consider((await a!.ledger.propose(part(x.principalId))).body)
    await expect(b!.ledger.sign(other.id)).rejects.toMatchObject({ code: 'LEDGER_NOT_A_SIGNER' })
    await expect(b!.ledger.approve((await b!.ledger.consider(mine.body)).id)).rejects.toMatchObject({ code: 'LEDGER_PROPOSAL_FOREIGN' })
  })
  it('reads and writes the same after the app was opened again', async () => {
    const mine = await devices(), owner = mine.all[0]!, { ref, me: who } = await owner.ledger.setUp(program)
    const assets = Array.from({ length: 13 }, (_, i) => page.asset(ref!, who.principalId, { name: 'asset ' + i }))
    for (const a of assets) await owner.ledger.send(page.defineAsset(a, [{ to: who.principalId, amount: 9n }], { mint: { to: who.principalId } }), () => true)
    const seen = async (l: typeof owner.ledger) => [await l.assets(), await l.objects(), await l.balances(who.principalId)] as const, was = await seen(owner.ledger)
    expect([was[0].length, was[1].length, was[2].size]).toEqual([13, 13, 13])
    const again = await mine.open(mine.identity, 'admin', owner.store)
    expect(await seen(again.ledger)).toEqual(was)
    const spent = await again.ledger.send(page.pay({ from: who.principalId, to: new Uint8Array(32).fill(7), resourceId: assets[0]!.resourceId, amount: 2n }), () => true)
    expect(spent).toMatchObject({ outcome: 'accepted' })
  })
  it('lets a tab that may only read see the ledger, and sign nothing', async () => {
    const reader = createLogIdentity(), { all: [a], open, sync } = await devices()
    const { me } = await a!.ledger.setUp(program)
    await sync()
    const tab = await open(reader, 'read')
    expect(await tab.ledger.status()).toMatchObject({ refusal: null })
    expect(await tab.ledger.balances(me.principalId)).toEqual(new Map())
    await expect(tab.ledger.propose({ signers: [] })).rejects.toThrow()
    await expect(tab.ledger.setUp(program)).rejects.toThrow()
  })
})

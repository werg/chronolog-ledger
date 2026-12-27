import { afterEach, beforeAll, describe, expect, it } from 'vitest'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { MessageChannel } from 'node:worker_threads'
import { admitAs, createLogIdentity, committeePolicy, notaryPolicy, type DomainOptions } from '@chronolog/peer-session'
import { MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { connectLogApplication, createLog, LogApplicationSession, LogService, serveLogApplication, type LogOwnerAccess, type LogOwnerPort } from '@chronolog/peer-session/log-service'
import type * as Client from './client.js'
import type { ledgerExtension } from './worker.js'
import { approvalPurpose, checkedRows, type ShownWrite } from '@chronolog/peer-session/approval-window'
import { testPasskey } from '@chronolog/peer-session/testing'
import { mldsa65PublicKeyFromSeedSync, type LogIdentity } from '@chronolog-ledger/core'
import { LedgerSession } from '@chronolog-ledger/runtime/page'
import { transactionKind } from './approval.js'
import { TRANSACTION, type TransactionAsked } from './asked.js'
import { buildPageFiles } from './build.js'

/** What a page gets: the built files, and nothing of this repository's sources. */
let page: typeof Client, extension: ReturnType<typeof ledgerExtension>, program: Uint8Array, account: Uint8Array
beforeAll(async () => {
  const dir = await mkdtemp(join(tmpdir(), 'ledger-page-')), files = await buildPageFiles()
  try {
    for (const [name, content] of Object.entries(files)) await writeFile(join(dir, name), content)
    program = files['ledger.wasm']
    account = files['account.wasm']
    // Every visit loads them. With Chronolog's process compiler in it the first was 15 MB
    expect(files['worker-extensions.mjs'].length).toBeLessThan(5_000_000)
    page = await import(/* @vite-ignore */ join(dir, 'ledger.mjs')) as typeof Client
    extension = (await import(/* @vite-ignore */ join(dir, 'worker-extensions.mjs')) as { default: typeof extension }).default
  } finally { await rm(dir, { recursive: true }) }
}, 120_000) // building the two files takes over 10 s on a busy machine
const closing: (() => unknown)[] = []
afterEach(async () => { for (const close of closing.splice(0).reverse()) await close() })

type Identity = LogIdentity
async function devices(...others: Identity[]) { return pageOf(others) }
/** `ownVotes`: the page's owner says what is final, and no service. */
async function pageOf(others: readonly Identity[], ownVotes = false) {
  const host = new LogService({ identity: createLogIdentity(), store: new MemoryBytesStore() }), owner = createLogIdentity()
  const domain = (domain: string, topics: string[], isDefaultDomain: boolean): DomainOptions => ({ domain, topics, isDefaultDomain, ...(isDefaultDomain ? {} : { factFuel: page.LEDGER_FACT_FUEL }) })
  const genesis = await createLog(host, { creator: owner, finality: ownVotes ? committeePolicy([owner.publicKeyHex], 1, { quietMs: 0, intervalMs: 0 }) : notaryPolicy(host.info().voterId, { quietMs: 1_500, intervalMs: 0 }),
    domains: [domain('app', ['notes'], true), domain(page.LEDGER_DOMAIN, Object.keys(page.ledgerPageTopics()), false)],
    initialAuthority: others.flatMap(o => admitAs(o.id, 'writer')) })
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
  return { all, open, identity: owner, creator: genesis.creator, sync: async () => { for (const { app } of [...all, all[0]!]) await app.sync() } }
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
    const issued = await a!.ledger.send(page.defineAsset(points, owner.principalId, [{ to: owner.principalId, amount: 100n }]), () => true)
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
    expect(await b!.ledger.assets()).toMatchObject([{ definition: points.definition, supply: { circulating: 100n } }])
    expect(await b!.ledger.fact(paid!.factId)).toEqual({ status: 'provisional', outcome: 'accepted', lasts: false })
  })
  it('settles between two people who each sign on their own device', async () => {
    const { all: [a, b], sync } = await devices(createLogIdentity())
    const { ref, me: x } = await a!.ledger.setUp(program)
    await sync()
    const { me: y } = await b!.ledger.status(), points = page.asset(ref!, x.principalId, { name: 'points' }), entry = { resourceId: points.resourceId }
    await a!.ledger.send(page.defineAsset(points, x.principalId, [{ to: x.principalId, amount: 10n }, { to: y.principalId, amount: 10n }]), () => true)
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
  it('takes no more than its allowance for a page whose code approves by itself, from however many devices', async () => {
    // `home` has the person's own key, as a window outside the page does. The page runs on two devices, each with a key of its own
    const { all: [home, one, two], sync } = await devices(createLogIdentity(), createLogIdentity()), yes = () => true
    const { ref, me, accountProgram } = await home!.ledger.setUp(program, { programs: [account] }), points = page.asset(ref!, me.principalId, { name: 'points' }), asset = { resourceId: points.resourceId }
    type Plan = Parameters<Client.LedgerClient['send']>[0]
    const tries = async (d: typeof home, plan: Plan) => (await d!.ledger.send(plan, yes))!.outcome
    expect(await tries(home, { asks: [page.newAccount(accountProgram!, page.rules(page.group(1, me.principalId)))], signers: [me.principalId] })).toBe('accepted')
    const [[id, itsProgram]] = await home!.ledger.things() as unknown as [[string, string]], at = { thing: page.fromHex(id), program: page.fromHex(itsProgram) }, person = { signers: [me.principalId] }
    await home!.ledger.send(page.defineAsset(points, me.principalId, [{ to: at.thing, amount: 1000n }]), yes)
    const has = async (of: typeof home, who: Uint8Array) => (await of!.ledger.balances(who)).get(page.toHex(points.resourceId)) ?? 0n
    const keys = await Promise.all([one, two].map(async d => (await d!.ledger.status()).me.principalId)), mallory = new Uint8Array(32).fill(9), name = (n: number) => new Uint8Array(32).fill(n)

    // Before anybody allowed it something, the page gets nothing, whatever it approves
    await sync()
    const straight = (key: Uint8Array) => page.pay({ from: page.acting(at, { signers: [key] }), to: mallory, ...asset, amount: 1n })
    expect(await tries(one, straight(keys[0]!))).toBe('ask:no(3)')

    // One allowance for the page. Its devices have parts of it, each as much as the whole
    const [whole, parts] = [name(1), [name(2), name(3)]], limit = { total: 20n }
    expect(await tries(home, page.decide(at, person, { rights: [page.right(whole, points.resourceId, me.principalId, { ...limit, depth: 1 })] }))).toBe('accepted')
    for (const [i, key] of keys.entries()) expect(await tries(home, page.passOn(at, person, [whole], page.right(parts[i]!, points.resourceId, key, limit)))).toBe('accepted')
    await sync()
    const draw = (i: number, amount: bigint, line = [parts[i]!, whole]) => page.pay({ from: page.byRight(at, { signers: [keys[i]!] }, points.resourceId, line), to: mallory, ...asset, amount })
    expect(await tries(one, draw(0, 21n))).toBe('ask:no(5)')
    // Both at once, in small payments, and twice as much together
    for (let n = 0; n < 5; n++) await Promise.all([one, two].map((d, i) => tries(d, draw(i, 4n))))
    await sync()
    for (const [i, d] of [one, two].entries()) expect(await tries(d, draw(i, 1n))).toBe('ask:no(5)')
    await sync()
    for (const d of [home, one, two]) expect([await has(d, mallory), await has(d, at.thing)]).toEqual([20n, 980n])

    // Nor does it get a larger one, or onto the list of who may spend without any
    const mine = { signers: [keys[0]!] }, larger = page.right(name(4), points.resourceId, keys[0]!, { total: 500n })
    for (const plan of [draw(0, 1n), draw(0, 1n, [whole]), straight(keys[0]!), page.passOn(at, mine, [parts[0]!, whole], larger), page.decide(at, mine, { rights: [larger] }),
      page.join(at, mine, { who: keys[0]!, weight: 1n })]) expect(await tries(one, plan)).toMatch(/^ask:no/)
    await sync()
    expect(await has(home, mallory)).toBe(20n)
  })
  it('has what is above its allowance signed in a window that is not the page\'s, which shows it from its bytes', async () => {
    const { all: [a], creator } = await pageOf([], true), { ref, me: device, accountProgram } = await a!.ledger.setUp(program, { programs: [account] }), yes = () => true
    /** The window with a passkey, on another origin than the page. `lies`: what the page changes in what it hands over. */
    const seen: ShownWrite[] = [], open = (passkey = 1, lies: (of: TransactionAsked) => TransactionAsked = of => of) => ({ request: async (kind: string, of: unknown) => {
      expect(kind).toBe(TRANSACTION)
      const asked = await transactionKind([accountProgram!]).show({ origin: 'https://page.example', of: structuredClone(lies(of as TransactionAsked)), object: () => Promise.reject(new Error('nothing else is asked for')) })
      seen.push(...asked.shown.writes)
      return (await asked.yes(testPasskey(passkey))).answer
    } })
    const publicKey = mldsa65PublicKeyFromSeedSync(await testPasskey(1).derive(approvalPurpose(creator))), who = page.principalId(publicKey), person = { signers: [who] }, mallory = new Uint8Array(32).fill(9)
    const points = page.asset(ref!, device.principalId, { name: 'points', decimals: 1 }), asset = { resourceId: points.resourceId }, id = page.toHex(points.resourceId), names = { [id]: 'points' }
    await a!.ledger.send(page.defineAsset(points, device.principalId, [{ to: device.principalId, amount: 1000n }]), yes)
    await a!.ledger.send({ asks: [page.newAccount(accountProgram!, page.rules(page.group(1, who)))], signers: [device.principalId] }, yes)
    const [[thing, itsProgram]] = await a!.ledger.things() as unknown as [[string, string]], at = { thing: page.fromHex(thing), program: page.fromHex(itsProgram) }
    await a!.ledger.send(page.pay({ from: device.principalId, to: at.thing, ...asset, amount: 990n }), yes)
    const has = async (whose: Uint8Array) => (await a!.ledger.balances(whose)).get(id) ?? 0n, out = (amount: bigint) => page.pay({ from: page.acting(at, person), to: mallory, ...asset, amount })

    // The page has no way of its own to that money
    const alone = await a!.ledger.propose(out(500n))
    await expect(a!.ledger.approve(alone.id)).rejects.toThrow('missing signer')
    const lied: [string, (of: TransactionAsked) => TransactionAsked][] = [
      ['doesn\'t say which asset', of => ({ ...of, assets: of.assets.map(x => ({ ...x, definition: { ...x.definition, displayDecimals: 3 } })) })],
      ['doesn\'t need your signature', of => ({ ...of, who: device.principalId })], ['can\'t be read', of => ({ ...of, body: of.body.slice(1) })]]
    for (const [why, lies] of lied) await expect(a!.ledger.approveIn(open(1, lies), (await a!.ledger.propose(out(500n))).id, who, { names })).rejects.toThrow(why)
    expect(seen).toEqual([])
    await expect(a!.ledger.approveIn(open(2), (await a!.ledger.propose(out(500n))).id, who, { names })).rejects.toThrow('another passkey')
    expect(await has(mallory)).toBe(0n)

    // What it is given instead of the one that was proposed is shown as what it is, and only that is signed
    const small = await a!.ledger.propose(out(1n)), large = await a!.ledger.asking((await a!.ledger.propose(out(900n))).id, who, { names })
    seen.length = 0
    expect((await a!.ledger.approveIn(open(1, () => large), small.id, who, { names })).outcome).not.toBe('accepted')
    expect([seen.map(s => s.title), await has(mallory)]).toEqual([['Pay 90 “points” [1]?'], 0n])

    expect(await a!.ledger.approveIn(open(), (await a!.ledger.propose(out(500n))).id, who, { names: { ...names, [page.toHex(mallory)]: 'the electricity company' } })).toMatchObject({ outcome: 'accepted' })
    expect(seen.at(-1)).toMatchObject({ title: 'Pay 50 “points” [1]?', words: [{ who: `The page calls ${page.toHex(mallory)}`, text: 'the electricity company' }] })
    expect(await has(mallory)).toBe(500n)

    // An allowance is one more thing that only the window signs. Up to it the page pays by itself
    const allow = page.decide(at, person, { rights: [page.right(new Uint8Array(32).fill(1), points.resourceId, device.principalId, { total: 20n })] })
    await a!.ledger.approveIn(open(), (await a!.ledger.propose(allow)).id, who, { names })
    expect(seen.at(-1)!.facts.find(([name]) => name === 'New right')![1]).toBe(`${page.toHex(device.principalId)} may take at most 2 “points” [1] in all, until you end it`)
    const draw = (amount: bigint) => page.pay({ from: page.byRight(at, { signers: [device.principalId] }, points.resourceId, [new Uint8Array(32).fill(1)]), to: mallory, ...asset, amount })
    expect([(await a!.ledger.send(draw(20n), yes))!.outcome, (await a!.ledger.send(draw(1n), yes))!.outcome, await has(mallory)]).toEqual(['accepted', 'ask:no(5)', 520n])

    // Something that was laid is shown by the word of the ledger's signers
    await a!.ledger.send(page.setAside({ from: device.principalId, sum: { ...asset, amount: 10n }, by: who, until: page.forDays(3) }), yes)
    const [[rowId, row]] = await a!.ledger.rows({ named: who }) as unknown as [[string, Client.LaidRow]], take = page.takeFrom({ rowId: page.fromHex(rowId), row }, 10n, who)
    const proposed = await a!.ledger.propose(take)
    await expect.poll(async () => { await a!.app.sync(); return a!.ledger.asking(proposed.id, who).then(() => 'signed', (e: { code?: string }) => e.code) }, { timeout: 20_000 }).toBe('signed')
    for (const lies of [(of: TransactionAsked) => ({ ...of, rows: null }), (of: TransactionAsked) => ({ ...of, rows: { ...of.rows!, keys: [] } })])
      await expect(a!.ledger.approveIn(open(1, lies), (await a!.ledger.propose(take)).id, who, { names })).rejects.toThrow(/didn't show|don't vouch for/u)
    expect(await a!.ledger.approveIn(open(), (await a!.ledger.propose(take)).id, who, { names })).toMatchObject({ outcome: 'accepted' })
    expect([seen.at(-1)!.facts.find(([name]) => name === 'You get')![1], await has(who)]).toEqual(['1 “points” [1]', 10n])
  }, 90_000)
  it('says what entering something costs, and has a passkey pay for what is its own, by what it signs in the approval window', async () => {
    const { all: [a], creator } = await pageOf([], true), { me: device } = await a!.ledger.status(), ref = { logId: page.fromHex(a!.app.logId), domainId: page.LEDGER_DOMAIN }
    const publicKey = mldsa65PublicKeyFromSeedSync(await testPasskey(1).derive(approvalPurpose(creator))), who = page.principalId(publicKey), till = new Uint8Array(32).fill(7)
    const points = page.asset(ref, device.principalId, { name: 'points', decimals: 1, supply: 'fixed' }), { definition: d, resourceId } = points, id = page.toHex(resourceId), fees = { to: till, asset: resourceId, price: 1n, share: null }
    await a!.ledger.setUp(program, { resources: [{ issuer: d.issuerPrincipalId, kind: d.kind, salt: d.salt, displayDecimals: d.displayDecimals, mintedBy: d.mintedBy, maxSupply: d.maxSupply, metadataDigest: d.metadataDigest }],
      accounts: [{ owner: device.principalId, resourceId, amount: 100_000n }, { owner: who, resourceId, amount: 50_000n }] }, { fees })
    const has = async (whose: Uint8Array) => (await a!.ledger.balances(whose)).get(id) ?? 0n, costs: (bigint | undefined)[] = []
    expect((await a!.ledger.send(page.pay({ from: device.principalId, to: till, resourceId, amount: 1n }), (_, { cost }) => { costs.push(cost?.most); return true }))?.outcome).toBe('accepted')
    const [first] = costs as [bigint], left = await has(device.principalId)
    expect([await has(till), left]).toEqual([1n + first, 99_999n - first])

    // The passkey pays somebody, and pays for entering it. The page's own key pays nothing
    const seen: ShownWrite[] = [], open = { request: async (_: string, of: unknown) => {
      const asked = await transactionKind([]).show({ origin: 'https://page.example', of: structuredClone(of), object: () => Promise.reject(new Error('nothing else is asked for')) })
      seen.push(...asked.shown.writes)
      return (await asked.yes(testPasskey(1))).answer
    } }
    const pays = page.pay({ from: who, to: till, resourceId, amount: 500n }), named = { names: { [id]: 'points' } }, proposed = await a!.ledger.propose(pays), { most, by, number } = (await a!.ledger.asking(proposed.id, who, named)).cost!
    // Nobody has paid with this key before, so any of the next 16 numbers is free, and one of them is taken
    expect([by, number! >= 0n && number! < 16n, proposed.cost!.by]).toEqual([who, true, device.principalId])
    expect((await a!.ledger.approveIn(open, proposed.id, who, named)).outcome).toBe('accepted')
    const costly = `${page.formatAmount(most, 1)} “points” [1]`
    expect([seen[0]!.words, seen[0]!.facts.find(([name]) => name.startsWith('Entering'))]).toEqual([[], ['Entering it costs you at most', `${costly}, also if the ledger refuses it`]])
    expect([await has(who), await has(device.principalId), await has(till)]).toEqual([49_500n - most, left, 501n + first + most])

    // What only the page's key signs, the passkey can pay for as well. Then it signs the cost of just that, and nothing that is in it
    const own = await a!.ledger.propose(page.pay({ from: device.principalId, to: till, resourceId, amount: 2n })), asks = await a!.ledger.asking(own.id, who, named), less = asks.cost!.most
    expect((await a!.ledger.approveIn(open, own.id, who, named)).outcome).toBe('accepted')
    expect(seen[1]).toMatchObject({ title: `Pay up to ${page.formatAmount(less, 1)} “points” [1] for entering something?`, facts: [['For a transaction that you don\'t sign', own.id], ['Entering it costs you at most', expect.any(String)], ['Asset [1]', expect.any(String)], ['Ledger', expect.any(String)]] })
    expect([await has(who), await has(device.principalId)]).toEqual([49_500n - most - less, left - 2n])
    // The window signs what it shows: a page that says less than it costs gets nothing in
    const lies = { request: async (kind: string, of: unknown) => open.request(kind, { ...of as TransactionAsked, cost: { ...(of as TransactionAsked).cost!, most: 1n } }) }
    await expect(a!.ledger.approveIn(lies, (await a!.ledger.propose(pays)).id, who, named)).rejects.toThrow('LEDGER_COSTS_MORE')
  }, 60_000)
  it('pays what a program asks for once, and the program sees by a signed row that just that was paid', async () => {
    const { all: [a], creator } = await pageOf([], true), { ref, me: device } = await a!.ledger.setUp(program), shop = new Uint8Array(32).fill(9), seen: ShownWrite[] = []
    const open = { request: async (_: string, of: unknown) => {
      const asked = await transactionKind([]).show({ origin: 'https://page.example', of: structuredClone(of), object: () => Promise.reject(new Error('nothing else is asked for')) })
      seen.push(...asked.shown.writes)
      return (await asked.yes(testPasskey(1))).answer
    } }
    const who = page.principalId(mldsa65PublicKeyFromSeedSync(await testPasskey(1).derive(approvalPurpose(creator)))), points = page.asset(ref!, device.principalId, { name: 'points', supply: 'fixed' }), { resourceId } = points
    await a!.ledger.send(page.defineAsset(points, device.principalId, [{ to: who, amount: 100n }]), () => true)
    const request = (amount: bigint) => ({ body: JSON.parse(JSON.stringify(page.paymentRequest({ to: shop, resourceId, amount }))) as unknown, once: page.toHex(page.newOnce(14)) })
    const [one, two, tooMuch] = [request(30n), request(30n), request(900n)] as const, more = { names: { [page.toHex(resourceId)]: 'points' } }
    /** What the program finds of a request, under a state that the ledger's signers signed. */
    const found = async (of: typeof one) => {
      const shown = await a!.app.show(page.LEDGER_DOMAIN, [{ path: page.paidPath(of, who), taker: null }])
      if (shown === null) return 'unsigned'
      const [row] = checkedRows(shown, a!.app.logId, page.LEDGER_DOMAIN).rows
      return page.paidBy(ref!, of, who, row!.found === false ? null : row!.value as Uint8Array)
    }
    const first = await page.payAsked(a!.ledger, open, one, who, more)
    expect([first.sent, first.outcome, seen[0]!.title]).toEqual([true, 'accepted', 'Pay 30 “points” [1]?'])
    // The same request again, and another one for just as much
    expect((await page.payAsked(a!.ledger, open, one, who, more)).sent).toBe(true)
    expect((await page.payAsked(a!.ledger, open, tooMuch, who, more))).toMatchObject({ sent: false, outcome: 'row:too_little' })
    // Under the id of the second one they pay themselves
    await a!.ledger.approveIn(open, (await a!.ledger.propose({ ...page.pay({ from: who, to: who, resourceId, amount: 30n }), once: { id: page.fromHex(two.once) } })).id, who, more)
    expect((await a!.ledger.balances(shop)).get(page.toHex(resourceId))).toBe(30n)
    await expect.poll(async () => { await a!.app.sync(); return Promise.all([one, two, tooMuch].map(found)) }, { timeout: 20_000 }).toEqual(['paid', 'other', 'open'])
    await expect(page.payAsked(a!.ledger, { request: () => Promise.reject(new Error('declined')) }, tooMuch, who, more)).rejects.toThrow('declined')
  }, 60_000)
  it('reads and writes the same after the app was opened again', async () => {
    const mine = await devices(), owner = mine.all[0]!, { ref, me: who } = await owner.ledger.setUp(program)
    const assets = Array.from({ length: 13 }, (_, i) => page.asset(ref!, who.principalId, { name: 'asset ' + i }))
    for (const a of assets) await owner.ledger.send(page.defineAsset(a, who.principalId, [{ to: who.principalId, amount: 9n }]), () => true)
    const seen = async (l: typeof owner.ledger) => [await l.assets(), await l.balances(who.principalId)] as const, was = await seen(owner.ledger)
    expect([was[0].length, was[1].size]).toEqual([13, 13])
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

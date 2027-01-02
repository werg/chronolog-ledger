import { afterEach, beforeAll, describe, expect, it } from 'vitest'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { MessageChannel } from 'node:worker_threads'
import { admitAs, createLogIdentity, committeePolicy, notaryPolicy } from '@chronolog/peer-session'
import { MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { connectLogApplication, createLog, LogApplicationSession, LogService, serveLogApplication, type LogOwnerAccess, type LogOwnerPort } from '@chronolog/peer-session/log-service'
import type * as Client from './client.js'
import type { ledgerExtension } from './worker.js'
import { approvalPurpose, checkedRows, type ShownWrite } from '@chronolog/peer-session/approval-window'
import { testPasskey } from '@chronolog/peer-session/testing'
import { mldsa65PublicKeyFromSeedSync, type LogIdentity } from '@chronolog-ledger/core'
import { program } from '@chronolog-ledger/kit/testing'
import { LedgerSession } from '@chronolog-ledger/runtime/page'
import { transactionKind } from './approval.js'
import { TRANSACTION, type TransactionAsked } from './asked.js'
import { buildPageFiles } from './build.js'

/** What a page gets: the built files, and nothing of this repository's sources. */
let page: typeof Client, extension: ReturnType<typeof ledgerExtension>, programs: { readonly rules: Uint8Array; readonly book: Uint8Array }, account: Uint8Array, under: Uint8Array
beforeAll(async () => {
  const dir = await mkdtemp(join(tmpdir(), 'ledger-page-')), files = await buildPageFiles()
  try {
    for (const [name, content] of Object.entries(files)) await writeFile(join(dir, name), content)
    programs = { rules: files['rules.wasm'], book: files['book.wasm'] }
    account = files['account.wasm']
    under = files['terms.wasm']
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
  const order = ownVotes ? committeePolicy([owner.publicKeyHex], 1, { quietMs: 0, intervalMs: 0 }) : notaryPolicy(host.info().voterId, { quietMs: 1_500, intervalMs: 0 })
  const genesis = await createLog(host, { creator: owner, finality: order, settings: page.ledgerSettings(order),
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
    await expect(b!.ledger.setUp(programs)).rejects.toThrow()
    const { ref, me: owner, termsProgram } = await a!.ledger.setUp({ ...programs, contracts: [under] })
    await expect(a!.ledger.setUp(programs)).rejects.toMatchObject({ code: 'LEDGER_EXISTS' })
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
    const purse = page.terms.aside(termsProgram!, page.terms.said({ owner: owner.principalId, of: points.resourceId, amount: 5n, takers: [member.principalId], until: page.terms.forDays(3) }))
    await a!.ledger.send(page.terms.setAside(purse, owner.principalId), () => true)
    await sync()
    expect([await b!.ledger.balances(owner.principalId), await b!.ledger.balances(member.principalId)]).toEqual([new Map([[id, 65n]]), new Map([[id, 30n]])])
    expect(await b!.ledger.lots(member.principalId)).toMatchObject([{ has: 5n, aside: { at: purse.at, terms: { owner: owner.principalId, takers: [member.principalId] } } }])
    expect(await b!.ledger.balances(purse.at)).toEqual(new Map([[id, 5n]]))
    expect(await b!.ledger.assets()).toMatchObject([{ definition: points.definition, supply: { circulating: 100n } }])
    expect(await b!.ledger.fact(paid!.factId)).toEqual({ status: 'provisional', outcome: 'accepted', lasts: false })
  })
  it('settles between two people who each sign on their own device', async () => {
    const { all: [a, b], sync } = await devices(createLogIdentity())
    const { ref, me: x } = await a!.ledger.setUp(programs)
    await sync()
    const { me: y } = await b!.ledger.status(), points = page.asset(ref!, x.principalId, { name: 'points' }), entry = { resourceId: points.resourceId }
    await a!.ledger.send(page.defineAsset(points, x.principalId, [{ to: x.principalId, amount: 10n }, { to: y.principalId, amount: 10n }]), () => true)
    await sync()
    // Both put in 4 for a third account: one entry, two signatures
    const shared = new Uint8Array(32).fill(7), part = (who: Uint8Array) => page.pay({ from: who, to: shared, ...entry, amount: 4n })
    const plan = { signers: [x.principalId, y.principalId].sort((p, q) => Buffer.compare(p, q)), gives: [x, y].flatMap(w => part(w.principalId).gives!) }
    const mine = await a!.ledger.propose(plan), theirs = await b!.ledger.consider(mine.what)
    expect([theirs.id, theirs.review.gives]).toEqual([mine.id, [{ ...entry, amount: 4n }]])
    await expect(a!.ledger.approve(mine.id)).rejects.toThrow('missing signer')
    const done = await a!.ledger.approve(mine.id, [await b!.ledger.sign(theirs.id)])
    expect(done).toMatchObject({ outcome: 'accepted' })
    expect([...(await a!.ledger.balances(shared)).values()]).toEqual([8n])
    const other = await b!.ledger.consider((await a!.ledger.propose(part(x.principalId))).what)
    await expect(b!.ledger.sign(other.id)).rejects.toMatchObject({ code: 'LEDGER_NOT_A_SIGNER' })
    await expect(b!.ledger.approve((await b!.ledger.consider(mine.what)).id)).rejects.toMatchObject({ code: 'LEDGER_PROPOSAL_FOREIGN' })
  })
  it('takes no more than its allowance for a page whose code approves by itself, from however many devices', async () => {
    // `home` has the person's own key, as a window outside the page does. The page runs on two devices, each with a key of its own
    const { all: [home, one, two], sync } = await devices(createLogIdentity(), createLogIdentity()), yes = () => true
    const { ref, me, accountProgram } = await home!.ledger.setUp({ ...programs, contracts: [account] }), points = page.asset(ref!, me.principalId, { name: 'points' }), asset = { resourceId: points.resourceId }
    type Plan = Parameters<Client.LedgerClient['send']>[0]
    const tries = async (d: typeof home, plan: Plan) => (await d!.ledger.send(plan, yes))!.outcome
    expect(await tries(home, { asks: [page.newAccount(accountProgram!, page.rules(page.group(1, me.principalId)))], signers: [me.principalId] })).toBe('accepted')
    const [[id, itsProgram]] = await home!.ledger.contracts() as unknown as [[string, string]], joint = { at: page.fromHex(id), program: page.fromHex(itsProgram) }, person = { signers: [me.principalId] }
    await home!.ledger.send(page.defineAsset(points, me.principalId, [{ to: joint.at, amount: 1000n }]), yes)
    const has = async (of: typeof home, who: Uint8Array) => (await of!.ledger.balances(who)).get(page.toHex(points.resourceId)) ?? 0n
    const keys = await Promise.all([one, two].map(async d => (await d!.ledger.status()).me.principalId)), mallory = new Uint8Array(32).fill(9), name = (n: number) => new Uint8Array(32).fill(n)

    // Before anybody allowed it something, the page gets nothing, whatever it approves
    await sync()
    const straight = (key: Uint8Array) => page.pay({ from: page.acting(joint, { signers: [key] }), to: mallory, ...asset, amount: 1n })
    expect(await tries(one, straight(keys[0]!))).toBe('no:3')

    // One allowance for the page. Its devices have parts of it, each as much as the whole
    const [whole, parts] = [name(1), [name(2), name(3)]], limit = { total: 20n }
    expect(await tries(home, page.decide(joint, person, { rights: [page.right(whole, points.resourceId, me.principalId, { ...limit, depth: 1 })] }))).toBe('accepted')
    for (const [i, key] of keys.entries()) expect(await tries(home, page.passOn(joint, person, whole, page.right(parts[i]!, points.resourceId, key, limit)))).toBe('accepted')
    await sync()
    const draw = (i: number, amount: bigint, by = parts[i]!) => page.pay({ from: page.byRight(joint, { signers: [keys[i]!] }, points.resourceId, by), to: mallory, ...asset, amount })
    expect(await tries(one, draw(0, 21n))).toBe('no:5')
    // Both at once, in small payments, and twice as much together
    for (let n = 0; n < 5; n++) await Promise.all([one, two].map((d, i) => tries(d, draw(i, 4n))))
    await sync()
    for (const [i, d] of [one, two].entries()) expect(await tries(d, draw(i, 1n))).toBe('no:5')
    await sync()
    for (const d of [home, one, two]) expect([await has(d, mallory), await has(d, joint.at)]).toEqual([20n, 980n])

    // Nor does it get a larger one, or onto the list of who may spend without any
    const mine = { signers: [keys[0]!] }, larger = page.right(name(4), points.resourceId, keys[0]!, { total: 500n })
    for (const plan of [draw(0, 1n), draw(0, 1n, whole), straight(keys[0]!), page.passOn(joint, mine, parts[0]!, larger), page.decide(joint, mine, { rights: [larger] }),
      page.join(joint, mine, { who: keys[0]!, weight: 1n })]) expect(await tries(one, plan)).toMatch(/^no:/)
    await sync()
    expect(await has(home, mallory)).toBe(20n)
  })
  it('has what is above its allowance signed in a window that is not the page\'s, which shows it from its bytes', async () => {
    const { all: [a], creator } = await pageOf([], true), { ref, me: device, accountProgram, termsProgram } = await a!.ledger.setUp({ ...programs, contracts: [account, under] }), yes = () => true
    /** The window with a passkey, on another origin than the page. `lies`: what the page changes in what it hands over. */
    const seen: ShownWrite[] = [], open = (passkey = 1, lies: (of: TransactionAsked) => TransactionAsked = of => of) => ({ request: async (kind: string, of: unknown) => {
      expect(kind).toBe(TRANSACTION)
      const asked = await transactionKind({ accounts: [accountProgram!], terms: [termsProgram!] }).show({ origin: 'https://page.example', of: structuredClone(lies(of as TransactionAsked)), object: () => Promise.reject(new Error('nothing else is asked for')) })
      seen.push(...asked.shown.writes)
      return (await asked.yes(testPasskey(passkey))).answer
    } })
    const publicKey = mldsa65PublicKeyFromSeedSync(await testPasskey(1).derive(approvalPurpose(creator))), who = page.principalId(publicKey), person = { signers: [who] }, mallory = new Uint8Array(32).fill(9)
    const points = page.asset(ref!, device.principalId, { name: 'points', decimals: 1 }), asset = { resourceId: points.resourceId }, id = page.toHex(points.resourceId), names = { [id]: 'points' }
    await a!.ledger.send(page.defineAsset(points, device.principalId, [{ to: device.principalId, amount: 1000n }]), yes)
    await a!.ledger.send({ asks: [page.newAccount(accountProgram!, page.rules(page.group(1, who)))], signers: [device.principalId] }, yes)
    const [[made, itsProgram]] = await a!.ledger.contracts() as unknown as [[string, string]], joint = { at: page.fromHex(made), program: page.fromHex(itsProgram) }
    await a!.ledger.send(page.pay({ from: device.principalId, to: joint.at, ...asset, amount: 990n }), yes)
    const has = async (whose: Uint8Array) => (await a!.ledger.balances(whose)).get(id) ?? 0n, out = (amount: bigint) => page.pay({ from: page.acting(joint, person), to: mallory, ...asset, amount })

    // The page has no way of its own to that money
    const alone = await a!.ledger.propose(out(500n))
    await expect(a!.ledger.approve(alone.id)).rejects.toThrow('missing signer')
    const lied: [string, (of: TransactionAsked) => TransactionAsked][] = [
      ['doesn\'t say which asset', of => ({ ...of, assets: of.assets.map(x => ({ ...x, definition: { ...x.definition, displayDecimals: 3 } })) })],
      ['doesn\'t need your signature', of => ({ ...of, who: device.principalId })], ['can\'t be read', of => ({ ...of, deal: of.deal.slice(1) })]]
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
    const allow = page.decide(joint, person, { rights: [page.right(new Uint8Array(32).fill(1), points.resourceId, device.principalId, { total: 20n })] })
    await a!.ledger.approveIn(open(), (await a!.ledger.propose(allow)).id, who, { names })
    expect(seen.at(-1)!.facts.find(([name]) => name === 'New right')![1]).toBe(`${page.toHex(device.principalId)} may take at most 2 “points” [1] in all, until it is ended`)
    const draw = (amount: bigint) => page.pay({ from: page.byRight(joint, { signers: [device.principalId] }, points.resourceId, new Uint8Array(32).fill(1)), to: mallory, ...asset, amount })
    expect([(await a!.ledger.send(draw(20n), yes))!.outcome, (await a!.ledger.send(draw(1n), yes))!.outcome, await has(mallory)]).toEqual(['accepted', 'no:5', 520n])

    // What was set aside for them is taken with the passkey, and the window says from the bytes what comes to them
    const purse = page.terms.aside(termsProgram!, page.terms.said({ owner: device.principalId, of: asset.resourceId, amount: 10n, takers: [who], until: page.terms.forDays(3) }))
    await a!.ledger.send(page.terms.setAside(purse, device.principalId), yes)
    const [lot] = await a!.ledger.lots(who), take = page.terms.takeAside(lot!.aside, 10n, { taker: who, by: { signers: [who] } })
    expect(await a!.ledger.approveIn(open(), (await a!.ledger.propose(take)).id, who, { names })).toMatchObject({ outcome: 'accepted' })
    expect([seen.at(-1)!.facts.find(([name]) => name === 'You get')![1], await has(who), await a!.ledger.lots()]).toEqual(['1 “points” [1]', 10n, []])
  }, 90_000)
  it('pays what a program asks for once, and the program sees by a signed row that just that was paid', async () => {
    const { all: [a], creator } = await pageOf([], true), { ref, me: device } = await a!.ledger.setUp(programs), shop = new Uint8Array(32).fill(9), seen: ShownWrite[] = []
    const open = { request: async (_: string, of: unknown) => {
      const asked = await transactionKind({ accounts: [], terms: [] }).show({ origin: 'https://page.example', of: structuredClone(of), object: () => Promise.reject(new Error('nothing else is asked for')) })
      seen.push(...asked.shown.writes)
      return (await asked.yes(testPasskey(1))).answer
    } }
    const who = page.principalId(mldsa65PublicKeyFromSeedSync(await testPasskey(1).derive(approvalPurpose(creator)))), points = page.asset(ref!, device.principalId, { name: 'points', supply: 'fixed' }), { resourceId } = points
    await a!.ledger.send(page.defineAsset(points, device.principalId, [{ to: who, amount: 100n }]), () => true)
    const request = (amount: bigint) => ({ body: JSON.parse(JSON.stringify(page.paymentRequest({ to: shop, resourceId, amount }))) as unknown, once: page.toHex(page.newOnce(14)) })
    const [one, two, tooMuch] = [request(30n), request(30n), request(900n)] as const, more = { names: { [page.toHex(resourceId)]: 'points' } }
    /** What the program finds of a request, under a state that the ledger's signers signed. */
    const found = async (of: typeof one) => {
      const shown = await a!.app.show(page.LEDGER_DOMAIN, [{ path: page.paidPath(page.LEDGER_DOMAIN, of, who), taker: null }])
      if (shown === null) return 'unsigned'
      const [row] = checkedRows(shown, a!.app.logId, page.LEDGER_DOMAIN).rows
      return page.paidBy(ref!, of, who, row!.found === false ? null : row!.value as Uint8Array)
    }
    const first = await page.payAsked(a!.ledger, open, one, who, more)
    expect([first.sent, first.outcome, seen[0]!.title]).toEqual([true, 'accepted', 'Pay 30 “points” [1]?'])
    // The same request again, and another one for just as much
    expect((await page.payAsked(a!.ledger, open, one, who, more)).sent).toBe(true)
    expect((await page.payAsked(a!.ledger, open, tooMuch, who, more))).toMatchObject({ sent: false, outcome: 'deal:too_little' })
    // Under the id of the second one they pay themselves
    await a!.ledger.approveIn(open, (await a!.ledger.propose({ ...page.pay({ from: who, to: who, resourceId, amount: 30n }), once: { id: page.fromHex(two.once) } })).id, who, more)
    expect((await a!.ledger.balances(shop)).get(page.toHex(resourceId))).toBe(30n)
    await expect.poll(async () => { await a!.app.sync(); return Promise.all([one, two, tooMuch].map(found)) }, { timeout: 20_000 }).toEqual(['paid', 'other', 'open'])
    await expect(page.payAsked(a!.ledger, { request: () => Promise.reject(new Error('declined')) }, tooMuch, who, more)).rejects.toThrow('declined')
  }, 60_000)
  it('asks any contract for somebody who sees what it is told, and what stands there of that by what the log signed', async () => {
    const jobs = program('jobs'), { all: [a], creator } = await pageOf([], true), { ref, me: device, termsProgram } = await a!.ledger.setUp({ ...programs, contracts: [jobs.bytes, under] }), seen: ShownWrite[] = []
    const open = (lies: (of: TransactionAsked) => object = of => of) => ({ request: async (_: string, of: unknown) => {
      const asked = await transactionKind({ accounts: [], terms: [] }).show({ origin: 'https://page.example', of: structuredClone(lies(of as TransactionAsked)), object: () => Promise.reject(new Error('nothing else is asked for')) })
      seen.push(...asked.shown.writes)
      return (await asked.yes(testPasskey(1))).answer
    } })
    const who = page.principalId(mldsa65PublicKeyFromSeedSync(await testPasskey(1).derive(approvalPurpose(creator)))), name = new Uint8Array(32).fill(7), yes = () => true
    await a!.ledger.send({ ...page.newDesk(jobs.id, who), signers: [device.principalId] }, yes)
    const [[at]] = await a!.ledger.contracts() as unknown as [[string, string]], desk = { at: page.fromHex(at), program: jobs.id }, points = page.asset(ref!, device.principalId, { name: 'points' })
    await a!.ledger.send(page.defineAsset(points, device.principalId, [{ to: device.principalId, amount: 9n }]), yes)
    await a!.ledger.send(page.orderJob(desk, { keeper: who }, { from: device.principalId, what: new TextEncoder().encode('paint the fence'), pays: { program: termsProgram!, sum: { resourceId: points.resourceId, amount: 1n }, until: page.terms.forDays(3) }, name }), yes)
    const done = async () => a!.ledger.propose(page.jobsDone(desk, who, [name])), approve = async (lies?: (of: TransactionAsked) => object) => a!.ledger.approveIn(open(lies), (await done()).id, who)
    // Once the log's signers signed a state with the job in it, its row is there
    await expect.poll(async () => { await a!.app.sync(); return (await a!.ledger.asking((await done()).id, who)).rows != null }, { timeout: 20_000 }).toBe(true)
    await expect(approve(({ programs: _, ...of }) => of)).rejects.toThrow('doesn\'t know')
    await expect(approve(of => ({ ...of, programs: [account] }))).rejects.toThrow('doesn\'t know')
    // A page that changes what stands there has nothing that the log's signers signed
    let changed = 0
    const forge = (x: unknown): unknown => {
      if (x instanceof Uint8Array) { const at = Buffer.from(x).indexOf('fence'); if (at < 0) return x; changed++; const y = Uint8Array.from(x); y[at] = 72; return y }
      if (typeof x === 'string') { const y = x.replace(Buffer.from('fence').toString('hex'), Buffer.from('Hence').toString('hex')); if (y !== x) changed++; return y }
      if (Array.isArray(x)) return x.map(forge)
      return x !== null && typeof x === 'object' ? Object.fromEntries(Object.entries(x).map(([k, v]) => [k, forge(v)])) : x
    }
    await expect(approve(of => ({ ...of, rows: forge(of.rows) }))).rejects.toThrow('can\'t be read')
    expect(changed).toBeGreaterThan(0)
    expect(seen).toEqual([])
    expect(await approve()).toMatchObject({ outcome: 'accepted' })
    const [told, job] = seen[0]!.words!
    expect([seen[0]!.title, told!.text]).toEqual(['Let a contract act on your word?', `• kind: "done" «Say that jobs are done»\n• names: one thing «Jobs that are done»\n• names.1: ${page.toHex(name)}`])
    expect(job!.who).toContain(`What stood in the contract under no. 1 ${page.toHex(name)} at `)
    expect(job!.text).toContain('• what: "paint the fence" «What is to be done»')
  }, 60_000)
  it('reads and writes the same after the app was opened again', async () => {
    const mine = await devices(), owner = mine.all[0]!, { ref, me: who } = await owner.ledger.setUp(programs)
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
    const { me } = await a!.ledger.setUp(programs)
    await sync()
    const tab = await open(reader, 'read')
    expect(await tab.ledger.status()).toMatchObject({ refusal: null })
    expect(await tab.ledger.balances(me.principalId)).toEqual(new Map())
    await expect(tab.ledger.propose({ signers: [] })).rejects.toThrow()
    await expect(tab.ledger.setUp(programs)).rejects.toThrow()
  })
})

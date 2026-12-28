import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { MessageChannel } from 'node:worker_threads'
import { admitAs, committeePolicy, createLogIdentity } from '@chronolog/peer-session'
import { MemoryBytesStore, putBlobDag } from '@chronolog/peer-session/kernel'
import { connectLogApplication, createLog, LogApplicationSession, LogService, type LogOwnerPort } from '@chronolog/peer-session/log-service'
import { approvalPurpose } from '@chronolog/peer-session/approval-window'
import { testPasskey } from '@chronolog/peer-session/testing'
import { Deal, fromHex, mldsa65PublicKeyFromSeedSync, principalId, sha256, Told, toHex, utf8 } from '@chronolog-ledger/core'
import { acting, byRight, decide, draw, drawUp, group, idOf, newAccount, newOnce, pay, right, rules, signDrawn, type IntentPlan } from '@chronolog-ledger/kit'
import { LEDGER_DOMAIN, ledgerSettings, LedgerSession, loadContract, loadLedgerPrograms } from '@chronolog-ledger/runtime'
import { makeApp, type AppMade, type AppModule, type Event, type Node, type Sentence } from '@chronolog/ui/app'
import { bindRules } from '@chronolog/ui/bind'
import { bundled, provedApp, type Asked, type Known, type Shown } from '@chronolog/ui/device'
import { CommandGuard } from '@chronolog/ui/guard'
import { build } from 'esbuild'
import { serveApp } from '@chronolog/ui/serve'
import { find, labelled, readOf, textsOf, type Which } from '@chronolog/ui/testing'
import { afterEach, beforeAll, expect, it, vi } from 'vitest'
import { transactionKind } from './approval.js'
import type { TransactionAsked } from './asked.js'
import { programNames } from './build.js'
import { currencyOf, ofMoney, type Members } from './money.js'
import { purseOf } from './app.js'

/** As the package has them: with the names of the programs put in. */
let moneyWorld: typeof import('./tendriller/money.js').moneyWorld, window: string
let made: AppMade, lean: AppModule
const account = loadContract('account'), under = loadContract('terms'), accounts = { id: account.id, program: async () => account.bytes }, DAY = 86_400_000
beforeAll(async () => {
  made = makeApp(await readFile(new URL('../../../formal/pay/out/Money.program', import.meta.url), 'utf8'), 'Money')
  const dir = await mkdtemp(join(tmpdir(), 'money-'))
  try { await writeFile(join(dir, 'money.mjs'), made.device); lean = await import(/* @vite-ignore */ join(dir, 'money.mjs')) as AppModule } finally { await rm(dir, { recursive: true }) }
  const { rules, book } = await loadLedgerPrograms()
  const [money, approve] = (await build({
    entryPoints: ['money', 'approve'].map(name => fileURLToPath(new URL(`./tendriller/${name}.ts`, import.meta.url))), outdir: '/', bundle: true, write: false, format: 'esm', platform: 'browser', logLevel: 'silent',
    define: await programNames(rules, book, account.bytes, under.bytes), external: ['@chronolog/peer-session', '@chronolog/ui'],
  })).outputFiles.map(file => file.text)
  window = approve!
  // Chronolog isn't in the bundle, so it has to be found from there
  const folder = await mkdtemp(fileURLToPath(new URL('../node_modules/.money-', import.meta.url)))
  try { await writeFile(join(folder, 'money.mjs'), money!); ({ moneyWorld } = await import(/* @vite-ignore */ join(folder, 'money.mjs')) as typeof import('./tendriller/money.js')) } finally { await rm(folder, { recursive: true }) }
}, 60_000)
const closing: (() => unknown)[] = []
afterEach(async () => { for (const close of closing.splice(0).reverse()) await close() })

const inLog = { administrator: 'admin', writer: 'writer', reader: 'reader' } as const
const roleOf = (role: string | null): keyof typeof inLog => (role === 'owner' || role === 'admin' ? 'administrator' : role === 'reader' ? 'reader' : 'writer')
/** On a log without accounts everybody is their one device. */
const membersOf = (app: LogApplicationSession): Members => ({
  people: () => app.members().filter(m => m.principalHex !== app.identity.id).map(m => ({ who: m.principalHex, name: m.displayName ?? '', role: roleOf(m.role) })),
  remove: who => app.removeDevice(who),
  async setRole(who, role) {
    const was = app.members().find(m => m.principalHex === who)!.role!
    await app.grant({ subject: who, role: inLog[role], target: 'page' }); await app.revokeGrant({ subject: who, role: was, target: 'page' })
  },
  invitations: () => app.invites().filter(i => !i.revoked && i.uses < i.maxUses && i.expiresAtMs > Date.now()).map(i => ({ id: i.inviteId, role: roleOf(i.role), uses: i.maxUses, used: i.uses, until: i.expiresAtMs })),
  async invite({ role, uses, days }) { const is = await app.createInvite({ role: inLog[role], maxUses: uses, expiresAtMs: Date.now() + days * DAY }); return { id: is.inviteId, link: `https://page.example/#invite=${is.token}` } },
  withdraw: id => app.revokeInvite(id),
})

/** A page's log as its owner has it once the app is there: nobody has said anything yet, and there is no money. */
/** The owner alone says what is final. */
const ORDER = (owner: ReturnType<typeof createLogIdentity>) => committeePolicy([owner.publicKeyHex], 1, { quietMs: 0, intervalMs: 0 })
async function page(called: readonly [string, string] = ['points', 'points']) {
  const ada = createLogIdentity(), bea = createLogIdentity(), host = new LogService({ identity: createLogIdentity(), store: new MemoryBytesStore() })
  const genesis = await createLog(host, { creator: ada, finality: ORDER(ada), initialAuthority: admitAs(bea.id, 'writer'), settings: ledgerSettings(ORDER(ada)) })
  const { rules: itsRules, book } = await loadLedgerPrograms()
  const open = async (identity: typeof ada, n: 1 | 2) => {
    const app = await LogApplicationSession.open({ genesis, host, identity, store: new MemoryBytesStore(), syncIntervalMs: 0, checkpoints: { trust: 'none', publishEvery: 0 } })
    await app.sync()
    if (n === 1) {
      await bindRules(app, 'money', made.reducer!)
      for (const bytes of [itsRules, book, account.bytes]) await putBlobDag(app.cas, bytes, app.content.visibilityFor(app.session.domainOf('money')))
      await app.sync()
    }
    const key = mldsa65PublicKeyFromSeedSync(await testPasskey(n).derive(approvalPurpose(ada.id))), places = new Map<string, Node>(), asks: Asked[] = [], ledger = LedgerSession.on(app)
    const { port1, port2 } = new MessageChannel(), served = await provedApp(bundled(lean), moneyWorld({ module: 'Money', topic: 'money', releases: 'app', currency: called[n - 1]! }, membersOf(app)))({ app, identity })
    const stop = serveApp(app, port1 as unknown as LogOwnerPort, served), tab = await connectLogApplication(port2 as unknown as LogOwnerPort)
    closing.push(() => app.close(), () => { stop(); served.close(); port1.close(); port2.close() })
    let drawn = 0, count = 0, now: Shown | null = null
    tab.extensions.subscribe(m => {
      if ('askedOf' in (m as object)) { asks.push(m as Asked); return }
      now = m as Shown
      for (const at of now.gone) places.delete(at)
      for (const [at, node] of Object.entries(now.changed)) places.set(at, node)
      drawn = now.drawn
    })
    const did = (el: string, name: string, event: Event, which?: Which) => { const at = find(places, el, which); return tab.extensions.call('app.did', ['tab', ++count, { at, name, event, drawn, press: count, read: readOf(places, at, event) }]) }
    const texts = () => [...places.keys()].flatMap(p => textsOf(places, p)), sees = (what: string) => expect.poll(() => texts().join('\n') + (now?.trouble ?? ''), { timeout: 15_000 }).toContain(what)
    return { app, identity, tab, key, ledger, asks, did, sees, texts, who: principalId(key),
      type: (label: string, text: string) => did('TextField', 'onChange', ['tells', ['text', text]], labelled(label)), click: (words: string) => did('Button', 'onClick', ['here'], (_, t) => t.includes(words)),
      /** All that stands on the sheet, and then its button. */
      async yes(): Promise<readonly string[]> {
        await expect.poll(() => now?.sheet ?? null, { timeout: 15_000 }).not.toBeNull()
        const { id, sentence: s } = now!.sheet as { id: string; sentence: Sentence }, words = [s.title, ...s.fields.flatMap(f => [f.label, f.value]), s.confirm ?? s.title]
        expect(await tab.extensions.call('app.confirm', ['tab', ++count, id, count, ['sheet', words]])).toBe(true)
        return words
      },
      open: async () => { await tab.extensions.call('app.open', ['tab']); await tab.extensions.call('app.usePasskey', ['tab', key]) },
      /** What the approval window does once its person says yes. */
      async approve() {
        await expect.poll(() => asks.length, { timeout: 15_000 }).toBe(1)
        const ask = asks.shift()!, window = await transactionKind({ accounts: [account.id], terms: [under.id] }).show({ origin: 'https://page.example', of: structuredClone(ask.of) as TransactionAsked, object: () => Promise.reject(new Error('nothing else')) })
        await tab.extensions.call('app.answer', ['tab', ask.id, (await window.yes(testPasskey(n)) as { answer: unknown }).answer, null])
        return window.shown.writes[0]!.title
      } }
  }
  const a = await open(ada, 1), b = await open(bea, 2)
  const joins = async (inviteToken: string) => {
    const app = await LogApplicationSession.open({ genesis, host, identity: createLogIdentity(), store: new MemoryBytesStore(), syncIntervalMs: 0, checkpoints: { trust: 'none', publishEvery: 0 } })
    closing.push(() => app.close()); await app.sync(); await app.join({ inviteToken }); await app.sync()
    return app.members().find(m => m.principalHex === app.identity.id)?.role ?? null
  }
  return { a, b, joins, sync: async () => { for (const x of [a, b, a, b]) await x.app.sync() } }
}

it('goes the whole way: the owner begins, both say where they are paid, and one pays the other', async () => {
  const { a, b, sync } = await page()
  await a.open(); await b.open()
  await a.sees('This page has no points yet'); await b.sees('Its owner has yet to begin.')
  expect(b.texts().join()).not.toContain('Go on')
  await a.type('How much', '1000'); await a.click('Go on')
  expect(await a.yes()).toEqual(['Give this page its money', 'All there will ever be', '1000.00 points', 'It goes to your passkey, number', toHex(a.who), 'Begin'])
  await a.sees('1000.00 points'); await sync(); await b.sees('0.00 points')
  for (const [x, name] of [[a, 'Ada'], [b, 'Bea']] as const) {
    await x.type('Your name', name); await x.click('Go on')
    expect(await x.yes()).toEqual(['Let people here pay you', 'They see you as', name, 'Your passkey\u2019s number', toHex(x.who), 'Let them'])
    await expect.poll(() => x.texts().join(), { timeout: 15_000 }).not.toContain('They find you by your name'); await sync()
  }
  await a.sees('Bea'); await a.click('Bea'); await a.sees('How much?'); await a.type('Amount', '12.5'); await a.sees('Pay 12.50 points to Bea (directory)')
  await a.click('Pay 12.50 points to Bea (directory)')
  expect(await a.approve()).toBe('Pay 12.5 “points” [1]?')
  await a.sees('Done'); await sync(); await b.sees('12.50 points')
  const asset = toHex(currencyOf(b.app, 'points'))
  expect(await Promise.all([a, b].map(async x => (await b.ledger.balances(x.who)).get(asset)))).toEqual([98750n, 1250n])
}, 90_000)

it('asks at the approval window about the accounts that the ledger has, and about what is set aside', () => { for (const { id } of [account, under]) expect(window).toContain(toHex(id)) })

it('waits, and says nothing is wrong, on a device that has yet to get the page from its log', async () => {
  const ada = createLogIdentity(), bea = createLogIdentity(), host = new LogService({ identity: createLogIdentity(), store: new MemoryBytesStore() })
  const genesis = await createLog(host, { creator: ada, finality: ORDER(ada), initialAuthority: admitAs(bea.id, 'writer'), settings: ledgerSettings(ORDER(ada)) })
  const [owner, friend] = await Promise.all([ada, bea].map(identity => LogApplicationSession.open({ genesis, host, identity, store: new MemoryBytesStore(), syncIntervalMs: 0, checkpoints: { trust: 'none', publishEvery: 0 } })))
  closing.push(() => owner!.close(), () => friend!.close())
  const served = await provedApp(bundled(lean), ofMoney({ currency: 'points', topic: 'money', programs: loadLedgerPrograms, accounts, members: membersOf(friend!) }, { key: null }))({ app: friend!, identity: bea }), told: Shown[] = []
  closing.push(() => { served.close() })
  served.subscribe(m => told.push(m as Shown))
  await served.methods['app.open']('tab')
  await served.methods['app.usePasskey']('tab', mldsa65PublicKeyFromSeedSync(await testPasskey(2).derive(approvalPurpose(ada.id))))
  expect(told).toEqual([])
  await owner!.sync(); await bindRules(owner!, 'money', made.reducer!); await owner!.sync(); await friend!.sync()
  await expect.poll(() => JSON.stringify(told), { timeout: 15_000 }).toContain('Its owner has yet to begin.')
}, 60_000)

it('pays small amounts without the passkey, up to so much a day, and never more', async () => {
  // A log takes its clock as it opens
  let days = 0
  const now = Date.now, clock = vi.spyOn(Date, 'now').mockImplementation(() => now() + days * DAY)
  closing.push(() => clock.mockRestore())
  const { a, b, sync } = await page()
  await a.open(); await b.open(); await a.type('How much', '1000'); await a.click('Go on'); await a.yes(); await a.sees('1000.00 points'); await sync()
  for (const [x, name] of [[a, 'Ada'], [b, 'Bea']] as const) { await x.type('Your name', name); await x.click('Go on'); await x.yes(); await expect.poll(() => x.texts().join(), { timeout: 15_000 }).not.toContain('They find you by your name'); await sync() }
  await a.sees('Each payment asks for your passkey')
  const asset = currencyOf(a.app, 'points'), sum = (amount: bigint) => ({ resourceId: asset, amount }), [adas, beas] = [a, b].map(x => principalId(x.identity.publicKey)) as [Uint8Array, Uint8Array]
  /** What the key of somebody's device does around the app. */
  const alone = async (x: typeof a, plan: IntentPlan, commandId: string, byNobodyElse = false) => {
    const at = principalId(x.identity.publicKey), terms = await x.ledger.terms(), drawn = await draw(terms, { ...plan, once: { at, id: newOnce() } }, below => x.ledger.needs(below), at)
    const entry = signDrawn(terms, byNobodyElse ? { ...drawn, deal: { ...drawn.deal, signers: [at] } } : drawn, []), name = idOf(entry)
    return { name, outcome: (await x.ledger.submit(entry, { commandId, keys: [x.identity.publicKey], approved: name })).outcome }
  }

  // Bea begins an account for Ada, of just the kind that the app makes, with a right in it for her own device. It is another account than the one that Ada's app
  // puts money into, since an account's id says what it began with, and nobody can begin that one with anything else
  const daily = { period: { ms: BigInt(DAY), amount: 2000n }, untilMs: BigInt((Math.floor(Date.now() / DAY) + 30) * DAY) }
  const hers = purseOf(fromHex(a.app.session.logId), account.id, a.who)
  const trap = newAccount(account.id, rules(group(1, a.who)), { rights: [right(sha256(utf8('trap')), asset, beas, daily)], salt: hers.first!.salt })
  expect(trap.at).not.toEqual(hers.at)
  expect((await alone(b, { asks: [{ ...trap, at: hers.at }], signers: [beas] }, 'forged')).outcome).toBe('ask:malformed')
  expect((await alone(b, { asks: [trap], signers: [beas] }, 'trap')).outcome).toBe('accepted')
  await sync()

  await a.click('Set a daily limit'); await a.type('A day', '20'); await a.type('Put in', '50'); await a.click('Go on')
  expect(await a.yes()).toEqual(['Pay without your passkey, up to a limit', 'This device can pay each day', '20.00 points', 'You put in for that', '50.00 points', 'For so many days', '30', 'Allow it'])
  await a.approve()
  await a.sees('Done'); await a.click('OK'); await a.sees('Without your passkey: 50.00 points'); await a.sees('This device: 20.00 points a day'); await a.sees('20.00 points left today')
  expect((await a.ledger.balances(trap.at)).size).toBe(0)

  const pays = async (much: string, how: string) => { const words = `Pay ${much} points to Bea (directory)`; await a.sees('Bea'); await a.click('Bea'); await a.sees('How much?'); await a.type('Amount', much); await a.sees(how); await a.click(words) }
  const [AT_ONCE, ASKED] = ['This goes out at once.', 'Your passkey is asked for this.']
  await pays('15.00', AT_ONCE)
  await a.sees('Done'); expect(a.asks).toEqual([])
  await a.click('OK'); await a.sees('Without your passkey: 35.00 points'); await a.sees('5.00 points left today')
  await sync(); await b.sees('15.00 points')

  // One hundredth more than is left today, and it is the passkey's, though there is enough in it
  await pays('5.01', ASKED)
  expect(await a.approve()).toBe('Pay 5.01 “points” [1]?')
  await a.sees('Done'); await a.click('OK'); await a.sees('5.00 points left today')

  // The device's key around the app: no more than that goes out today, and nothing of the passkey's balance
  expect([...await a.ledger.contracts({ program: account.id, named: adas })].map(([at]) => at)).toEqual([toHex(hers.at)])
  const purse = { at: hers.at, program: account.id }, [id] = [...(await a.ledger.stateOf(purse.at)).keys()].filter(key => key.startsWith(toHex(utf8('right/')))).map(key => fromHex(key.slice(12)))
  const draws = (amount: bigint) => pay({ from: byRight(purse, { signers: [adas] }, asset, id!), to: b.who, ...sum(amount) })
  expect((await alone(a, draws(501n), 'more')).outcome).toBe('no:5')
  expect((await alone(a, { gives: [{ from: { owner: a.who, resourceId: asset }, amount: 1n, to: b.who }] }, 'theirs', true)).outcome).toBe('intent:no_say')
  expect((await alone(a, draws(100n), 'fits')).outcome).toBe('accepted')
  await a.sees('4.00 points left today')

  // Tomorrow it can pay as much again
  days = 1
  expect((await alone(a, draws(100n), 'tomorrow')).outcome).toBe('accepted')
  await a.sees('19.00 points left today'); await a.sees('Without your passkey: 33.00 points')
  await pays('19.00', AT_ONCE); await a.sees('Done'); expect(a.asks).toEqual([]); await a.click('OK'); await a.sees('0.00 points left today')
  expect((await alone(a, draws(1n), 'again')).outcome).toBe('no:5')

  await a.click('End')
  expect(await a.yes()).toEqual(['End paying without your passkey', 'Who can pay now', 'This device', 'Each day', '20.00 points', 'Its number', toHex(id!), 'End it'])
  await a.approve(); await a.sees('Done'); await a.click('OK'); await a.sees('Without your passkey: 14.00 points')
  expect((await alone(a, draws(1n), 'ended')).outcome).toBe('no:6')
  await a.click('Take back')
  expect(await a.yes()).toEqual(['Take back what you put in', 'How much', '14.00 points', 'What ends', 'No device can pay without your passkey any more', 'Take it back'])
  await a.approve(); await a.sees('Done'); await a.click('OK'); await a.sees('Without your passkey: 0.00 points')
  await sync()
  expect(await Promise.all([a, b].map(async x => (await b.ledger.balances(x.who)).get(toHex(asset))))).toEqual([95899n, 4101n])
}, 120_000)

it('lets an owner remove somebody, who is out with their device and keeps their money', async () => {
  const { a, b, sync } = await page()
  await a.open(); await b.open(); await a.type('How much', '1000'); await a.click('Go on'); await a.yes(); await a.sees('1000.00 points'); await sync()
  await b.sees('Let people here pay you'); await b.type('Your name', 'Bea'); await b.click('Go on'); await b.yes(); await b.sees('0.00 points'); await sync()
  await a.sees('Who is here'); await expect.poll(() => a.texts().includes('Bea'), { timeout: 15_000 }).toBe(true)
  expect(b.texts().join()).not.toContain('Who is here')
  // Whoever is no owner gets no sheet for it, whatever their tab asks for
  expect(await b.tab.extensions.call('app.propose', ['tab', ['log', ['page', ['people', ['remove', a.identity.id]]]]])).toBeNull()

  await a.click('Remove')
  expect(await a.yes()).toEqual(['Remove somebody from this page', 'Who', 'Bea', 'Their number', b.identity.id, 'What it does', 'Their devices are out at once, and stay out until somebody lets them back in',
    'Their money', 'It stays theirs, but they can\u2019t pay with it on this page while they are out', 'Remove them'])
  await expect.poll(() => a.app.members().some(m => m.principalHex === b.identity.id), { timeout: 15_000 }).toBe(false)
  await expect.poll(() => a.texts().filter(t => t === 'Remove').length, { timeout: 15_000 }).toBe(0)
  await sync()
  expect(b.app.isMember()).toBe(false)
  // They are paid all the same: it is their passkey's
  await a.click('Bea'); await a.sees('How much?'); await a.type('Amount', '1'); await a.click('Pay 1.00 points to Bea (directory)'); await a.approve(); await a.sees('Done')
  expect((await a.ledger.balances(b.who)).get(toHex(currencyOf(a.app, 'points')))).toBe(100n)
}, 90_000)

it('lets an owner say what somebody may do, but not what they may do themselves', async () => {
  const { a, b, sync } = await page()
  await a.open(); await b.open(); await a.type('How much', '1000'); await a.click('Go on'); await a.yes(); await a.sees('1000.00 points'); await sync()
  await b.sees('Let people here pay you'); await b.type('Your name', 'Bea'); await b.click('Go on'); await b.yes(); await b.sees('0.00 points'); await sync()
  await expect.poll(() => a.texts().includes('Bea'), { timeout: 15_000 }).toBe(true)
  const role = async (who: string, to: string) => a.tab.extensions.call('app.propose', ['tab', ['log', ['page', ['people', ['role', who, to]]]]])
  expect([await role(a.identity.id, 'reader'), await role(b.identity.id, 'writer')]).toEqual([null, null])
  expect(await b.tab.extensions.call('app.propose', ['tab', ['log', ['page', ['people', ['role', b.identity.id, 'administrator']]]]])).toBeNull()

  await a.did('Select', 'onChange', ['picks', 'Can read'], n => n.is.looks.some(([name, is]) => name === 'aria-label' && is[1] === 'What Bea may do'))
  expect(await a.yes()).toEqual(['Change what somebody may do here', 'Who', 'Bea', 'Their number', b.identity.id, 'So far', 'Read and write', 'From now on', 'Only read', 'Change it'])
  await expect.poll(() => a.app.members().find(m => m.principalHex === b.identity.id)?.role, { timeout: 15_000 }).toBe('reader')
  await sync()
  expect([b.app.can('write'), a.app.can('admin')]).toEqual([false, true])
}, 90_000)

it('lets an owner invite people by a link that only they see, and take it back', async () => {
  const { a, b, joins, sync } = await page()
  await a.open(); await b.open(); await a.type('How much', '1000'); await a.click('Go on'); await a.yes(); await a.sees('1000.00 points'); await sync()
  await a.sees('Invite people'); await a.click('Invite')
  expect(await a.yes()).toEqual(['Invite to this page', 'Who can join with it', 'Whoever has the link, and only the first who does', 'What they may do here', 'Read and write', 'For how long', '7 days',
    'The link', 'Only you are shown it, and whoever you give it to can pass it on', 'Make the link'])
  await a.sees('https://page.example/#invite=')
  const token = /#invite=([0-9a-f]{64})/u.exec(a.texts().join())![1]!
  await sync(); await b.sees('Let people here pay you')
  expect(b.texts().join()).not.toContain('invite')
  expect(JSON.stringify(b.app.invites())).not.toContain(token)
  expect(await joins(token)).toBe('writer')
  await expect(joins(token)).rejects.toThrow()

  // Nobody can join with the first one any more, so its link goes
  await a.app.sync(); await expect.poll(() => a.texts().join(), { timeout: 15_000 }).not.toContain('#invite=')
  await a.click('Invite'); await a.yes(); await a.sees('0 of 1 joined, ends in 7 days'); await a.sees('#invite=')
  const [id] = a.app.invites().filter(i => i.uses === 0).map(i => i.inviteId), second = /#invite=([0-9a-f]{64})/u.exec(a.texts().join())![1]!
  await a.click('Take back')
  expect(await a.yes()).toEqual(['Take back an invitation', 'Its number', id, 'What people may do who join with it', 'Read and write', 'What it does', 'Nobody can join with it any more. Whoever has already, stays', 'Take it back'])
  await expect.poll(() => a.texts().join(), { timeout: 15_000 }).not.toContain('#invite=')
  await a.app.sync()
  await expect(joins(second)).rejects.toThrow()
}, 90_000)

it('begins once, and finds nothing under another name than the owner gave it', async () => {
  const { a, b, sync } = await page(['points', 'gold'])
  await a.open(); await a.sees('This page has no points yet')
  await a.type('How much', '5'); await a.click('Go on'); await a.yes(); await a.sees('5.00 points'); await sync()
  const command = ['log', ['money', { to: toHex(a.who), much: 1, currency: 'points' }]]
  expect(await a.tab.extensions.call('app.propose', ['tab', command])).toBeNull()
  await expect(b.open()).rejects.toThrow('This ledger does not know gold')
}, 60_000)

/** The owner's part of what is known: `people` for an owner. */
const itself = (people: readonly object[] | null) => ({ people: { admin: people !== null, people: people ?? [] }, invites: { admin: people !== null, there: [], made: null },
  release: { admin: people !== null, now: '0a', waits: people && { release: '1b', words: '2c', by_: 'bob', name: 'Bea', changes: true } } })

it('signs for the ledger alone, and each command has the words of its own rules', () => {
  const guard = new CommandGuard(lean), id = (c: string) => c.repeat(64), who = (key: string, name: string, has: number) => ({ key, id: key, name, source: ['directory'] as const, has, final: has })
  const known: Known = { me: 'ann', state: { ledger: { pay: { me: who(id('a'), 'Ada', 500), others: [who(id('b'), 'Bea', 0)], currency: { name: 'points', logId: id('c'), domainId: 'ledger', asset: id('d') }, dispute: null, change: null }, device: id('9'), program: id('8'), work: 760, today: 3, purse: null },
    topic: { people: [], mine: id('a') }, log: { money: { owner: false, begun: true, mine: id('a'), currency: 'points' }, page: itself([{ who: 'ann', name: 'Ada', role: 'administrator' }, { who: 'bob', name: 'Bea', role: 'writer' }]) } } } as unknown as Known
  const title = (command: unknown) => guard.means(known, command as never)?.title ?? null
  expect(title(['ledger', ['pay', { to: id('b'), much: 100 }]])).toBe('Pay 1.00 points to Bea (directory)')
  expect(title(['topic', { key: id('a'), name: 'Ada' }])).toBe('Let people here pay you')
  expect(title(['log', ['page', ['people', ['remove', 'bob']]]])).toBe('Remove somebody from this page')
  expect(guard.means(known, ['log', ['page', ['release', ['take', '1b', '2c']]]] as never)?.fields.map(f => f.value)).toEqual(['1b', '0a', 'Bea', 'bob', 'Others than now. What its buttons and sheets say, and what is done then, goes by this version\u2019s own words from then on', '2c'])
  for (const no of [['log', ['page', ['people', ['remove', 'ann']]]], ['log', ['page', ['people', ['remove', 'carl']]]], ['log', ['page', ['release', ['take', '1b', '2d']]]], ['log', ['page', ['release', ['take', '1c', '2c']]]], ['ledger', ['pay', { to: id('b'), much: 501 }]], ['ledger', ['allow', 501, 1, 30]], ['ledger', ['stop', id('7')]], ['ledger', ['back']], ['topic', { key: id('b'), name: 'Ada' }], ['log', ['money', { to: id('a'), much: 1, currency: 'points' }]], ['more', {}], { to: id('b'), much: 100 }]) expect(title(no)).toBeNull()
})

it('writes for a daily limit just the bytes that the kit makes', () => {
  const guard = new CommandGuard(lean), key = (n: number) => new Uint8Array(32).fill(n), hex = (n: number) => toHex(key(n)), [me, bea, asset, old, other, program, device] = [1, 2, 4, 6, 7, 8, 9].map(key) as [Uint8Array, Uint8Array, Uint8Array, Uint8Array, Uint8Array, Uint8Array, Uint8Array]
  const who = (n: number, name: string, has: number) => ({ key: hex(n), id: hex(n), name, source: ['directory'], has, final: has }), has = 8000, today = 20_000
  const mine = { id: hex(6), key: hex(6), each: 5000, left: 5000, here: true, live: true, until_: 'day' }, another = { ...mine, id: hex(7), key: hex(7), here: false }
  const known = (purse: unknown): Known => ({ me: 'ada', state: { ledger: { pay: { me: who(1, 'Ada', 10_000), others: [who(2, 'Bea', 0)], currency: { name: 'points', logId: hex(3), domainId: 'ledger', asset: hex(4) }, dispute: null, change: null }, device: hex(9), program: hex(8), work: 760, today, purse },
    topic: { people: [], mine: hex(1) }, log: { money: { owner: false, begun: true, mine: hex(1), currency: 'points' }, page: itself(null) } } }) as unknown as Known
  let press = 0
  const made = (purse: unknown, command: unknown, once: Uint8Array): string => {
    const now = known(purse), sheet = guard.propose('tab', now, ['ledger', command] as never)
    expect(sheet, JSON.stringify(command)).not.toBeNull()
    const { sentence: s, id } = sheet!, go = guard.confirm({ by: { tab: 'tab', press: ++press, at: 'sheet' }, id, now, seen: ['sheet', [s.title, ...s.fields.flatMap(f => [f.label, f.value]), s.confirm ?? s.title]] })
    if (go.go !== 'send') throw new Error(JSON.stringify(go))
    return toHex(go.sign(once)!)
  }
  // Their purse, whose id follows from the log and their passkey. Until it has begun, the plan that first speaks for it begins it
  const first = purseOf(key(3), program, me), at = { at: first.at, program }, signers = [me], sum = (amount: number) => ({ resourceId: asset, amount: BigInt(amount) })
  const full = { begun: true, has, rights: [another, mine] }, waiting = { begun: false, has, rights: [] }
  const daily = (once: Uint8Array, each: number, days: number) => right(once, asset, device, { period: { ms: BigInt(DAY), amount: BigInt(each) }, untilMs: BigInt((today + days) * DAY) })
  const into = (amount: number) => [{ from: { owner: me, resourceId: asset }, amount: BigInt(amount), to: at.at }]
  const cases: readonly (readonly [purse: unknown, command: unknown, plan: (once: Uint8Array) => IntentPlan])[] = [
    [null, ['allow', 6000, 2000, 30], once => ({ ...decide(first, { signers }, { rights: [daily(once, 2000, 30)] }), gives: into(6000) })],
    [waiting, ['allow', 100, 3000, 7], once => ({ ...decide(first, { signers }, { rights: [daily(once, 3000, 7)] }), gives: into(100) })],
    [waiting, ['back'], () => pay({ from: acting(first, { signers }), to: me, ...sum(has) })],
    [full, ['allow', 100, 3000, 7], once => ({ ...decide(at, { signers }, { rights: [daily(once, 3000, 7)], revokes: [old] }), gives: into(100) })],
    [{ ...full, rights: [another] }, ['allow', 0, 3000, 7], once => decide(at, { signers }, { rights: [daily(once, 3000, 7)] })],
    [full, ['stop', hex(7)], () => decide(at, { signers }, { revokes: [other] })],
    [full, ['back'], () => pay({ from: acting(at, { signers }, { revokes: [other, old] }), to: me, ...sum(has) })],
    [{ ...full, has: 0 }, ['back'], () => decide(at, { signers }, { revokes: [other, old] })],
    [full, ['pay', { to: hex(2), much: 5000 }], () => pay({ from: byRight(at, { signers: [device] }, asset, old), to: bea, ...sum(5000) })],
    [full, ['pay', { to: hex(2), much: 5001 }], () => pay({ from: me, to: bea, ...sum(5001) })],
  ]
  for (const once of [newOnce(2), key(255)]) for (const [purse, command, plan] of cases)
    expect(made(purse, command, once), JSON.stringify(command)).toBe(toHex(Deal.encode(drawUp({ logId: key(3), domainId: 'ledger', author: me }, { ...plan(once), once: { id: once } }, ({ input }) => { const told = Told.decode(input); return { fuel: 760 + (told.first?.length ?? 0) + (told.input?.length ?? 0), uses: [], signers: [] } }).deal)))
})

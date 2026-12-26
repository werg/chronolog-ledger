import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { MessageChannel } from 'node:worker_threads'
import { admitAs, committeePolicy, createLogIdentity } from '@chronolog/peer-session'
import { MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { connectLogApplication, createLog, LogApplicationSession, LogService, type LogOwnerPort } from '@chronolog/peer-session/log-service'
import { approvalPurpose } from '@chronolog/peer-session/approval-window'
import { testPasskey } from '@chronolog/peer-session/testing'
import { fromHex, mldsa65PublicKeyFromSeedSync, principalId, toHex, txId } from '@chronolog-ledger/core'
import { drawUp, newOnce, takeFrom } from '@chronolog-ledger/kit'
import { LEDGER_DOMAIN, LEDGER_FACT_FUEL, ledgerPageTopics, LedgerSession, loadLedgerProgram } from '@chronolog-ledger/runtime'
import { makeApp, type AppMade, type AppModule, type Event, type Node, type Sentence } from '@chronolog-ledger/ui/app'
import { bindRules } from '@chronolog-ledger/ui/bind'
import { bundled, provedApp, type Asked, type Known, type Shown } from '@chronolog-ledger/ui/device'
import { CommandGuard } from '@chronolog-ledger/ui/guard'
import { serveApp } from '@chronolog-ledger/ui/serve'
import { find, labelled, readOf, textsOf, type Which } from '@chronolog-ledger/ui/testing'
import { afterEach, beforeAll, expect, it } from 'vitest'
import { transactionKind } from './approval.js'
import type { TransactionAsked } from './asked.js'
import { currencyOf, ofMoney, type Members } from './money.js'

let made: AppMade, lean: AppModule
beforeAll(async () => {
  made = makeApp(await readFile(new URL('../../../formal/pay/out/Money.program', import.meta.url), 'utf8'), 'Money')
  const dir = await mkdtemp(join(tmpdir(), 'money-'))
  try { await writeFile(join(dir, 'money.mjs'), made.device); lean = await import(/* @vite-ignore */ join(dir, 'money.mjs')) as AppModule } finally { await rm(dir, { recursive: true }) }
}, 60_000)
const closing: (() => unknown)[] = []
afterEach(async () => { for (const close of closing.splice(0).reverse()) await close() })

/** On a log without accounts everybody is their one device. */
const membersOf = (app: LogApplicationSession): Members => ({
  removable: () => app.members().filter(m => m.principalHex !== app.identity.id).map(m => ({ who: m.principalHex, name: m.displayName ?? '' })),
  remove: who => app.removeDevice(who),
})

/** A page's log as its owner has it once the app is there: nobody has said anything yet, and there is no money. */
async function page(called: readonly [string, string] = ['points', 'points']) {
  const ada = createLogIdentity(), bea = createLogIdentity(), host = new LogService({ identity: createLogIdentity(), store: new MemoryBytesStore() })
  const genesis = await createLog(host, { creator: ada, finality: committeePolicy([ada.publicKeyHex], 1, { quietMs: 0, intervalMs: 0 }), initialAuthority: admitAs(bea.id, 'writer'),
    domains: [{ domain: 'app', topics: ['money'], isDefaultDomain: true }, { domain: LEDGER_DOMAIN, topics: Object.keys(ledgerPageTopics()), isDefaultDomain: false, factFuel: LEDGER_FACT_FUEL }] })
  const program = await loadLedgerProgram()
  const open = async (identity: typeof ada, n: 1 | 2) => {
    const app = await LogApplicationSession.open({ genesis, host, identity, store: new MemoryBytesStore(), syncIntervalMs: 0, checkpoints: { trust: 'none', publishEvery: 0 } })
    await app.sync()
    if (n === 1) { await bindRules(app, 'money', made.reducer!); await app.sync() }
    const key = mldsa65PublicKeyFromSeedSync(await testPasskey(n).derive(approvalPurpose(ada.id))), places = new Map<string, Node>(), asks: Asked[] = [], ledger = LedgerSession.on(app)
    const { port1, port2 } = new MessageChannel(), served = await provedApp(bundled(lean), ofMoney({ currency: called[n - 1]!, topic: 'money', program: async () => program, members: membersOf(app) }, { key: null }))({ app, identity })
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
        const ask = asks.shift()!, window = await transactionKind([]).show({ origin: 'https://page.example', of: structuredClone(ask.of) as TransactionAsked, object: () => Promise.reject(new Error('nothing else')) })
        await tab.extensions.call('app.answer', ['tab', ask.id, (await window.yes(testPasskey(n)) as { answer: unknown }).answer, null])
        return window.shown.writes[0]!.title
      } }
  }
  const a = await open(ada, 1), b = await open(bea, 2)
  return { a, b, sync: async () => { for (const x of [a, b, a, b]) await x.app.sync() } }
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

it('waits, and says nothing is wrong, on a device that has yet to get the page from its log', async () => {
  const ada = createLogIdentity(), bea = createLogIdentity(), host = new LogService({ identity: createLogIdentity(), store: new MemoryBytesStore() })
  const genesis = await createLog(host, { creator: ada, finality: committeePolicy([ada.publicKeyHex], 1, { quietMs: 0, intervalMs: 0 }), initialAuthority: admitAs(bea.id, 'writer'),
    domains: [{ domain: 'app', topics: ['money'], isDefaultDomain: true }, { domain: LEDGER_DOMAIN, topics: Object.keys(ledgerPageTopics()), isDefaultDomain: false, factFuel: LEDGER_FACT_FUEL }] })
  const [owner, friend] = await Promise.all([ada, bea].map(identity => LogApplicationSession.open({ genesis, host, identity, store: new MemoryBytesStore(), syncIntervalMs: 0, checkpoints: { trust: 'none', publishEvery: 0 } })))
  closing.push(() => owner!.close(), () => friend!.close())
  const served = await provedApp(bundled(lean), ofMoney({ currency: 'points', topic: 'money', program: loadLedgerProgram, members: membersOf(friend!) }, { key: null }))({ app: friend!, identity: bea }), told: Shown[] = []
  closing.push(() => { served.close() })
  served.subscribe(m => told.push(m as Shown))
  await served.methods['app.open']('tab')
  await served.methods['app.usePasskey']('tab', mldsa65PublicKeyFromSeedSync(await testPasskey(2).derive(approvalPurpose(ada.id))))
  expect(told).toEqual([])
  await owner!.sync(); await bindRules(owner!, 'money', made.reducer!); await owner!.sync(); await friend!.sync()
  await expect.poll(() => JSON.stringify(told), { timeout: 15_000 }).toContain('Its owner has yet to begin.')
}, 60_000)

it('pays small amounts without the passkey, up to what was set aside, and never more', async () => {
  const { a, b, sync } = await page()
  await a.open(); await b.open(); await a.type('How much', '1000'); await a.click('Go on'); await a.yes(); await a.sees('1000.00 points'); await sync()
  for (const [x, name] of [[a, 'Ada'], [b, 'Bea']] as const) { await x.type('Your name', name); await x.click('Go on'); await x.yes(); await expect.poll(() => x.texts().join(), { timeout: 15_000 }).not.toContain('They find you by your name'); await sync() }
  await a.sees('Each payment asks for your passkey')

  await a.click('Set some aside'); await a.type('Limit', '20'); await a.click('Go on')
  expect(await a.yes()).toEqual(['Pay without your passkey, up to a limit', 'All that this device can pay', '20.00 points', 'For so many days', '30', 'Set it aside'])
  expect(await a.approve()).toBe('Sign this transaction?')
  await a.sees('Done'); await a.click('OK'); await a.sees('This device: 20.00 points')

  const pays = async (much: string, words: string) => { await a.sees('Bea'); await a.click('Bea'); await a.sees('How much?'); await a.type('Amount', much); await a.sees(words); await a.click(words) }
  await pays('5', 'Pay 5.00 points to Bea (directory)')
  await a.sees('Done'); expect(a.asks).toEqual([])
  await a.click('OK'); await a.sees('This device: 15.00 points')
  await sync(); await b.sees('5.00 points')

  // One hundredth more than there is, and it is the passkey's
  await pays('15.01', 'Pay 15.01 points to Bea (directory)')
  expect(await a.approve()).toBe('Pay 15.01 “points” [1]?')
  await a.sees('Done'); await a.click('OK'); await a.sees('This device: 15.00 points')

  // The device's key around the app: out of the row it gets no more than that, and out of the passkey's balance nothing
  const [[id, row]] = [...await a.ledger.rows({ owner: a.who })] as [[string, Awaited<ReturnType<typeof a.ledger.rows>> extends Map<string, infer R> ? R : never]], me = principalId(a.identity.publicKey)
  const alone = async (plan: Parameters<typeof drawUp>[1], commandId: string) => { const { body } = drawUp(await a.ledger.terms(), { ...plan, once: { at: me, id: newOnce() } }, a.who); return a.ledger.outcome((await a.ledger.submit({ intent: { body, signatures: [null] } }, { commandId, keys: [a.identity.publicKey], approved: txId(body) })).factId) }
  expect(await alone(takeFrom({ rowId: fromHex(id), row: { ...row, amount: 5000n } as typeof row }, 1501n, me, b.who), 'more')).toBe('row:too_little')
  expect(await alone({ takes: [{ from: { owner: a.who, resourceId: currencyOf(a.app, 'points') }, amount: 1n, to: b.who, by: me }] }, 'theirs')).toBe('intent:no_say')
  expect(await alone(takeFrom({ rowId: fromHex(id), row }, 100n, me, b.who), 'fits')).toBe('accepted')
  await a.sees('This device: 14.00 points')

  await a.click('Take back')
  expect(await a.yes()).toEqual(['Take back what was set aside', 'How much', '14.00 points', 'Who can pay with it now', 'This device', 'Its number', id, 'Take it back'])
  await a.approve(); await a.sees('Done'); await a.click('OK'); await a.sees('Each payment asks for your passkey')
  await sync()
  const asset = toHex(currencyOf(b.app, 'points'))
  expect(await Promise.all([a, b].map(async x => (await b.ledger.balances(x.who)).get(asset)))).toEqual([97899n, 2101n])
}, 90_000)

it('lets an owner remove somebody, who is out with their device and keeps their money', async () => {
  const { a, b, sync } = await page()
  await a.open(); await b.open(); await a.type('How much', '1000'); await a.click('Go on'); await a.yes(); await a.sees('1000.00 points'); await sync()
  await b.sees('Let people here pay you'); await b.type('Your name', 'Bea'); await b.click('Go on'); await b.yes(); await b.sees('0.00 points'); await sync()
  await a.sees('Who is here'); await expect.poll(() => a.texts().includes('Bea'), { timeout: 15_000 }).toBe(true)
  expect(b.texts().join()).not.toContain('Who is here')
  // Whoever is no owner gets no sheet for it, whatever their tab asks for
  expect(await b.tab.extensions.call('app.propose', ['tab', ['log', ['people', { who: a.identity.id }]]])).toBeNull()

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

it('begins once, and finds nothing under another name than the owner gave it', async () => {
  const { a, b, sync } = await page(['points', 'gold'])
  await a.open(); await a.sees('This page has no points yet')
  await a.type('How much', '5'); await a.click('Go on'); await a.yes(); await a.sees('5.00 points'); await sync()
  const command = ['log', ['money', { to: toHex(a.who), much: 1, currency: 'points' }]]
  expect(await a.tab.extensions.call('app.propose', ['tab', command])).toBeNull()
  await expect(b.open()).rejects.toThrow('This ledger does not know gold')
}, 60_000)

it('signs for the ledger alone, and each command has the words of its own rules', () => {
  const guard = new CommandGuard(lean), id = (c: string) => c.repeat(64), who = (key: string, name: string, has: number) => ({ key, id: key, name, source: ['directory'] as const, has, final: has })
  const known: Known = { me: 'ann', state: { ledger: { pay: { me: who(id('a'), 'Ada', 500), others: [who(id('b'), 'Bea', 0)], currency: { name: 'points', logId: id('c'), domainId: 'ledger', asset: id('d') }, dispute: null }, device: id('9'), asides: [] },
    topic: { people: [], mine: id('a') }, log: { money: { owner: false, begun: true, mine: id('a'), currency: 'points' }, people: { admin: true, people: [{ who: 'ann', name: 'Ada' }, { who: 'bob', name: 'Bea' }] } } } } as unknown as Known
  const title = (command: unknown) => guard.means(known, command as never)?.title ?? null
  expect(title(['ledger', ['pay', { to: id('b'), much: 100 }]])).toBe('Pay 1.00 points to Bea (directory)')
  expect(title(['topic', { key: id('a'), name: 'Ada' }])).toBe('Let people here pay you')
  expect(title(['log', ['people', { who: 'bob' }]])).toBe('Remove somebody from this page')
  for (const no of [['log', ['people', { who: 'ann' }]], ['log', ['people', { who: 'carl' }]], ['ledger', ['pay', { to: id('b'), much: 501 }]], ['ledger', ['fill', 501, 30]], ['topic', { key: id('b'), name: 'Ada' }], ['log', ['money', { to: id('a'), much: 1, currency: 'points' }]], ['more', {}], { to: id('b'), much: 100 }]) expect(title(no)).toBeNull()
})

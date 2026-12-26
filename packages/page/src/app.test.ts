import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { MessageChannel } from 'node:worker_threads'
import { admitAs, committeePolicy, createLogIdentity, type DomainOptions } from '@chronolog/peer-session'
import { MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { connectLogApplication, createLog, LogApplicationSession, LogService, type LogOwnerPort } from '@chronolog/peer-session/log-service'
import { fromHex, IntentBody, principalId, toHex, topic, txId } from '@chronolog-ledger/core'
import { asset, drawUp, newOnce, pay } from '@chronolog-ledger/kit'
import { LEDGER_DOMAIN, LEDGER_FACT_FUEL, ledgerPageTopics, LedgerSession, loadLedgerProgram, transitionPayload } from '@chronolog-ledger/runtime'
import { genesisOf } from '@chronolog-ledger/runtime/testing'
import { makeApp, type AppModule, type Event, type Node, type Sentence } from '@chronolog-ledger/ui/app'
import { bundled, provedApp, type Known, type Shown } from '@chronolog-ledger/ui/device'
import { checker } from '@chronolog-ledger/ui/lean'
import { bindReleases, release, released } from '@chronolog-ledger/ui/release'
import { serveApp } from '@chronolog-ledger/ui/serve'
import { find, readOf, textsOf, Trial, type Places, type Which } from '@chronolog-ledger/ui/testing'
import { afterEach, beforeAll, describe, expect, it } from 'vitest'
import { ofAccount, ofLedger, type About } from './app.js'

let text: string, lean: AppModule, slow: AppModule
beforeAll(async () => {
  text = await readFile(new URL('../../../formal/pay/out/Pay.program', import.meta.url), 'utf8')
  const dir = await mkdtemp(join(tmpdir(), 'pay-'))
  const load = async (quick: boolean): Promise<AppModule> => {
    const made = makeApp(text, 'Pay', { quick })
    expect(made.reducer).toBeNull()
    await writeFile(join(dir, `${quick}.mjs`), made.device)
    return await import(/* @vite-ignore */ join(dir, `${quick}.mjs`)) as AppModule
  }
  try { [lean, slow] = [await load(true), await load(false)] } finally { await rm(dir, { recursive: true }) }
}, 60_000)

const closing: (() => unknown)[] = []
afterEach(async () => { for (const close of closing.splice(0).reverse()) await close() })

const key = (n: number) => new Uint8Array(32).fill(n), hex = (n: number) => toHex(key(n))
const person = (n: number, name: string, has: number, final = has, source: readonly ['directory'] | readonly ['selfDeclared', string] = ['directory']) => ({ key: hex(n), id: hex(n), name, source, has, final })
const known = (has = 5000, others = [person(2, 'Bea', 700)]): Known => ({ me: hex(1), state: { me: person(1, 'Ada', has, 4000), others, currency: { name: 'points', logId: hex(3), domainId: 'ledger', asset: hex(4) } } })

const offered = (places: Places) => [...places.values()].filter(n => n.el === 'Button' && !n.is.off && n.sending).map(n => n.sending!.sentence.title)
const PAY = 'Pay 12.50 points to Bea (directory)'

const paying = async (by: AppModule, typed: string, of = known()): Promise<Trial> => {
  const it = await Trial.of(by, of)
  closing.push(() => it.close())
  await it.click('Bea'); await it.type('Amount', typed)
  return it
}
const offers = async (...of: Parameters<typeof paying>) => offered((await paying(...of)).places)

describe('the app', () => {
  it('sends what the owner says on the button (with who gave the name), as the exact bytes the kit makes', async () => {
    for (const once of [newOnce(2), key(255)]) for (const by of [lean, slow]) {
      const { body } = drawUp({ logId: key(3), domainId: 'ledger', author: key(1) }, { ...pay({ from: key(1), to: key(2), resourceId: key(4), amount: 1250n }), once: { id: once } })
      const it = await paying(by, '12.5')
      expect(offered(it.places)).toEqual([PAY])
      const sent = await it.click(PAY)
      expect(sent).toMatchObject({ kind: 'send', command: { to: hex(2), much: 1250 } })
      if (sent?.kind === 'send') expect(toHex(sent.sign(once)!)).toBe(toHex(IntentBody.encode(body)))
    }
  }, 60_000)

  it('sends once, however often somebody presses, and says what became of it', async () => {
    const it = await paying(lean, '12.5'), press = it.gesture('Button', 'onClick', ['here'], (_, t) => t.includes(PAY)), first = await it.say(press)
    expect(first?.kind).toBe('send')
    for (const [why, title] of [[undefined, 'Sending'], [null, 'Done'], ['Too little', `Not done: ${PAY}`]] as const) {
      if (why !== undefined && first?.kind === 'send') it.frame = await it.guard.answered(first.command, why)
      expect(textsOf(it.places, find(it.places, 'AlertTitle'))).toEqual([title])
      expect(offered(it.places)).toEqual([])
      // What stood there is gone, so also another press on it does nothing
      expect(await it.say({ ...press, press: ++it.press })).toBeNull()
    }
    await it.click('OK')
    expect(find(it.places, 'Button', (_, t) => t.includes('Pay someone'))).toBeTruthy()
  })

  it('offers nothing when balance is insufficient or two people share name+provenance, and distinguishes self-declared names', async () => {
    expect(await offers(lean, '50.01')).toEqual([])
    expect(await offers(lean, '0')).toEqual([])
    expect(await offers(lean, '12.5', known(5000, [person(2, 'Bea', 0), person(5, 'Bea', 0)]))).toEqual([])
    // Self-declared Bea is distinct from directory Bea and clearly labelled with provenance
    expect(await offers(lean, '12.5', known(5000, [person(2, 'Bea', 0, 0, ['selfDeclared', '0202'])]))).toEqual(['Pay 12.50 points to Bea (self-declared 0202)'])
  })

  it('reads and writes amounts of any size, with either way to compute them', async () => {
    for (const by of [lean, slow]) {
      const rich = known('123456789012345678901' as never)
      for (const [typed, words] of [['12', '12.00'], ['12.5', '12.50'], ['0.07', '0.07'], ['1234567890123456789.01', '1234567890123456789.01']] as const) expect(await offers(by, typed, rich)).toEqual([`Pay ${words} points to Bea (directory)`])
      for (const typed of ['', '.5', '12.', '12.505', '1x', '-1', '1,5', ' 1', '٣']) expect(await offers(by, typed, rich)).toEqual([])
    }
  }, 60_000)

  it('does nothing for a press on what means something else by now', async () => {
    for (const then of [known(1000), known(5000, [person(2, 'Bo', 0)]), known(5000, [person(5, 'Bea', 0)])]) {
      const it = await paying(lean, '12.5'), press = it.gesture('Button', 'onClick', ['here'], (_, t) => t.includes(PAY))
      await it.told(then)
      expect((await it.say(press))?.kind ?? 'nothing').not.toBe('send')
    }
  })
})
/** What stands on the Guard's sheet. */
const onSheet = (s: Sentence): string[] => [s.title, ...s.fields.flatMap(f => [f.label, f.value]), s.confirm ?? s.title].filter(text => text !== '')

const made = async (name: string) => new Uint8Array(await readFile(new URL(`../../../formal/pay/out/${name}`, import.meta.url)))
async function devices(onLog = false) {
  const ada = createLogIdentity(), bea = createLogIdentity(), host = new LogService({ identity: createLogIdentity(), store: new MemoryBytesStore() })
  const domain = (domain: string, topics: string[], isDefaultDomain: boolean): DomainOptions => ({ domain, topics, isDefaultDomain, ...(isDefaultDomain ? {} : { factFuel: LEDGER_FACT_FUEL }) })
  const genesis = await createLog(host, { creator: ada, finality: committeePolicy([ada.publicKeyHex], 1, { quietMs: 0, intervalMs: 0 }), initialAuthority: admitAs(bea.id, 'writer'),
    domains: [domain('app', ['notes', 'releases'], true), domain(LEDGER_DOMAIN, Object.keys(ledgerPageTopics()), false)] })
  const who = [ada, bea].map(i => principalId(i.publicKey)) as [Uint8Array, Uint8Array], ref = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN }
  const points = asset(ref, who[0], { name: 'points', supply: 'fixed' }), about: About = { currency: { name: 'points', asset: points.resourceId }, people: [{ key: who[0], name: 'Ada' }, { key: who[1], name: 'Bea' }] }
  let held: Promise<void> = Promise.resolve()
  const hold = () => { let release = () => {}; held = new Promise(r => { release = r }); return release }
  const open = async (identity: typeof ada) => {
    const app = await LogApplicationSession.open({ genesis, host, identity, store: new MemoryBytesStore(), syncIntervalMs: 0, checkpoints: { trust: 'none', publishEvery: 0 } })
    await app.sync()
    const { port1, port2 } = new MessageChannel(), served = await provedApp(onLog ? released('releases', 'Pay', code => import(/* @vite-ignore */ `data:text/javascript,${encodeURIComponent(code)}`)) : bundled(lean), ofLedger(async () => { await held; return about }))({ app, identity })
    const stop = serveApp(app, port1 as unknown as LogOwnerPort, served), tab = await connectLogApplication(port2 as unknown as LogOwnerPort)
    closing.push(() => app.close(), () => { stop(); served.close(); port1.close(); port2.close() })
    const places = new Map<string, Node>(), texts: string[] = []
    let drawn = 0, count = 0
    tab.extensions.subscribe(m => {
      const s = m as Shown
      for (const at of s.gone) places.delete(at)
      for (const [at, n] of Object.entries(s.changed)) places.set(at, n)
      drawn = s.drawn; texts.push(JSON.stringify([...places.keys()].flatMap(p => textsOf(places, p))))
    })
    const did = (el: string, name: string, event: Event, which?: Which) => {
      const at = find(places, el, which)
      return tab.extensions.call('app.did', ['tab', ++count, { at, name, event, drawn, press: count, read: readOf(places, at, event) }])
    }
    const sees = (what: string) => expect.poll(() => texts.at(-1), { timeout: 20_000 }).toContain(what)
    return { app, tab, ledger: LedgerSession.on(app), texts, places, identity, did, sees, open: () => tab.extensions.call('app.open', ['tab']),
      async goPay(typed: string, words: string) { await did('Button', 'onClick', ['here'], (_, t) => t.includes('Bea')); await sees('How much?'); await did('TextField', 'onChange', ['tells', ['text', typed]]); await sees(words) } }
  }
  const a = await open(ada), b = await open(bea)
  await a.ledger.bind(await loadLedgerProgram(), genesisOf({ assets: [points], accounts: [{ owner: who[0], resourceId: points.resourceId, amount: 5000n }] }))
  if (onLog) { await bindReleases(a.app, 'releases', await checker(), await made('Pay.spec.json')); await release(a.app, 'releases', '1'.repeat(32), await made('Pay.release')) }
  await a.app.sync(); await b.app.sync()
  const has = async (on: typeof a) => Promise.all(who.map(async w => (await on.ledger.balances(w)).get(toHex(points.resourceId)) ?? 0n))
  return { a, b, who, points, has, hold, sync: async () => { for (const x of [a, b, a]) await x.app.sync() } }
}

describe('on a ledger', () => {
  it('pays what the Guard filled on the button, once, and shows what became of it', async () => {
    const { a, b, has, sync } = await devices(true)
    await a.open(); await b.open(); await a.sees('50.00 points')
    await a.goPay('12.5', PAY)
    const first = a.did('Button', 'onClick', ['here'], (_, t) => t.includes(PAY))
    const second = a.did('Button', 'onClick', ['here'], (_, t) => t.includes(PAY))
    expect([await first, await second]).toEqual([true, false])
    await a.sees('Done')
    expect(a.texts.some(t => t.includes('Sending'))).toBe(true)
    expect(await has(a)).toEqual([3750n, 1250n])
    await sync()
    expect(await has(b)).toEqual([3750n, 1250n])
    await b.sees('12.50 points')
  }, 60_000)

  it('says so if the ledger refuses it, and nothing changes then', async () => {
    const { a, who, points, has, hold } = await devices(), words = 'Pay 40.00 points to Bea (directory)'
    await a.open(); await a.sees('50.00 points'); await a.goPay('40', words)
    const release = hold(), drawn = drawUp(await a.ledger.terms(), { ...pay({ from: who[0], to: who[1], resourceId: points.resourceId, amount: 2000n }), once: { id: newOnce() } })
    expect((await a.ledger.submit({ intent: { body: drawn.body, signatures: [null] } }, { commandId: 'other', keys: [a.identity.publicKey], approved: txId(drawn.body) })).outcome).toBe('accepted')
    expect(await a.did('Button', 'onClick', ['here'], (_, t) => t.includes(words))).toBe(true)
    release()
    await a.sees(`Not done: ${words}`); await a.sees('The account does not hold that much')
    expect(await has(a)).toEqual([3000n, 2000n])
  }, 60_000)

  it('lets code in the tab do nothing but what the Guard allows', async () => {
    const { a, who, points, has } = await devices()
    await a.open(); await a.sees('50.00 points')
    const { body } = drawUp(await a.ledger.terms(), { ...pay({ from: who[0], to: who[1], resourceId: points.resourceId, amount: 100n }), once: { id: newOnce() } })
    const write = { updates: [{ topic: topic('account', who[0]), command: 'transition', input: transitionPayload({ intent: { body, signatures: [null] } }) }], operationId: 'theirs' }
    await expect(a.tab.submit({ ...write, approved: true })).rejects.toMatchObject({ code: 'LOG_OWNER_METHOD_REFUSED' })
    await expect(a.tab.submit(write)).rejects.toMatchObject({ code: 'LOG_OWNER_METHOD_REFUSED' })
    expect(await a.tab.extensions.call('app.did', ['tab', 1, { at: '/9', name: 'onClick', event: ['here'], drawn: 1, press: 1, read: ['place', []] }])).toBe(false)
    expect(await has(a)).toEqual([5000n, 0n])
  }, 60_000)

  it('runs flagship Account.lean over a real ledger: pays within allowance, lays RowTerms offers via Top-Layer sheet, and escalates forSigners asks', async () => {
    const accountText = await readFile(new URL('../../../formal/pay/out/Account.program', import.meta.url), 'utf8')
    const dir = await mkdtemp(join(tmpdir(), 'acct-'))
    let accountLean: AppModule
    try {
      const madeAcct = makeApp(accountText, 'Account')
      await writeFile(join(dir, 'account.mjs'), madeAcct.device)
      accountLean = await import(/* @vite-ignore */ join(dir, 'account.mjs')) as AppModule
    } finally { await rm(dir, { recursive: true }) }

    const ada = createLogIdentity(), bea = createLogIdentity(), who = [ada, bea].map(p => principalId(p.publicKey)) as [Uint8Array, Uint8Array]
    const host = new LogService({ identity: createLogIdentity(), store: new MemoryBytesStore() })
    const domains: DomainOptions[] = [{ domain: LEDGER_DOMAIN, topics: Object.keys(ledgerPageTopics()), factFuel: LEDGER_FACT_FUEL }]
    const genesis = await createLog(host, { creator: ada, finality: committeePolicy([ada.publicKeyHex], 1, { quietMs: 0, intervalMs: 0 }), initialAuthority: admitAs(bea.id, 'writer'), domains })
    const ledgerRef = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN }
    const usd = asset(ledgerRef, who[0], { name: 'USD', supply: 'fixed' })
    const gold = asset(ledgerRef, who[0], { name: 'GOLD', supply: 'fixed' })
    const escalatedBodies: IntentBody[] = []

    const app = await LogApplicationSession.open({ genesis, host, identity: ada, store: new MemoryBytesStore(), syncIntervalMs: 0, checkpoints: { trust: 'none', publishEvery: 0 } })
    await app.sync()
    const ledger = LedgerSession.on(app)
    await ledger.bind(await loadLedgerProgram(), genesisOf({ assets: [usd, gold], accounts: [{ owner: who[0], resourceId: usd.resourceId, amount: 5000n }] }))
    await app.sync()

    const { port1, port2 } = new MessageChannel()
    const served = await provedApp(bundled(accountLean), ofAccount(async () => ({
      currency: { name: 'USD', asset: usd.resourceId },
      quoteCurrency: { name: 'GOLD', asset: gold.resourceId },
      people: [{ key: who[0], name: 'Ada' }, { key: who[1], name: 'Bea' }],
      allowanceLimit: 2000n,
      escalate: async body => { escalatedBodies.push(body); return null },
    })))({ app, identity: ada })
    const stop = serveApp(app, port1 as unknown as LogOwnerPort, served)
    const tab = await connectLogApplication(port2 as unknown as LogOwnerPort)
    closing.push(() => app.close(), () => { stop(); served.close(); port1.close(); port2.close() })

    const places = new Map<string, Node>()
    let last: Shown | null = null, count = 0
    tab.extensions.subscribe(m => { last = m as Shown; for (const p of last.gone) places.delete(p); for (const [p, n] of Object.entries(last.changed)) places.set(p, n) })
    await tab.extensions.call('app.open', ['tab'])
    await expect.poll(() => [...places.values()].some(n => n.el === 'Tabs')).toBe(true)

    const did = (el: string, name: string, event: Event, which?: Which) => {
      const at = find(places, el, which)
      return tab.extensions.call('app.did', ['tab', ++count, { at, name, event, drawn: last!.drawn, press: count, read: readOf(places, at, event) }])
    }

    // 1. Switch to Offers tab, fill an offer, trigger Guard Top-Layer sheet, confirm -> lays real RowTerms row on the ledger!
    await did('Tabs', 'onChange', ['picks', 'offers'])
    await expect.poll(() => [...places.values()].filter(n => n.el === 'TextField').length).toBeGreaterThanOrEqual(3)
    await did('TextField', 'onChange', ['tells', ['text', '5']], n => n.is.says.some(([k, v]) => k === 'label' && v.startsWith('Sell')))
    await did('TextField', 'onChange', ['tells', ['text', '1']], n => n.is.says.some(([k, v]) => k === 'label' && v.startsWith('Minimum')))
    await did('TextField', 'onChange', ['tells', ['text', '7']], n => n.is.says.some(([k, v]) => k === 'label' && v === 'Days'))
    await expect.poll(() => [...places.values()].some(n => n.el === 'Button' && !n.is.off && textsOf(places, find(places, 'Button', x => x === n)).includes('Create offer'))).toBe(true)
    await did('Button', 'onClick', ['here'], (_, t) => t.includes('Create offer'))
    await expect.poll(() => last?.sheet?.sentence.title).toBe('Create offer')
    const sheet = last!.sheet!
    expect(await tab.extensions.call('app.confirm', ['tab', ++count, sheet.id, count, ['sheet', onSheet(sheet.sentence)]])).toBe(true)
    await expect.poll(async () => (await ledger.rows({ owner: who[0], asset: usd.resourceId })).size, { timeout: 15_000 }).toBe(1)
    expect((await ledger.balances(who[0])).get(toHex(usd.resourceId))).toBe(4500n)

    // 2. Switch to Allowance tab, trigger setAllowance Top-Layer sheet, confirm -> escalates to approval window with forSigners = [me]!
    await did('Tabs', 'onChange', ['picks', 'allowance'])
    await expect.poll(() => [...places.values()].some(n => n.el === 'TextField' && n.is.says.some(([k, v]) => k === 'label' && v.startsWith('New allowance')))).toBe(true)
    await did('TextField', 'onChange', ['tells', ['text', '15']], n => n.is.says.some(([k, v]) => k === 'label' && v.startsWith('New allowance')))
    await did('Button', 'onClick', ['here'], (_, t) => t.includes('Change account allowance'))
    await expect.poll(() => last?.sheet?.sentence.title).toBe('Change account allowance')
    const aSheet = last!.sheet!
    expect(await tab.extensions.call('app.confirm', ['tab', ++count, aSheet.id, count, ['sheet', onSheet(aSheet.sentence)]])).toBe(true)
    await expect.poll(() => escalatedBodies.length, { timeout: 10_000 }).toBe(1)
    expect(escalatedBodies[0]!.asks).toHaveLength(1)
    expect(escalatedBodies[0]!.asks[0]!.forSigners?.map(toHex)).toEqual([toHex(who[0])])
  }, 60_000)
})

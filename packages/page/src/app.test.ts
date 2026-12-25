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
import { makeApp, type AppModule, type Node } from '@chronolog-ledger/ui/app'
import { bundled, LiveApp, provedApp, type Known, type Shown } from '@chronolog-ledger/ui/device'
import { checker } from '@chronolog-ledger/ui/lean'
import { bindReleases, release, released } from '@chronolog-ledger/ui/release'
import { serveApp } from '@chronolog-ledger/ui/serve'
import { afterEach, beforeAll, describe, expect, it } from 'vitest'
import { ofLedger, type About } from './app.js'

// `ui take Pay` makes it: the terms as a proof checker read them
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
const person = (n: number, name: string, has: number, final = has) => ({ key: hex(n), id: hex(n), name, has, final })
const known = (has = 5000, others = [person(2, 'Bea', 700)]): Known => ({ me: hex(1), state: { me: person(1, 'Ada', has, 4000), others, currency: { name: 'points', logId: hex(3), domainId: 'ledger', asset: hex(4) } } })
type Places = ReadonlyMap<string, Node>
const find = (places: Places, is: string, by: (props: any) => boolean = () => true): string => { const at = [...places].find(([, n]) => n.is === is && by(n.props))?.[0]; if (at === undefined) throw new Error(`no ${is}: ${JSON.stringify([...places.values()].map(n => n.props))}`); return at }
const buttons = (places: Places) => [...places.values()].filter(n => n.is === 'button').map(n => n.props as { label: string; enabled: boolean })
/** What pays, if anything can be pressed that does. */
const offered = (places: Places) => buttons(places).filter(b => b.enabled && b.label.startsWith('Pay ') && b.label !== 'Pay someone').map(b => b.label)
const paying = (by: AppModule, typed: string, of = known()) => {
  const app = new LiveApp(by, of), did = (is: string, event: unknown, which?: (props: any) => boolean) => { const { drawn, places } = app.draw(); return app.did({ at: find(places, is, which), event, drawn }) }
  did('table', ['opened', hex(2)]); did('field', ['typed', typed])
  return { app, did, places: () => app.draw().places }
}
const PAY = 'Pay 12.50 points to Bea', says = (label: string) => (p: { label: string }) => p.label === label

describe('the app', () => {
  it('sends what the pressed button says, as the bytes that the kit makes of that payment', () => {
    // One that can be tried for two days, and one for good: then it says no time
    for (const once of [newOnce(2), key(255)]) for (const by of [lean, slow]) {
      const { body } = drawUp({ logId: key(3), domainId: 'ledger', author: key(1) }, { ...pay({ from: key(1), to: key(2), resourceId: key(4), amount: 1250n }), once: { id: once } })
      const { did, places } = paying(by, '12.5')
      expect(offered(places())).toEqual([PAY])
      const sent = did('button', 'pressed', says(PAY))!
      expect(sent.command).toEqual({ to: hex(2), much: 1250 })
      expect(toHex(sent.sign(once)!)).toBe(toHex(IntentBody.encode(body)))
    }
  }, 60_000)
  it('sends once, however often somebody presses, and says what became of it', () => {
    const { app, did } = paying(lean, '12.5'), { drawn, places } = app.draw(), twice = { at: find(places, 'button', says(PAY)), event: 'pressed', drawn }
    const { command } = app.did(twice)!
    for (const [why, title, text] of [[undefined, 'Sending', PAY], [null, 'Done', PAY], ['Too little', `Not done: ${PAY}`, 'Too little']] as const) {
      if (why !== undefined) app.answered(command, why)
      const now = app.draw().places
      expect([...now.values()].find(n => n.is === 'note')!.props).toMatchObject({ title, text })
      expect(offered(now)).toEqual([])
      expect(app.did(twice)?.command ?? null).toBeNull()
    }
    did('button', 'pressed', says('OK'))
    expect(buttons(app.draw().places).map(b => b.label)).toEqual(['Pay someone'])
  })
  it('offers nothing that there isn\'t enough for, and nothing to a name that two people have', () => {
    expect(offered(paying(lean, '50.01').places())).toEqual([])
    expect(offered(paying(lean, '0').places())).toEqual([])
    expect(offered(paying(lean, '12.5', known(5000, [person(2, 'Bea', 0), person(5, 'Bea', 0)])).places())).toEqual([])
  })
  it('reads and writes amounts of any size, with either way to compute them', () => {
    for (const by of [lean, slow]) {
      const rich = known('123456789012345678901' as never)
      for (const [typed, words] of [['12', '12.00'], ['12.5', '12.50'], ['0.07', '0.07'], ['1234567890123456789.01', '1234567890123456789.01']] as const) expect(offered(paying(by, typed, rich).places())).toEqual([`Pay ${words} points to Bea`])
      for (const typed of ['', '.5', '12.', '12.505', '1x', '-1', '1,5', ' 1', '٣']) expect(offered(paying(by, typed, rich).places())).toEqual([])
    }
  }, 60_000)
  it('draws a hundred people', () => {
    const app = new LiveApp(lean, known(5000, Array.from({ length: 100 }, (_, i) => person(i + 2, `Person ${i}`, i)))), { places } = app.draw()
    expect((places.get(find(places, 'table'))!.props as { rows: { cells: string[] }[] }).rows.at(-1)!.cells).toEqual(['Person 99', '0.99 points'])
  })
  it('isn\'t made of a program in which a type of Lean\'s own has another form, or of something that isn\'t in it', () => {
    const lines = text.split('\n'), rows = lines.map(l => (l ? JSON.parse(l) : {})), name = rows.find(r => r.str?.pre === 0 && r.str.str === 'Decidable').in
    const first = rows.find(r => r.type?.name === name).type.ctors[0], at = rows.findIndex(r => r.ctor?.name === first)
    lines[at] = JSON.stringify({ ctor: { ...rows[at].ctor, numFields: 1 } })
    expect(() => makeApp(lines.join('\n'), 'Pay')).toThrow('Decidable has another form')
    expect(() => makeApp(text, 'Nothing')).toThrow('Nothing.rules')
  })
  it('does nothing for a press on what means something else by now', () => {
    for (const then of [known(1000), known(5000, [person(2, 'Bo', 0)]), known(5000, [person(5, 'Bea', 0)])]) {
      const { app } = paying(lean, '12.5'), { drawn, places } = app.draw(), at = find(places, 'button', says(PAY))
      app.told(then)
      expect(app.did({ at, event: 'pressed', drawn })).toBeNull()
    }
  })
})

const made = async (name: string) => new Uint8Array(await readFile(new URL(`../../../formal/pay/out/${name}`, import.meta.url)))
/** Two people with a device each, on a ledger where Ada has 50 points. `onLog`: the app comes from the log, which took it with its proof. It runs in the Worker's place, and a tab reaches it as in a browser. */
async function devices(onLog = false) {
  const ada = createLogIdentity(), bea = createLogIdentity(), host = new LogService({ identity: createLogIdentity(), store: new MemoryBytesStore() })
  const domain = (domain: string, topics: string[], isDefaultDomain: boolean): DomainOptions => ({ domain, topics, isDefaultDomain, ...(isDefaultDomain ? {} : { factFuel: LEDGER_FACT_FUEL }) })
  const genesis = await createLog(host, { creator: ada, finality: committeePolicy([ada.publicKeyHex], 1, { quietMs: 0, intervalMs: 0 }), initialAuthority: admitAs(bea.id, 'writer'),
    domains: [domain('app', ['notes', 'releases'], true), domain(LEDGER_DOMAIN, Object.keys(ledgerPageTopics()), false)] })
  const who = [ada, bea].map(i => principalId(i.publicKey)) as [Uint8Array, Uint8Array], ref = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN }
  const points = asset(ref, who[0], { name: 'points', supply: 'fixed' }), about: About = { currency: { name: 'points', asset: points.resourceId }, people: [{ key: who[0], name: 'Ada' }, { key: who[1], name: 'Bea' }] }
  let held: Promise<void> = Promise.resolve()
  /** Until the answer is called, no app is told what the ledger says. */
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
      drawn = s.drawn; texts.push(JSON.stringify([...places.values()].map(n => n.props)))
    })
    const did = (is: string, event: unknown, which?: (props: any) => boolean) => tab.extensions.call('app.did', ['tab', ++count, { at: find(places, is, which), event, drawn }])
    const sees = (what: string) => expect.poll(() => texts.at(-1), { timeout: 20_000 }).toContain(what)
    return { app, tab, ledger: LedgerSession.on(app), texts, places, identity, did, sees, open: () => tab.extensions.call('app.open', ['tab']),
      async goPay(typed: string, words: string) { await did('table', ['opened', toHex(who[1])]); await sees('How much?'); await did('field', ['typed', typed]); await sees(words) } }
  }
  const a = await open(ada), b = await open(bea)
  await a.ledger.bind(await loadLedgerProgram(), genesisOf({ assets: [points], accounts: [{ owner: who[0], resourceId: points.resourceId, amount: 5000n }] }))
  if (onLog) { await bindReleases(a.app, 'releases', await checker(), await made('Pay.spec.json')); await release(a.app, 'releases', '1'.repeat(32), await made('Pay.release')) }
  await a.app.sync(); await b.app.sync()
  const has = async (on: typeof a) => Promise.all(who.map(async w => (await on.ledger.balances(w)).get(toHex(points.resourceId)) ?? 0n))
  return { a, b, who, points, has, hold, sync: async () => { for (const x of [a, b, a]) await x.app.sync() } }
}

describe('on a ledger', () => {
  it('pays what the pressed button said, once, and shows what became of it', async () => {
    const { a, b, has, sync } = await devices(true)
    await a.open(); await b.open(); await a.sees('50.00 points')
    await a.goPay('12.5', PAY)
    // Twice, as fast as anybody can
    const first = a.did('button', 'pressed', says(PAY)), second = a.did('button', 'pressed', says(PAY))
    expect([await first, await second]).toEqual([true, false])
    await a.sees('"title":"Done"')
    expect(a.texts.some(t => t.includes('"title":"Sending"'))).toBe(true)
    expect(await has(a)).toEqual([3750n, 1250n])
    await sync()
    expect(await has(b)).toEqual([3750n, 1250n])
    await b.sees('12.50 points')
    // The same again is another payment, once they went on
    await a.did('button', 'pressed', says('OK')); await a.sees('Pay someone'); await a.goPay('12.5', PAY)
    await a.did('button', 'pressed', says(PAY)); await a.sees('"title":"Done"')
    expect(await has(a)).toEqual([2500n, 2500n])
  }, 60_000)
  it('says so if the ledger refuses it, and nothing changes then', async () => {
    const { a, who, points, has, hold } = await devices(), words = 'Pay 40.00 points to Bea'
    await a.open(); await a.sees('50.00 points'); await a.goPay('40', words)
    // Something else on this device takes 20, before the app is told
    const release = hold(), drawn = drawUp(await a.ledger.terms(), { ...pay({ from: who[0], to: who[1], resourceId: points.resourceId, amount: 2000n }), once: { id: newOnce() } })
    expect((await a.ledger.submit({ intent: { body: drawn.body, signatures: [null] } }, { commandId: 'other', keys: [a.identity.publicKey], approved: txId(drawn.body) })).outcome).toBe('accepted')
    expect(await a.did('button', 'pressed', says(words))).toBe(true)
    release()
    await a.sees(`Not done: ${words}`); await a.sees('The account does not hold that much')
    expect(await has(a)).toEqual([3000n, 2000n])
  }, 60_000)
  it('lets code in the tab do nothing but what the app shows', async () => {
    const { a, who, points, has } = await devices()
    await a.open(); await a.sees('50.00 points')
    const { body } = drawUp(await a.ledger.terms(), { ...pay({ from: who[0], to: who[1], resourceId: points.resourceId, amount: 100n }), once: { id: newOnce() } })
    const write = { updates: [{ topic: topic('account', who[0]), command: 'transition', input: transitionPayload({ intent: { body, signatures: [null] } }) }], operationId: 'theirs' }
    await expect(a.tab.submit({ ...write, approved: true })).rejects.toMatchObject({ code: 'LOG_OWNER_METHOD_REFUSED' })
    await expect(a.tab.submit(write)).rejects.toMatchObject({ code: 'LOG_OWNER_METHOD_REFUSED' })
    // Somewhere that there is nothing
    expect(await a.tab.extensions.call('app.did', ['tab', 1, { at: '/9', event: 'pressed', drawn: 1 }])).toBe(false)
    expect(await has(a)).toEqual([5000n, 0n])
  }, 60_000)
})

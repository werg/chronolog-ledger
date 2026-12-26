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
import { makeApp, type AppModule, type Event, type Inside, type Node } from '@chronolog-ledger/ui/app'
import { bundled, LiveApp, provedApp, type Known, type Shown } from '@chronolog-ledger/ui/device'
import { checker } from '@chronolog-ledger/ui/lean'
import { bindReleases, release, released } from '@chronolog-ledger/ui/release'
import { serveApp } from '@chronolog-ledger/ui/serve'
import { afterEach, beforeAll, describe, expect, it } from 'vitest'
import { ofLedger, type About } from './app.js'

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

type Places = ReadonlyMap<string, Node>
const textsOf = (places: Places, at: string): string[] => {
  const node = places.get(at)
  if (!node) return []
  const out = node.is.says.map(([, t]) => t)
  const walk = (xs: readonly Inside[]) => {
    for (const x of xs) {
      if (typeof x === 'string') out.push(...textsOf(places, x))
      else if ('text' in x) out.push(x.text)
      else walk(x.inside)
    }
  }
  walk(node.inside)
  if (node.sending) out.push(node.sending.sentence.title)
  return out
}
const find = (places: Places, el: string, by: (n: Node, txt: string[]) => boolean = () => true): string => {
  const at = [...places].find(([p, n]) => n.el === el && by(n, textsOf(places, p)))?.[0]
  if (at === undefined) throw new Error(`no ${el}`)
  return at
}
const offered = (places: Places) => [...places.values()].filter(n => n.el === 'Button' && !n.is.off && n.sending !== undefined).map(n => n.sending!.sentence.title)
const PAY = 'Pay 12.50 points to Bea (directory)'

const paying = (by: AppModule, typed: string, of = known()) => {
  const app = new LiveApp(by, of)
  const did = (el: string, name: string, event: Event, which?: (n: Node, txt: string[]) => boolean, seen?: string[]) => {
    const { drawn, places } = app.draw(), at = find(places, el, which)
    return app.did({ at, name, event, drawn, seen: seen ?? textsOf(places, at) })
  }
  did('Button', 'onClick', ['here'], (_, t) => t.includes('Bea'))
  did('TextField', 'onChange', ['tells', ['text', typed]])
  return { app, did, places: () => app.draw().places }
}

describe('the app', () => {
  it('sends what the Guard fills on the button (with name provenance), as the exact bytes the kit makes', () => {
    for (const once of [newOnce(2), key(255)]) for (const by of [lean, slow]) {
      const { body } = drawUp({ logId: key(3), domainId: 'ledger', author: key(1) }, { ...pay({ from: key(1), to: key(2), resourceId: key(4), amount: 1250n }), once: { id: once } })
      const { did, places } = paying(by, '12.5')
      expect(offered(places())).toEqual([PAY])
      const sent = did('Button', 'onClick', ['here'], n => n.sending?.sentence.title === PAY, [PAY])!
      expect(sent.kind).toBe('send')
      if (sent.kind === 'send') {
        expect(sent.command).toEqual({ to: hex(2), much: 1250 })
        expect(toHex(sent.sign(once)!)).toBe(toHex(IntentBody.encode(body)))
      }
    }
  }, 60_000)

  it('sends once, however often somebody presses, and says what became of it', () => {
    const { app, did } = paying(lean, '12.5'), { drawn, places } = app.draw(), at = find(places, 'Button', n => n.sending?.sentence.title === PAY)
    const twice = { at, name: 'onClick', event: ['here'] as Event, drawn, seen: [PAY] }
    const first = app.did(twice)!
    expect(first.kind).toBe('send')
    if (first.kind !== 'send') return
    for (const [why, title] of [[undefined, 'Sending'], [null, 'Done'], ['Too little', `Not done: ${PAY}`]] as const) {
      if (why !== undefined) app.answered(first.command, why)
      const now = app.draw().places
      expect([...now.keys()].some(p => now.get(p)!.el === 'AlertTitle' && textsOf(now, p).includes(title))).toBe(true)
      expect(offered(now)).toEqual([])
      expect(app.did(twice)).toBeNull()
    }
    did('Button', 'onClick', ['here'], (_, t) => t.includes('OK'))
    expect([...app.draw().places.keys()].some(p => textsOf(app.draw().places, p).includes('Pay someone'))).toBe(true)
  })

  it('offers nothing when balance is insufficient or two people share name+provenance, and distinguishes self-declared names', () => {
    expect(offered(paying(lean, '50.01').places())).toEqual([])
    expect(offered(paying(lean, '0').places())).toEqual([])
    expect(offered(paying(lean, '12.5', known(5000, [person(2, 'Bea', 0), person(5, 'Bea', 0)])).places())).toEqual([])
    // Self-declared Bea is distinct from directory Bea and clearly labelled with provenance
    expect(offered(paying(lean, '12.5', known(5000, [person(2, 'Bea', 0, 0, ['selfDeclared', '0202'])])).places())).toEqual(['Pay 12.50 points to Bea (self-declared 0202)'])
  })

  it('reads and writes amounts of any size, with either way to compute them', () => {
    for (const by of [lean, slow]) {
      const rich = known('123456789012345678901' as never)
      for (const [typed, words] of [['12', '12.00'], ['12.5', '12.50'], ['0.07', '0.07'], ['1234567890123456789.01', '1234567890123456789.01']] as const) {
        expect(offered(paying(by, typed, rich).places())).toEqual([`Pay ${words} points to Bea (directory)`])
      }
      for (const typed of ['', '.5', '12.', '12.505', '1x', '-1', '1,5', ' 1', '٣']) expect(offered(paying(by, typed, rich).places())).toEqual([])
    }
  }, 60_000)

  it('does nothing for a press on what means something else by now', () => {
    for (const then of [known(1000), known(5000, [person(2, 'Bo', 0)]), known(5000, [person(5, 'Bea', 0)])]) {
      const { app } = paying(lean, '12.5'), { drawn, places } = app.draw(), at = find(places, 'Button', n => n.sending?.sentence.title === PAY)
      app.told(then)
      expect(app.did({ at, name: 'onClick', event: ['here'], drawn, seen: [PAY] })).toBeNull()
    }
  })
})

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
    const did = (el: string, name: string, event: Event, which?: (n: Node, txt: string[]) => boolean, seen?: string[]) => {
      const at = find(places, el, which)
      return tab.extensions.call('app.did', ['tab', ++count, { at, name, event, drawn, seen: seen ?? textsOf(places, at) }])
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
    const first = a.did('Button', 'onClick', ['here'], n => n.sending?.sentence.title === PAY, [PAY])
    const second = a.did('Button', 'onClick', ['here'], n => n.sending?.sentence.title === PAY, [PAY])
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
    expect(await a.did('Button', 'onClick', ['here'], n => n.sending?.sentence.title === words, [words])).toBe(true)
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
    expect(await a.tab.extensions.call('app.did', ['tab', 1, { at: '/9', name: 'onClick', event: ['here'], drawn: 1, seen: [] }])).toBe(false)
    expect(await has(a)).toEqual([5000n, 0n])
  }, 60_000)
})

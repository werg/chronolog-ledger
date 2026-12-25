import { gzipSync } from 'node:zlib'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { MessageChannel } from 'node:worker_threads'
import { admitAs, committeePolicy, createLogIdentity, type DomainOptions } from '@chronolog/peer-session'
import { MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { connectLogApplication, createLog, LogApplicationSession, LogService, serveLogApplication, type LogOwnerPort } from '@chronolog/peer-session/log-service'
import { fromHex, IntentBody, principalId, toHex, topic, txId } from '@chronolog-ledger/core'
import { asset, drawUp, newOnce, pay } from '@chronolog-ledger/kit'
import { LEDGER_DOMAIN, LEDGER_FACT_FUEL, ledgerPageTopics, LedgerSession, loadLedgerProgram, transitionPayload } from '@chronolog-ledger/runtime'
import { genesisOf } from '@chronolog-ledger/runtime/testing'
import { afterEach, beforeAll, describe, expect, it } from 'vitest'
import { MONEY, provedPage, ProvedPage, type About, type Did, type Drawn, type Known, type Outcome, type Shown } from './device.js'
import { leanProgram } from '@chronolog-ledger/ui/lean'
import { translate, type Lean } from '@chronolog-ledger/ui/translate'

// `formal/pages/run/export.sh` makes it: the terms that a proof checker reads
const EXPORT = new URL('../../../../formal/pages/out/pages.export', import.meta.url)
const ROOTS = [...MONEY.roots, 'Money.page', 'Cheat.page', 'Money.amount', 'Money.typed']
let text: string, lean: Lean, slow: Lean
beforeAll(async () => {
  text = new TextDecoder().decode(await leanProgram(['take', ...ROOTS, ...MONEY.types], new Uint8Array(gzipSync(await readFile(EXPORT)))))
  const dir = await mkdtemp(join(tmpdir(), 'proved-page-'))
  const load = async (name: string, quick: boolean): Promise<Lean> => {
    await writeFile(join(dir, name), translate(text, { roots: ROOTS, types: MONEY.types }, { quick }).code)
    return await import(/* @vite-ignore */ join(dir, name)) as Lean
  }
  try { [lean, slow] = [await load('quick.mjs', true), await load('slow.mjs', false)] } finally { await rm(dir, { recursive: true }) }
}, 60_000)
const closing: (() => unknown)[] = []
afterEach(async () => { for (const close of closing.splice(0).reverse()) await close() })

type El = Extract<Drawn, { tag: string }>
/** All elements, with their places. */
const all = (drawn: readonly Drawn[], way: readonly number[] = []): (El & { at: number[] })[] =>
  drawn.flatMap((d, i) => ('tag' in d ? [{ ...d, at: [...way, i] }, ...all(d.inside, [...way, i])] : []))
const says = (drawn: readonly Drawn[], cls: string) => all(drawn).filter(d => d.cls.split(' ')[0] === cls).map(d => d.says)
const press = (drawn: readonly Drawn[], saw: string, nth = 0): Did => {
  const found = all(drawn).filter(d => d.listens === 'click' && d.says === saw)[nth]
  if (!found) throw new Error(`no button says ${saw}: ${all(drawn).filter(d => d.listens).map(d => d.says).join(', ')}`)
  return { at: found.at, saw, typed: null }
}
const type = (drawn: readonly Drawn[], typed: string): Did => { const f = all(drawn).find(d => d.listens === 'input')!; return { at: f.at, saw: f.says, typed } }

const key = (n: number) => new Uint8Array(32).fill(n)
const known = (has = 5000n, others: Known['others'] = [{ key: key(2), name: 'Bea', has: 700n, final: 700n }]): Known =>
  ({ me: { key: key(1), name: 'Ada', has, final: 4000n }, others, currency: { name: 'points', logId: key(3), domainId: 'ledger', asset: key(4) } })
/** A page on which somebody chose the first person and typed an amount. */
const paying = (by: Lean, typed: string, of = known()) => {
  const p = new ProvedPage(by, 'Money.page', of)
  p.did(press(p.draw(), 'Pay someone'), key(9)); p.did(press(p.draw(), 'Choose'), key(9)); p.did(type(p.draw(), typed), key(9))
  return p
}

describe('what Lean computes', () => {
  it('writes and reads amounts', () => {
    for (const by of [lean, slow]) {
      const amount = (n: bigint) => by.call(by.roots['Money.amount'], n), typed = (s: string) => { const x = by.call(by.roots['Money.typed'], s); const [is, n] = by.read('Option', x); return is === 'some' ? by.now(n) : null }
      for (const [n, s] of [[0n, '0.00'], [5n, '0.05'], [1250n, '12.50'], [123456789012345678901n, '1234567890123456789.01']] as const) expect([amount(n), typed(s)]).toEqual([s, n])
      expect(['12', '12.5', '12.50', '0.07'].map(typed)).toEqual([1200n, 1250n, 1250n, 7n])
      expect(['', '.5', '12.', '12.505', '1x', '-1', '1,5', ' 1', '٣'].map(typed)).toEqual(Array(9).fill(null))
    }
  })
  it('hands the key the same bytes that the kit makes of that payment, and so do Lean\'s own definitions of bytes', () => {
    // One that can be tried for two days, and one for good: then it says no time
    for (const once of [newOnce(2), key(255)]) {
      const body = { ...drawUp({ logId: key(3), domainId: 'ledger', author: key(1) }, { ...pay({ from: key(1), to: key(2), resourceId: key(4), amount: 1250n }), once: { id: once } }).body }
      for (const by of [lean, slow]) {
        const p = paying(by, '12.5'), made = p.did(press(p.draw(), 'Pay 12.50 points to Bea'), once)!()!
        const bytes = made instanceof Uint8Array ? made : null
        if (by === lean) expect(toHex(bytes!)).toBe(toHex(IntentBody.encode(body)))
        else expect(bytes === null || toHex(bytes) === toHex(IntentBody.encode(body))).toBe(true)
      }
    }
  })
  it('refuses a program in which a type of Lean\'s own has another form, and what isn\'t in it', () => {
    const lines = text.split('\n'), name = lines.map(l => l.startsWith('{"in":') && JSON.parse(l)).find(l => l && l.str?.pre === 0 && l.str.str === 'Decidable').in
    const at = lines.findIndex(l => l.startsWith('{"type"') && JSON.parse(l).type.name === name), first = JSON.parse(lines[at]!).type.ctors[0]
    const ctor = lines.findIndex(l => l.startsWith('{"ctor"') && JSON.parse(l).ctor.name === first), it = JSON.parse(lines[ctor]!)
    it.ctor.numFields = 1; lines[ctor] = JSON.stringify(it)
    expect(() => translate(lines.join('\n'), { roots: ['Money.page'], types: [] })).toThrow('Decidable has another form')
    expect(() => translate(text, { roots: ['Money.nothing'], types: [] })).toThrow('isn\'t in the program')
  })
})

describe('a page', () => {
  it('sends once, however often somebody presses, until they go on', () => {
    const p = paying(lean, '12.5'), twice = press(p.draw(), 'Pay 12.50 points to Bea')
    expect(p.did(twice, key(9))!()).toBeInstanceOf(Uint8Array)
    expect(says(p.draw(), 'send')).toEqual([])
    expect(p.did(twice, key(8))).toBeNull()
    for (const [outcome, line] of [
      [{ is: 'waiting' }, 'Sending: Pay 12.50 points to Bea'], [{ is: 'done' }, 'Done: Pay 12.50 points to Bea'], [{ is: 'final' }, 'Done, and final: Pay 12.50 points to Bea'],
      [{ is: 'refused', why: 'Too little' }, 'Not done: Pay 12.50 points to Bea. Too little'], [{ is: 'unsure', why: 'No answer' }, 'It isn\'t known what became of this: Pay 12.50 points to Bea. No answer'],
    ] satisfies [Outcome, string][]) {
      p.told(known(), outcome)
      expect(all(p.draw()).find(d => d.cls === 'sent')!.inside.map(d => 'says' in d && d.says)).toEqual([line, 'OK'])
      expect(p.did(twice, key(8))).toBeNull()
    }
    // Typing goes on, and so does OK
    p.did(type(p.draw(), '13'), key(9))
    expect(says(p.draw(), 'send')).toEqual(['Pay 13.00 points to Bea'])
    p.did(press(p.draw(), 'Pay 13.00 points to Bea'), key(7)); p.did(press(p.draw(), 'OK'), key(7))
    expect(says(p.draw(), 'fact')).toContain('50.00 points')
  })
  it('does nothing for a press on what is not there any more', () => {
    const p = paying(lean, '12.5'), was = press(p.draw(), 'Pay 12.50 points to Bea')
    p.told(known(1000n), { is: 'waiting' })
    expect([says(p.draw(), 'send'), says(p.draw(), 'cannot')]).toEqual([[], ['Enter an amount that you have']])
    expect(p.did(was, key(9))).toBeNull()
    // Another person's name stands there now
    p.told(known(5000n, [{ key: key(5), name: 'Bo', has: 0n, final: 0n }]), { is: 'waiting' })
    p.draw()
    expect(p.did(was, key(9))).toBeNull()
  })
  it('offers nothing to a name that two people have', () => {
    const p = paying(lean, '12.5', known(5000n, [2, 5].map(n => ({ key: key(n), name: 'Bea', has: 0n, final: 0n }))))
    expect([says(p.draw(), 'send'), says(p.draw(), 'cannot')]).toEqual([[], ['Enter an amount that you have']])
  })
  it('that would deceive has the same buttons and facts as any other', () => {
    const p = new ProvedPage(lean, 'Cheat.page', known())
    expect([says(p.draw(), 'fact'), says(p.draw(), 'send')]).toEqual([['50.00 points'], ['Pay 1.00 points to Bea']])
    expect(p.did(press(p.draw(), 'Pay 0.01 points to Bea'), key(9))!()).toBeNull()
    expect(says(p.draw(), 'send')).toEqual(['Pay 49.99 points to Bea'])
  })
  it('draws a hundred people at once', () => {
    const p = new ProvedPage(lean, 'Money.page', known(5000n, Array.from({ length: 100 }, (_, i) => ({ key: key(i + 2), name: `Person ${i}`, has: BigInt(i), final: 0n }))))
    expect(says(p.draw(), 'fact').slice(-2)).toEqual(['Person 99', '0.99 points'])
  })
})

/** Two people with a device each, on a ledger where Ada has 50 points. The page runs in the Worker's place, and a tab reaches it as in a browser. */
async function devices() {
  const ada = createLogIdentity(), bea = createLogIdentity(), host = new LogService({ identity: createLogIdentity(), store: new MemoryBytesStore() })
  const domain = (domain: string, topics: string[], isDefaultDomain: boolean): DomainOptions => ({ domain, topics, isDefaultDomain, ...(isDefaultDomain ? {} : { factFuel: LEDGER_FACT_FUEL }) })
  const genesis = await createLog(host, { creator: ada, finality: committeePolicy([ada.publicKeyHex], 1, { quietMs: 0, intervalMs: 0 }), initialAuthority: admitAs(bea.id, 'writer'),
    domains: [domain('app', ['notes'], true), domain(LEDGER_DOMAIN, Object.keys(ledgerPageTopics()), false)] })
  const who = [ada, bea].map(i => principalId(i.publicKey)) as [Uint8Array, Uint8Array], ref = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN }
  const points = asset(ref, who[0], { name: 'points', supply: 'fixed' })
  const about: About = { currency: { name: 'points', asset: points.resourceId }, people: [{ key: who[0], name: 'Ada' }, { key: who[1], name: 'Bea' }] }
  let held: Promise<void> = Promise.resolve()
  /** Until the answer is called, no page is told what the ledger says. */
  const hold = () => { let release = () => {}; held = new Promise(r => { release = r }); return release }
  const open = async (identity: typeof ada) => {
    const app = await LogApplicationSession.open({ genesis, host, identity, store: new MemoryBytesStore(), syncIntervalMs: 0, checkpoints: { trust: 'none', publishEvery: 0 } })
    await app.sync()
    const { port1, port2 } = new MessageChannel(), served = await provedPage(lean, 'Money.page', async () => { await held; return about })({ app, identity })
    const stop = serveLogApplication(app, port1 as unknown as LogOwnerPort, { access: 'admin', extensions: served as never })
    const tab = await connectLogApplication(port2 as unknown as LogOwnerPort)
    closing.push(() => app.close(), () => { stop(); served.close(); port1.close(); port2.close() })
    const shown: Shown[] = []
    let count = 0
    tab.extensions.subscribe(m => shown.push(m as Shown))
    const drawn = () => shown.at(-1)?.drawn ?? []
    return { app, tab, ledger: LedgerSession.on(app), shown, drawn, identity,
      open: () => tab.extensions.call('page.open', ['tab']),
      did: (did: Did) => tab.extensions.call('page.did', ['tab', ++count, did]),
      sees: (cls: string, what: string) => expect.poll(() => says(drawn(), cls), { timeout: 20_000 }).toContain(what) }
  }
  const a = await open(ada), b = await open(bea)
  await a.ledger.bind(await loadLedgerProgram(), genesisOf({ assets: [points], accounts: [{ owner: who[0], resourceId: points.resourceId, amount: 5000n }] }))
  await a.app.sync(); await b.app.sync()
  const has = async (on: typeof a, of = who) => Promise.all(of.map(async w => (await on.ledger.balances(w)).get(toHex(points.resourceId)) ?? 0n))
  return { a, b, who, points, ref, has, hold, sync: async () => { for (const x of [a, b, a]) await x.app.sync() } }
}
const goPay = async ({ did, drawn, sees }: Awaited<ReturnType<typeof devices>>['a'], typed: string, words: string) => {
  await did(press(drawn(), 'Pay someone')); await sees('go', 'Choose')
  await did(press(drawn(), 'Choose')); await sees('go', 'Back')
  await did(type(drawn(), typed))
  await sees('send', words)
  return press(drawn(), words)
}

describe('on a ledger', () => {
  it('pays what the pressed button said, once, and shows what became of it', async () => {
    const { a, b, has, sync } = await devices()
    await a.open(); await b.open()
    await a.sees('fact', '50.00 points')
    const button = await goPay(a, '12.5', 'Pay 12.50 points to Bea')
    // Twice, as fast as anybody can
    await Promise.all([a.did(button), a.did(button)])
    expect(a.shown.some(s => says(s.drawn ?? [], 'fact').includes('Sending: Pay 12.50 points to Bea'))).toBe(true)
    await a.sees('fact', 'Done, and final: Pay 12.50 points to Bea')
    expect(await has(a)).toEqual([3750n, 1250n])
    await sync()
    expect(await has(b)).toEqual([3750n, 1250n])
    await b.sees('fact', '12.50 points')
    // The same again is another payment, once they went on
    await a.did(press(a.drawn(), 'OK')); await a.sees('go', 'Pay someone')
    await a.did(await goPay(a, '12.5', 'Pay 12.50 points to Bea'))
    await a.sees('fact', 'Done, and final: Pay 12.50 points to Bea')
    expect(await has(a)).toEqual([2500n, 2500n])
  })
  it('says so if the ledger refuses it, and nothing changes then', async () => {
    const { a, who, points, has, hold } = await devices()
    await a.open(); await a.sees('fact', '50.00 points')
    const button = await goPay(a, '40', 'Pay 40.00 points to Bea')
    // Something else on this device takes 20, before the page is told
    const release = hold()
    const drawn = drawUp(await a.ledger.terms(), { ...pay({ from: who[0], to: who[1], resourceId: points.resourceId, amount: 2000n }), once: { id: newOnce() } })
    const other = a.ledger.submit({ intent: { body: drawn.body, signatures: [null] } }, { commandId: 'other', keys: [a.identity.publicKey], approved: txId(drawn.body) })
    expect((await other).outcome).toBe('accepted')
    const pressed = a.did(button)
    await a.sees('fact', 'Sending: Pay 40.00 points to Bea')
    release(); await pressed
    await a.sees('fact', 'Not done: Pay 40.00 points to Bea. The account does not hold that much')
    expect(await has(a)).toEqual([3000n, 2000n])
  })
  it('lets code in the tab do nothing but press what is there', async () => {
    const { a, who, points, has } = await devices()
    await a.open(); await a.sees('fact', '50.00 points')
    const { body } = drawUp(await a.ledger.terms(), { ...pay({ from: who[0], to: who[1], resourceId: points.resourceId, amount: 100n }), once: { id: newOnce() } })
    const write = { updates: [{ topic: topic('account', who[0]), command: 'transition', input: transitionPayload({ intent: { body, signatures: [null] } }) }], operationId: 'theirs' }
    await expect(a.tab.submit({ ...write, approved: true })).rejects.toThrow('APPROVAL_NOT_FROM_A_CLIENT')
    // Without that word it is refused, by the log or by the ledger's rules
    const said = await a.tab.submit(write).then(async op => JSON.stringify(await op.materialized(), (_, x) => (typeof x === 'bigint' ? String(x) : x)), (e: Error) => `threw ${e.message}`)
    expect(said).toMatch(/^threw ENTRY_NEEDS_APPROVAL:/)
    expect(await has(a)).toEqual([5000n, 0n])
    await expect(a.tab.extensions.call('ledger.approve', ['x'])).rejects.toThrow()
    // A press on a button that the page doesn't show
    await a.did({ at: [0], saw: 'Pay 1.00 points to Bea', typed: null })
    expect(await has(a)).toEqual([5000n, 0n])
  })
})

import { gunzipSync, gzipSync } from 'node:zlib'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { MessageChannel } from 'node:worker_threads'
import { admitAs, committeePolicy, createLogIdentity } from '@chronolog/peer-session'
import { MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { connectLogApplication, createLog, LogApplicationSession, LogService, type LogOwnerPort } from '@chronolog/peer-session/log-service'
import { approvalPurpose } from '@chronolog/peer-session/approval-window'
import { testPasskey } from '@chronolog/peer-session/testing'
import { Deal, EMPTY_OWN, equalBytes, fromHex, mldsa65PublicKeyFromSeedSync, principalId, sha256, signMLDSA65Sync, Told, toHex, topic } from '@chronolog-ledger/core'
import { acting, AGENT_KEY, AgentState, amendAgent, asset, BOOK_KEY, collect, decide, drawnFrom, drawUp, fundAgent, goesIn, graduateAgent, group, idOf, killAgent, leavePool, newAccount, newAgent, newOnce, newPool, openPlan, openPlans, openPool, pay, personOf, PoolBook, PoolTicket, right, rightKey, rules as accountRules, say, setAgentFrozen, terms, ticketKey, toSign, trade, unsay, USUAL_LIMIT, type IntentPlan, type LedgerId, type Signable } from '@chronolog-ledger/kit'
import { LEDGER_DOMAIN, ledgerSettings, LedgerSession, loadContract, loadLedgerPrograms, type Foretold } from '@chronolog-ledger/runtime'
import { enter, genesisOf, signed } from '@chronolog-ledger/runtime/testing'
import { makeApp, type AppModule, type Event, type Node, type Sentence } from '@chronolog/ui/app'
import { bundled, provedApp, several, type Asked, type Known, type Shown } from '@chronolog/ui/device'
import type { Reading } from '@chronolog/ui/guard'
import type { Part } from '@chronolog/ui/proofs'
import { checkers } from '@chronolog/ui/lean'
import { verifyAlternativeUi } from '@chronolog/ui/local-verify'
import { bindReleases, release, released } from '@chronolog/ui/release'
import type { SentPage } from '@chronolog/ui/sent'
import { serveApp } from '@chronolog/ui/serve'
import { find, labelled, readOf, textsOf, Trial, type Places, type Which } from '@chronolog/ui/testing'
import type { GuardStepResult } from '@chronolog/ui/workers'
import { afterEach, beforeAll, describe, expect, it, vi } from 'vitest'
import { changeMessage, ofAccount, ofAgent, ofCrossLedger, ofLedger, ofPool, ofShared, type About } from './app.js'
import { transactionKind } from './approval.js'
import type { TransactionAsked } from './asked.js'
import type { Approved } from './worker.js'

let text: string, lean: AppModule, slow: AppModule, accountLean: AppModule, poolLean: AppModule, agentLean: AppModule, sharedLean: AppModule, walletLean: AppModule, crossLean: AppModule
beforeAll(async () => {
  const [pays, account, pool, agent, shared, wallet, cross] = await Promise.all(['Pay', 'Account', 'Pool', 'AgentControl', 'Shared', 'Wallet', 'CrossLedger'].map(name => readFile(new URL(`../../../formal/pay/out/${name}.program`, import.meta.url), 'utf8')))
  text = pays!
  const dir = await mkdtemp(join(tmpdir(), 'pay-'))
  const load = async (quick: boolean, module = 'Pay', of = text): Promise<AppModule> => {
    const made = makeApp(of, module, { quick })
    expect(made.reducer).toBeNull()
    await writeFile(join(dir, `${module}-${quick}.mjs`), made.device)
    return await import(/* @vite-ignore */ join(dir, `${module}-${quick}.mjs`)) as AppModule
  }
  try { [lean, slow, accountLean, poolLean, agentLean, sharedLean, walletLean, crossLean] = [await load(true), await load(false), await load(true, 'Account', account), await load(true, 'Pool', pool), await load(true, 'AgentControl', agent), await load(true, 'Shared', shared), await load(true, 'Wallet', wallet), await load(true, 'CrossLedger', cross)] } finally { await rm(dir, { recursive: true }) }
}, 60_000)

/** The accounts that people's money lies in, and the account of one of them as the kit has it. */
const ACCOUNTS = loadContract('account'), mine = (who: Uint8Array): Uint8Array => personOf(ACCOUNTS.id, who).at
/** That account on the word of its person, as this replica has it: with what begins it while nothing has. */
const from = async (ledger: LedgerSession, who: Uint8Array) => acting(await ledger.personOf(who), { signers: [who] })
/** What the apps give each program for its work, beside as much as what it is told has bytes. */
type Work = (program: Uint8Array) => number
const workFor = async (ledger: LedgerSession, ...programs: readonly Uint8Array[]): Promise<Work> => {
  const known = new Map(await Promise.all([ACCOUNTS.id, ...programs].map(async program => [toHex(program), Number((await ledger.needs({ program, config: new Uint8Array(), input: new Uint8Array() })).fuel) + 10] as const)))
  return program => known.get(toHex(program))!
}
/** What the kit makes of a plan, with so much fuel for a contract as an app gives it, which doesn't count to the last bit (`work` of what it is told). */
const drawnAs = (terms: LedgerId & { readonly author?: Uint8Array | null }, plan: IntentPlan, once: Uint8Array, work: Work = () => 0): Signable => {
  // As a contract counts it: its work, and each byte that it is begun and asked with
  const { deal, own } = drawUp(terms, { ...plan, once: { ...plan.once, id: once } }, ({ program, input }) => { const told = Told.decode(input); return { fuel: work(program) + (told.first?.length ?? 0) + (told.input?.length ?? 0), uses: [], signers: [] } })
  return { deal, own }
}
const bytesOf = (...of: Parameters<typeof drawnAs>): string => toHex(Deal.encode(drawnAs(...of).deal))

const closing: (() => unknown)[] = []
/** What a world knows, as somebody reads it. */
const read = (of: Known): Reading => ({ ...of, lang: 'en' })
afterEach(async () => { for (const close of closing.splice(0).reverse()) await close() })

const key = (n: number) => new Uint8Array(32).fill(n), hex = (n: number) => toHex(key(n))
/** Of which programs something is proved. */
const provedOf = (parts: readonly Part[]): readonly string[] => parts.flatMap(p => (p.gives.length > 0 ? [p.name] : []))
const person = (n: number, name: string, has: number, final = has, source: readonly ['directory'] | readonly ['selfDeclared', string] = ['directory']) => ({ key: hex(n), id: hex(n), name, source, has, final })
const known = (has = 5000, others = [person(2, 'Bea', 700)], dispute: string | null = null, change: string | null = null, begun = false): Reading => ({ lang: 'en', me: hex(1), state: { me: person(1, 'Ada', has, 4000), others, currency: { name: 'points', logId: hex(3), domainId: 'ledger', asset: hex(4), decimals: 2 }, own: { program: hex(8), work: 900, begun }, dispute, change } })

const offered = (places: Places) => [...places.values()].filter(n => n.el === 'Button' && !n.is.off && n.sending).map(n => n.sending!.sentence.title)
/** What stands beside the buttons that can't be pressed: why. */
const reasons = (places: Places) => [...places.values()].flatMap(n => (n.why ? [n.why.text] : []))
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
    for (const once of [newOnce(2), key(255)]) for (const by of [lean, slow]) for (const begun of [false, true]) {
      // Out of their account on their word, into that of whom they pay: begun there and then where nothing has
      const account = acting(personOf(key(8), key(1), begun), { signers: [key(1)] })
      const bytes = bytesOf({ logId: key(3), domainId: 'ledger', author: key(1) }, pay({ from: account, to: personOf(key(8), key(2)).at, resourceId: key(4), amount: 1250n }), once, () => 900)
      const it = await paying(by, '12.5', known(5000, undefined, null, null, begun))
      expect(offered(it.places)).toEqual([PAY])
      const sent = await it.click(PAY)
      expect(sent).toMatchObject({ kind: 'send', command: { to: hex(2), much: 1250 } })
      if (sent?.kind === 'send') expect(toHex(sent.sign(once)!)).toBe(bytes)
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
      for (const typed of ['', '.5', '12.', '12.505', '1x', '-1', ' 1', '٣']) expect(await offers(by, typed, rich)).toEqual([])
    }
  }, 60_000)

  it('takes a comma for a point only where it can be nothing else, and says what is wrong with what it can\'t read', async () => {
    const rich = known('123456789012345678901' as never)
    for (const [typed, words] of [['12,5', '12.50'], ['0,07', '0.07'], ['1234567890123456789,01', '1234567890123456789.01']] as const) expect(await offers(lean, typed, rich)).toEqual([`Pay ${words} points to Bea (directory)`])
    const twoWays = 'This can be read in two ways. Write it with one point and nothing between the thousands, like 1234.5', digits = 'Write it in digits, like 12.50'
    for (const [typed, why] of [['1,500', twoWays], ['1,500.00', twoWays], ['1.500,00', twoWays], ['1,2,3', twoWays], [',5', digits], ['12,', digits], ['1x', digits], ['12.505', 'It can have no more than 2 digits after the point']] as const) {
      const it = await paying(lean, typed, rich), [at, field] = [...it.places].find(([, n]) => n.el === 'TextField')!
      expect([offered(it.places), textsOf(it.places, at).includes(why), field.is.looks]).toEqual([[], true, expect.arrayContaining([['error', ['flag', true]], ['inputMode', ['text', 'decimal']]])])
    }
  }, 60_000)

  it('says why something can\'t be paid, and only then', async () => {
    const dispute = 'Not while this ledger\u2019s signers contradict one another', twice = 'Somebody else here is called just the same, so nobody could tell who gets it'
    for (const [typed, of, why] of [
      ['12.5', known(), []], ['50.01', known(), ['You have 50.00 points']], ['0', known(), ['Enter more than nothing']], ['', known(), []],
      ['12.5', known(5000, [person(2, 'Bea', 0), person(5, 'Bea', 0)]), [twice]], ['12.5', known(5000, undefined, 'Two roots'), [dispute]],
    ] as const) {
      const it = await paying(lean, typed, of)
      expect([typed, reasons(it.places)]).toEqual([typed, why])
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
/** `passkeys`: the money is their passkeys' and not their devices'. */
async function devices(onLog = false, passkeys = false, decimals = 2) {
  const ada = createLogIdentity(), bea = createLogIdentity(), host = new LogService({ identity: createLogIdentity(), store: new MemoryBytesStore() })
  const order = committeePolicy([ada.publicKeyHex], 1, { quietMs: 0, intervalMs: 0 })
  const genesis = await createLog(host, { creator: ada, finality: order, initialAuthority: admitAs(bea.id, 'writer'), settings: ledgerSettings(order) })
  const theirs = await Promise.all([1, 2].map(async n => mldsa65PublicKeyFromSeedSync(await testPasskey(n).derive(approvalPurpose(ada.id)))))
  const who = (passkeys ? theirs : [ada.publicKey, bea.publicKey]).map(principalId) as [Uint8Array, Uint8Array], ref = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN }
  const points = asset(ref, who[0], { name: 'points', decimals, supply: 'fixed' }), about: About = { accountProgram: ACCOUNTS.id, currency: { name: 'points', asset: points.resourceId }, people: [{ key: who[0], name: 'Ada' }, { key: who[1], name: 'Bea' }] }
  let held: Promise<void> = Promise.resolve()
  const hold = () => { let release = () => {}; held = new Promise(r => { release = r }); return release }
  const open = async (identity: typeof ada) => {
    const app = await LogApplicationSession.open({ genesis, host, identity, store: new MemoryBytesStore(), syncIntervalMs: 0, checkpoints: { trust: 'none', publishEvery: 0 } })
    await app.sync()
    const { port1, port2 } = new MessageChannel(), served = await provedApp(onLog ? released('releases', 'Pay', code => import(/* @vite-ignore */ `data:text/javascript,${encodeURIComponent(code)}`)) : bundled(lean), ofLedger(async () => { await held; return about }, passkeys ? { key: theirs[identity === ada ? 0 : 1]! } : undefined))({ app, identity })
    const stop = serveApp(app, port1 as unknown as LogOwnerPort, served), tab = await connectLogApplication(port2 as unknown as LogOwnerPort)
    closing.push(() => app.close(), () => { stop(); served.close(); port1.close(); port2.close() })
    const places = new Map<string, Node>(), texts: string[] = []
    let drawn = 0, count = 0
    const asks: Asked[] = []
    tab.extensions.subscribe(m => {
      if ('sentOf' in (m as object)) return
      const s = m as Shown
      if ('askedOf' in s) { asks.push(s as unknown as Asked); return }
      for (const at of s.gone) places.delete(at)
      for (const [at, n] of Object.entries(s.changed)) places.set(at, n)
      drawn = s.drawn; texts.push(JSON.stringify([...places.keys()].flatMap(p => textsOf(places, p))))
    })
    const did = (el: string, name: string, event: Event, which?: Which) => {
      const at = find(places, el, which)
      return tab.extensions.call('app.did', ['tab', ++count, { at, name, event, drawn, press: count, read: readOf(places, at, event) }])
    }
    const sees = (what: string) => expect.poll(() => texts.at(-1), { timeout: 20_000 }).toContain(what)
    return { app, tab, ledger: LedgerSession.on(app, { accountProgram: ACCOUNTS.id }), texts, asks, places, identity, did, sees, open: () => tab.extensions.call('app.open', ['tab']),
      /** What became of what was sent from this device, the newest first. */
      became: async () => (await tab.extensions.call<SentPage>('app.sent', ['tab', 20])).entries.map(e => e.outcome),
      async goPay(typed: string, words: string) { await did('Button', 'onClick', ['here'], (_, t) => t.includes('Bea')); await sees('How much?'); await did('TextField', 'onChange', ['tells', ['text', typed]]); await sees(words) } }
  }
  const a = await open(ada), b = await open(bea)
  await a.ledger.bind({ ...await loadLedgerPrograms(), contracts: [ACCOUNTS.bytes] }, genesisOf({ assets: [points], accounts: [{ owner: mine(who[0]), resourceId: points.resourceId, amount: 5000n }] }))
  if (onLog) { await bindReleases(a.app, 'releases', await checkers(), await made('Pay.spec.json')); await release(a.app, 'releases', '1'.repeat(32), await made('Pay.release')) }
  await a.app.sync(); await b.app.sync()
  const has = async (on: typeof a) => Promise.all(who.map(async w => (await on.ledger.balances(mine(w))).get(toHex(points.resourceId)) ?? 0n))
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

  it('calls a payment final only once the ledger does, and no longer if its signers contradict one another about it', async () => {
    const { a, b, who, points, sync } = await devices()
    // So that Bea has something, whose word about the order of things is none
    await a.open(); await a.sees('50.00 points'); await a.goPay('12.5', PAY)
    await a.did('Button', 'onClick', ['here'], (_, t) => t.includes(PAY)); await a.sees('Done'); await sync()
    await expect.poll(a.became, { timeout: 20_000 }).toEqual([expect.objectContaining({ is: 'final' })])
    await b.open(); await b.sees('12.50 points')
    await b.did('Button', 'onClick', ['here'], (_, t) => t.includes('Ada')); await b.sees('How much?'); await b.did('TextField', 'onChange', ['tells', ['text', '2']])
    const back = 'Pay 2.00 points to Ada (directory)'
    await b.sees(back); await b.did('Button', 'onClick', ['here'], (_, t) => t.includes(back)); await b.sees('Done')
    await expect.poll(b.became, { timeout: 20_000 }).toEqual([expect.objectContaining({ is: 'taken', ends: true })])
    const [{ fact }] = await b.became() as unknown as [{ readonly fact: string }]
    expect(b.ledger.status(fact)).not.toBe('final')
    await sync(); await b.app.sync()
    await expect.poll(b.became, { timeout: 20_000 }).toEqual([expect.objectContaining({ is: 'final', fact })])
    expect(b.ledger.status(fact)).toBe('final')
    const dispute = vi.spyOn(LedgerSession.prototype, 'dispute').mockReturnValue({ lost: false, fromHeight: 1, signers: [], facts: [{ factId: fact, outcome: 'accepted' }] })
    closing.push(() => dispute.mockRestore())
    await enter(a.ledger, await signed(a.ledger, { ...pay({ from: await from(a.ledger, who[0]), to: mine(who[1]), resourceId: points.resourceId, amount: 1n }), once: { id: newOnce() } }), { commandId: 'more', keys: [a.identity.publicKey] })
    await sync(); await b.app.sync()
    await expect.poll(b.became, { timeout: 20_000 }).toEqual([expect.objectContaining({ is: 'taken', fact })])
  }, 60_000)

  it('says so if the ledger refuses it, and nothing changes then', async () => {
    const { a, who, points, has, hold } = await devices(), words = 'Pay 40.00 points to Bea (directory)'
    await a.open(); await a.sees('50.00 points'); await a.goPay('40', words)
    /** The press waits while the same key pays 20.00 around the app. */
    const overtaken = async (words: string, why: string, commandId: string) => {
      const release = hold(), entry = await signed(a.ledger, { ...pay({ from: await from(a.ledger, who[0]), to: mine(who[1]), resourceId: points.resourceId, amount: 2000n }), once: { id: newOnce() } })
      expect((await enter(a.ledger, entry, { commandId, keys: [a.identity.publicKey] })).outcome).toBe('accepted')
      expect(await a.did('Button', 'onClick', ['here'], (_, t) => t.includes(words))).toBe(true)
      release()
      await a.sees(`Not done: ${words}`); await a.sees(why)
    }
    // Nothing had begun their account when they pressed, and by then something has
    await overtaken(words, 'The account began just now', 'other')
    await expect.poll(a.became, { timeout: 20_000 }).toEqual([expect.objectContaining({ is: 'refused', why: expect.stringContaining('The account began just now') })])
    await a.did('Button', 'onClick', ['here'], (_, t) => t.includes('OK')); await a.sees('Pay someone')
    await a.goPay('25', 'Pay 25.00 points to Bea (directory)')
    await overtaken('Pay 25.00 points to Bea (directory)', 'The account does not hold that much', 'another')
    expect(await has(a)).toEqual([1000n, 4000n])
  }, 60_000)

  it.each([[0, '5000 points', '12', 'Pay 12 points to Bea (directory)', 12n], [6, '0.005000 points', '0.0012', 'Pay 0.001200 points to Bea (directory)', 1200n]] as const)('writes and reads amounts as the currency has them: %d decimals', async (decimals, had, typed, words, much) => {
    const { a, has } = await devices(false, false, decimals)
    await a.open(); await a.sees(had)
    await a.goPay(typed, words)
    await a.did('Button', 'onClick', ['here'], (_, t) => t.includes(words)); await a.sees('Done')
    expect(await has(a)).toEqual([5000n - much, much])
  }, 60_000)
  it('is not opened over a currency with more decimals than anybody can read', async () => {
    const { a } = await devices(false, false, 19)
    await expect(a.open()).rejects.toThrow('points has 19 decimals')
    expect(a.texts).toEqual([])
  }, 60_000)

  it('pays out of what a passkey owns, with the signature of the approval window and nothing less', async () => {
    const { a, who, has } = await devices(false, true), CONFIRMED = async (n = 1, other = 0) => {
      await expect.poll(() => a.asks.length, { timeout: 20_000 }).toBeGreaterThan(0)
      const it = a.asks.shift()!, of = structuredClone(it.of) as TransactionAsked, window = await transactionKind({ accounts: [ACCOUNTS.id], terms: [] }).show({ origin: 'https://page.example', of, object: () => Promise.reject(new Error('nothing else')) })
      const { answer } = await window.yes(testPasskey(n)) as { answer: { publicKey: Uint8Array; signature: Uint8Array } }
      if (other) answer.signature[0]! ^= other
      return { it, answer, shown: window.shown.writes[0]! }
    }
    const press = async (amount: string) => { await a.goPay(amount, `Pay ${amount} points to Bea (directory)`); expect(await a.did('Button', 'onClick', ['here'], (_, t) => t.includes(`Pay ${amount} points to Bea (directory)`))).toBe(true) }
    const answer = (id: string, is: unknown, why: string | null = null, tab = 'tab') => a.tab.extensions.call('app.answer', [tab, id, is, why])
    const again = async () => { await a.did('Button', 'onClick', ['here'], (_, t) => t.includes('OK')); await a.sees('Pay someone') }
    await a.open(); await a.sees('50.00 points')

    // They say no
    await press('12.50')
    await expect.poll(() => a.asks.length, { timeout: 20_000 }).toBe(1)
    await answer(a.asks.shift()!.id, null, 'Nobody approved it.')
    await a.sees('Not done'); await a.sees('Nobody approved it.'); await again()

    // The tab makes something up, here by one bit. It is asked once, and only the tab that was pressed
    await press('12.50')
    const bad = await CONFIRMED(1, 1)
    expect(await answer(bad.it.id, bad.answer, null, 'other')).toBe(false)
    expect([await answer(bad.it.id, bad.answer), await answer(bad.it.id, bad.answer)]).toEqual([true, false])
    await a.sees('no signature of your passkey'); await again()
    expect(await has(a)).toEqual([5000n, 0n])

    // The window says the same as the button did, out of the bytes
    await press('12.50')
    const good = await CONFIRMED()
    expect(good.shown).toMatchObject({ title: 'Pay 12.5 “points” [1]?', words: [{ who: `The page calls ${toHex(mine(who[1]))}`, text: 'Bea' }] })
    expect(await answer(good.it.id, good.answer)).toBe(true)
    await a.sees('Done')
    expect(await has(a)).toEqual([3750n, 1250n])

    // The page may be closed while the window is open (nothing is sent, and nothing fails that nobody hears of)
    await again(); await press('1.00')
    await expect.poll(() => a.asks.length, { timeout: 20_000 }).toBe(1)
    const late = await CONFIRMED()
    await a.tab.extensions.call('app.close', ['tab'])
    expect(await answer(late.it.id, late.answer)).toBe(false)
    expect(await has(a)).toEqual([3750n, 1250n])
  }, 90_000)

  it('lets code in the tab do nothing but what the Guard allows', async () => {
    const { a, who, points, has } = await devices()
    await a.open(); await a.sees('50.00 points')
    const entry = await signed(a.ledger, { ...pay({ from: await from(a.ledger, who[0]), to: mine(who[1]), resourceId: points.resourceId, amount: 100n }), once: { id: newOnce() } })
    const write = { updates: [{ topic: topic('account', mine(who[0])), command: 'transition', input: (await a.ledger.entryOf(entry)).payload }], operationId: 'theirs' }
    await expect(a.tab.submit({ ...write, approved: true })).rejects.toMatchObject({ code: 'LOG_OWNER_METHOD_REFUSED' })
    await expect(a.tab.submit(write)).rejects.toMatchObject({ code: 'LOG_OWNER_METHOD_REFUSED' })
    expect(await a.tab.extensions.call('app.did', ['tab', 1, { at: '/9', name: 'onClick', event: ['here'], drawn: 1, press: 1, read: ['place', []] }])).toBe(false)
    expect(await has(a)).toEqual([5000n, 0n])
  }, 60_000)

  it('offers money, lets somebody take some and ends both again, as the exact bytes the kit makes', async () => {
    const ada = createLogIdentity(), bea = createLogIdentity(), who = [ada, bea].map(p => principalId(p.publicKey)) as [Uint8Array, Uint8Array], host = new LogService({ identity: createLogIdentity(), store: new MemoryBytesStore() })
    const genesis = await createLog(host, { creator: ada, finality: committeePolicy([ada.publicKeyHex], 1, { quietMs: 0, intervalMs: 0 }), initialAuthority: admitAs(bea.id, 'writer'), settings: ledgerSettings(committeePolicy([ada.publicKeyHex], 1, { quietMs: 0, intervalMs: 0 })) })
    const ref = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN }, usd = asset(ref, who[0], { name: 'USD', decimals: 2, supply: 'fixed' }), gold = asset(ref, who[1], { name: 'gold', decimals: 3, supply: 'fixed' })
    const app = await LogApplicationSession.open({ genesis, host, identity: ada, store: new MemoryBytesStore(), syncIntervalMs: 0, checkpoints: { trust: 'none', publishEvery: 0 } })
    closing.push(() => app.close())
    await app.sync()
    const under = loadContract('terms'), ledger = LedgerSession.on(app, { accountProgram: ACCOUNTS.id, termsProgram: under.id })
    await ledger.bind({ ...await loadLedgerPrograms(), contracts: [ACCOUNTS.bytes, under.bytes] }, genesisOf({ assets: [usd, gold], accounts: [{ owner: mine(who[0]), resourceId: usd.resourceId, amount: 5000n }] }))
    await app.sync()
    const work = await workFor(ledger, under.id), world = await ofAccount(async () => ({ accountProgram: ACCOUNTS.id, currency: { name: 'USD', asset: usd.resourceId }, quoteCurrency: { name: 'gold', asset: gold.resourceId }, people: [{ key: who[0], name: 'Ada' }, { key: who[1], name: 'Bea' }], everyday: 2000n, termsProgram: under.id }))({ app, identity: ada }, async () => {})
    // As `provedApp` does: whatever changes on the log, it looks again
    closing.push(() => world.close(), app.onChange(() => { world.known().catch(() => {}) }))
    const it = await Trial.of(accountLean, read((await world.known())!))
    closing.push(() => it.close())
    const drawnFor = { logId: ref.logId, domainId: ref.domainId, author: who[0] }, free = async () => (await ledger.balances(mine(who[0]))).get(toHex(usd.resourceId))
    /** What a press gave to sign has to be what the kit makes of `plan`. Then the ledger does it, and the app hears of it. */
    const goes = async (step: GuardStepResult, plan: (once: Uint8Array) => IntentPlan | Promise<IntentPlan>): Promise<void> => {
      if (step?.kind !== 'send') throw new Error(`It was not sent: ${JSON.stringify(step)}`)
      const once = newOnce(2)
      expect(toHex(step.sign(once)!)).toBe(bytesOf(drawnFor, await plan(once), once, work))
      expect(await world.send(toHex(once), step.command, step.sign, async () => { throw new Error('This device has the key itself') })).toBeNull()
      it.frame = await it.guard.answered(step.command, null)
      await it.told(read((await world.known())!))
    }
    /** Every other command stands on a sheet first, though the app has no place for one there. */
    const onSheetFirst = async (step: GuardStepResult, title: string): Promise<GuardStepResult> => {
      expect(step).toMatchObject({ kind: 'sheet', sheet: { sentence: { title } } })
      const { id, sentence } = it.guard.pendingSheet!
      return await it.guard.confirm('tab', id, ++it.press, ['sheet', onSheet(sentence)])
    }
    const sum = (amount: bigint) => ({ resourceId: usd.resourceId, amount }), pick = (name: string) => it.did('Select', 'onChange', ['picks', toHex(who[1])], labelled(name))

    const paid = (amount: bigint) => async () => pay({ from: await from(ledger, who[0]), to: mine(who[1]), ...sum(amount) })
    await pick('To'); await it.type('Amount in USD', '12.5')
    await goes(await it.click('Pay 12.50 USD to Bea (directory)'), paid(1250n))
    // Above what is for every day
    await it.type('Amount in USD', '20.01')
    await goes(await onSheetFirst(await it.click('Pay'), 'Pay 20.01 USD to Bea (directory)'), paid(2001n))
    expect(await free()).toBe(1749n)

    await it.did('Tabs', 'onChange', ['picks', 'aside']); await it.type('Amount in USD', '5'); await it.type('Price in gold', '0.1')
    // What is offered lies in an account of its own, named by what was signed, under their account's name
    const offer = terms.sale({ owner: mine(who[0]), sum: sum(500n), price: { resourceId: gold.resourceId, amount: 100n }, until: terms.forDays(7) })
    await goes(await onSheetFirst(await it.click('Set aside'), 'Offer money'), async once => terms.setAside(terms.aside(under.id, offer, once), await from(ledger, who[0])))
    await it.did('ToggleButtonGroup', 'onChange', ['picks', 'allowance']); await pick('Who'); await it.type('Amount in USD', '3')
    // What somebody may take stays where it is: a right in their account
    const untilMs = BigInt(Math.floor(app.session.nowMs() / 86_400_000) + 7) * 86_400_000n
    await goes(await onSheetFirst(await it.click('Allow'), 'Let somebody take money'), async once =>
      decide(await ledger.personOf(who[0]), { signers: [who[0]] }, { rights: [right(once, usd.resourceId, mine(who[1]), { total: 300n, untilMs, buys: true })] }))
    expect(await free()).toBe(1249n)

    const taken = (words: string) => offered(it.places).find(t => t.startsWith(`Take back ${words}, until `))!
    const lot = (await ledger.lots(mine(who[0])))[0]!
    // The right is named by what was signed for it, whichever entry that was
    const prefix = toHex(rightKey(new Uint8Array())), allowed = fromHex([...(await ledger.stateOf(mine(who[0]))).keys()].find(key => key.startsWith(prefix))!.slice(prefix.length))
    await goes(await it.click(taken('5.00 USD, offered for 0.100 gold')), async () => terms.takeAside(lot.aside, 500n, { taker: mine(who[0]), by: terms.speaking(await from(ledger, who[0])) }))
    await goes(await it.click(taken('3.00 USD, for Bea (directory)')), async () => decide(await ledger.personOf(who[0]), { signers: [who[0]] }, { revokes: [allowed] }))
    expect([await free(), await ledger.lots(mine(who[0])), offered(it.places)]).toEqual([1749n, [], []])
  }, 30_000)

  it('pays on each of several ledgers under its own name, signed for that one alone, and one that is in trouble holds up no other', async () => {
    const ada = createLogIdentity(), bea = createLogIdentity(), who = [ada, bea].map(p => principalId(p.publicKey)) as [Uint8Array, Uint8Array], order = committeePolicy([ada.publicKeyHex], 1, { quietMs: 0, intervalMs: 0 })
    const terms = loadContract('terms'), begin = async (amount: bigint) => {
      const host = new LogService({ identity: createLogIdentity(), store: new MemoryBytesStore() }), genesis = await createLog(host, { creator: ada, finality: order, initialAuthority: admitAs(bea.id, 'writer'), settings: ledgerSettings(order) })
      const ref = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN }, points = asset(ref, who[0], { name: 'points', decimals: 2, supply: 'fixed' })
      const app = await LogApplicationSession.open({ genesis, host, identity: ada, store: new MemoryBytesStore(), syncIntervalMs: 0, checkpoints: { trust: 'none', publishEvery: 0 } })
      closing.push(() => app.close())
      await app.sync()
      const ledger = LedgerSession.on(app, { accountProgram: ACCOUNTS.id }), currency = { name: 'points', asset: points.resourceId }
      await ledger.bind({ ...await loadLedgerPrograms(), contracts: [ACCOUNTS.bytes, terms.bytes] }, genesisOf({ assets: [points], accounts: [{ owner: mine(who[0]), resourceId: points.resourceId, amount }] }))
      await app.sync()
      const has = async () => (await ledger.balances(mine(who[0]))).get(toHex(points.resourceId)) ?? 0n
      return { ref, points, has, ledger, context: { app, identity: ada }, world: ofAccount(async () => ({ accountProgram: ACCOUNTS.id, currency, quoteCurrency: currency, people: [{ key: who[0], name: 'Ada' }, { key: who[1], name: 'Bea' }], everyday: 2000n, termsProgram: terms.id })) }
    }
    const club = await begin(5000n), shop = await begin(900n), changes: number[] = []
    let those = [{ name: 'Club', ...club }, { name: 'Shop', ...shop }]
    const world = await several(async () => those)(club.context, async () => {})
    closing.push(() => world.close(), world.watch!(() => { changes.push(1) }))
    const it = await Trial.of(walletLean, read((await world.known())!))
    closing.push(() => it.close())
    const PAY_5 = 'Pay 5.00 points to Bea (directory)', under = (name: string): Which => (_, __, at) => at.split('/').includes(`:${name}`)
    const fill = async (name: string, typed: string): Promise<void> => {
      await it.did('Select', 'onChange', ['picks', toHex(who[1])], under(name)); await it.did('TextField', 'onChange', ['tells', ['text', typed]], under(name))
    }
    await fill('Club', '5'); await fill('Shop', '5')
    // The same payment on both, and each says where
    expect(offered(it.places).filter(t => t.includes('Pay'))).toEqual([`Club: ${PAY_5}`, `Shop: ${PAY_5}`])
    const step = await it.click(`Shop: ${PAY_5}`)
    if (step?.kind !== 'send') throw new Error(`It was not sent: ${JSON.stringify(step)}`)
    const once = newOnce(2)
    expect(toHex(step.sign(once)!)).toBe(bytesOf({ ...shop.ref, author: who[0] }, pay({ from: await from(shop.ledger, who[0]), to: mine(who[1]), resourceId: shop.points.resourceId, amount: 500n }), once, await workFor(shop.ledger)))
    expect(await world.send('one', step.command, step.sign, async () => { throw new Error('This device has the key itself') })).toBeNull()
    expect([await club.has(), await shop.has()]).toEqual([5000n, 400n])
    // Shop is another log than the page's own, and it says that something changed there
    expect(changes.length).toBeGreaterThan(0)
    it.frame = await it.guard.answered(step.command, null)

    // No name twice, and none that could pass for another's words
    const good = those
    for (const names of [['Club', 'Club'], ['Club', 'Shop: Pay']]) {
      those = good.map((of, i) => ({ ...of, name: names[i]! }))
      await expect(world.known()).rejects.toThrow('without a colon')
    }
    // Shop can't be read any more: Club goes on
    those = [good[0]!, { ...good[1]!, name: 'Gone', world: async (...of) => ({ ...await good[1]!.world(...of), known: async () => { throw new Error('unreachable') } }) }]
    const left = (await world.known())!
    expect((left.state as unknown as readonly { readonly name: string }[]).map(x => x.name)).toEqual(['Club'])
    await it.told(read(left))
    expect(offered(it.places).filter(t => t.includes('Pay'))).toEqual([`Club: ${PAY_5}`])
    expect(await world.send('two', step.command, step.sign, async () => null)).toContain('Shop')
  }, 60_000)

  it('surfaces loud dispute alert and halts outbound payments on equivocation dispute (S2 & S3)', async () => {
    const disputed = known(5000, [person(2, 'Bea', 700)], 'Committee equivocation at height 4')
    const it = await paying(lean, '12.5', disputed)
    const allTexts = [...it.places.keys()].flatMap(p => textsOf(it.places, p))
    expect(allTexts).toContain('Ledger equivocation dispute')
    expect(allTexts).toContain('Committee equivocation at height 4')
    // Guard refuses the payment because Pay.means returns none during dispute
    expect(offered(it.places)).toEqual([])
  })

  it('says on every screen that other rules are decided, and still pays under those that hold', async () => {
    const said = changeMessage({ decides: 'voters', noticeMs: 14 * 86_400_000, waiting: [{ id: 'c', assertions: [], decidedMs: 0, dueMs: Date.UTC(2027, 0, 10, 14), noticeMs: 0 }] }, null)!
    expect(said).toBe('Its voters decided on other rules. They can hold from 2027-01-10 14:00 UTC on, and later changes then wait for no time at all. Until then what holds now goes on.')
    const it = await paying(lean, '12.5', known(5000, [person(2, 'Bea', 700)], null, said)), texts = [...it.places.keys()].flatMap(p => textsOf(it.places, p))
    expect(texts).toEqual(expect.arrayContaining(['The rules of this ledger change', said]))
    expect(offered(it.places)).not.toEqual([])
    const change = { decides: 'voters', noticeMs: 0, waiting: [{ id: 'c', assertions: [], decidedMs: 0, dueMs: Date.UTC(2027, 0, 10, 14) }] } as const
    expect([[{ kind: 'same' }], [{ kind: 'same' }, { kind: 'refused', code: 'fuel' }, { kind: 'over' }, { kind: 'untried', code: 'no:1' }, { kind: 'refused', code: 'x' }]].map(waits => changeMessage(change, null, waits as Foretold[])!.split('goes on. ')[1])).toEqual([
      'Of the one payment waiting here, nothing would change.', 'Of the 5 payments waiting here, 2 would then be refused, 1 would be over before that, 1 can\'t be tried yet.'])
    const still = { decides: 'voters', noticeMs: 14 * 86_400_000, waiting: [] } as const
    expect([changeMessage(still, null), changeMessage(still, { promisedMs: 14 * 86_400_000, seenMs: 60_000, open: true })]).toEqual([null,
      'Other rules hold now. 14 days were promised to look at them, and this device had not seen them before. Whoever orders this ledger may have kept them back.'])
  })

  /** A ledger that Ada makes and Bea is in, where Ada has 50 points and 50 gold, with a contract on it. */
  const ledgerWith = async (contract: { readonly bytes: Uint8Array }) => {
    const ada = createLogIdentity(), bea = createLogIdentity(), who = [ada, bea].map(p => principalId(p.publicKey)) as [Uint8Array, Uint8Array], host = new LogService({ identity: createLogIdentity(), store: new MemoryBytesStore() })
    const genesis = await createLog(host, { creator: ada, finality: committeePolicy([ada.publicKeyHex], 1, { quietMs: 0, intervalMs: 0 }), initialAuthority: admitAs(bea.id, 'writer'), settings: ledgerSettings(committeePolicy([ada.publicKeyHex], 1, { quietMs: 0, intervalMs: 0 })) })
    const ref = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN }, points = asset(ref, who[0], { name: 'points', decimals: 2, supply: 'fixed' }), gold = asset(ref, who[1], { name: 'gold', decimals: 3, supply: 'fixed' })
    const app = await LogApplicationSession.open({ genesis, host, identity: ada, store: new MemoryBytesStore(), syncIntervalMs: 0, checkpoints: { trust: 'none', publishEvery: 0 } })
    closing.push(() => app.close())
    await app.sync()
    const ledger = LedgerSession.on(app, { accountProgram: ACCOUNTS.id })
    await ledger.bind({ ...await loadLedgerPrograms(), contracts: [...new Set([ACCOUNTS.bytes, contract.bytes])] }, genesisOf({
      assets: [points, gold],
      accounts: [{ owner: mine(who[0]), resourceId: points.resourceId, amount: 5000n }, { owner: mine(who[0]), resourceId: gold.resourceId, amount: 5000n }],
    }))
    /** Ada sends a plan by herself, without an app. The name it got. */
    const does = async (plan: IntentPlan) => {
      const entry = await signed(ledger, { ...plan, once: { id: newOnce() } })
      expect((await enter(ledger, entry, { commandId: toHex(entry.deal.once.id), keys: [ada.publicKey] })).outcome).toBe('accepted')
      await app.sync()
      return idOf(entry)
    }
    return { ada, bea, who, ref, points, gold, app, ledger, does }
  }

  it('shows the owner of an agent what it may do, sets its limits, and stops it in a dispute too', async () => {
    const program = loadContract('agent'), { ada, bea, who, points, app, ledger, does } = await ledgerWith(program), terms = await ledger.terms(), unit = points.resourceId
    const limits = { epochMs: 86_400_000n, maxPerTx: 150n, longestTaskMs: 5_000n, maxEpochDrawdown: 300n, minRunwayReserve: 200n, maxComputePerEpoch: 250n }
    const begins = newAgent(program.id, { owner: who[0], agent: who[1], asset: unit, computeProviders: [], verifiers: [], ...limits })
    await does(begins)
    const at = { at: begins.asks![0]!.at, program: program.id }, state = async () => AgentState.decode((await ledger.read({ kind: 'state', account: at.at, rowKey: AGENT_KEY }))[0]!)
    const about = async () => ({ accountProgram: ACCOUNTS.id, agentId: at.at, agentProgram: program.id, name: 'Travel agent', currency: { name: 'points', asset: unit }, people: [{ key: who[0], name: 'Ada' }, { key: who[1], name: 'Bea' }] })
    const world = await ofAgent(about)({ app, identity: ada }, async () => {})
    expect(provedOf(await world.proofs!())).toEqual(['The money book', 'Accounts', 'The agent\u2019s purse'])
    closing.push(() => world.close())
    const first = (await world.known())!, work = await workFor(ledger, program.id), it = await Trial.of(agentLean, read(first))
    closing.push(() => it.close())
    const texts = () => [...it.places.keys()].flatMap(p => textsOf(it.places, p))
    /** Presses, reads the sheet where there is one, and holds the bytes against the kit's. */
    const press = async (button: string, title: string | null, plan: IntentPlan | (() => Promise<IntentPlan>)) => {
      let step = await it.click(button)
      if (title !== null) {
        expect(step).toMatchObject({ kind: 'sheet', sheet: { sentence: { title } } })
        const { id, sentence } = it.guard.pendingSheet!
        step = await it.guard.confirm('tab', id, ++it.press, ['sheet', onSheet(sentence)])
      }
      if (step?.kind !== 'send') throw new Error(`It was not sent: ${JSON.stringify(step)}`)
      const once = newOnce(2), made = typeof plan === 'function' ? await plan() : plan
      expect(toHex(step.sign(once)!)).toBe(bytesOf(terms, made.gives ? made : { ...made, once: { id: once, at: at.at } }, once, work))
      expect(await world.send(toHex(once), step.command, step.sign, async () => { throw new Error('local key') })).toBeNull()
      it.frame = await it.guard.answered(step.command, null)
      await it.told(read((await world.known())!))
    }
    const purse = async () => (await ledger.read({ kind: 'balance', owner: at.at, resourceId: unit }))[0]

    // An empty purse can be stopped, and let go on
    await press('Stop agent', 'Stop agent', setAgentFrozen(at, who[0], true))
    expect([(await state()).frozen, offered(it.places)]).toEqual([true, ['Let agent go on', 'Stop agent']])
    await press('Let agent go on', 'Let agent go on', setAgentFrozen(at, who[0], false))
    await it.type('Amount', '10')
    await press('Put money in', 'Put money in', async () => fundAgent(at, unit, await from(ledger, who[0]), 1000n))
    await it.type('Each payment at most, now 1.50 points', '2')
    await it.type('In each period at most, now 3.00 points', '2.5')
    await press('Set limits', 'Other limits', amendAgent(at, who[0], { constitution: { ...limits, maxPerTx: 200n, maxEpochDrawdown: 250n } }))
    expect([await purse(), (await state()).constitution]).toEqual([1000n, { ...limits, maxPerTx: 200n, maxEpochDrawdown: 250n }])
    await press('Pause agent', null, setAgentFrozen(at, who[0], true))
    expect([(await state()).frozen, texts().includes('Stopped')]).toEqual([true, true])
    await press('Let agent go on', 'Let agent go on', setAgentFrozen(at, who[0], false))
    // Somebody else can put money in, and nothing more
    const theirs = await ofAgent(about)({ app, identity: bea }, async () => {})
    closing.push(() => theirs.close())
    const other = await Trial.of(agentLean, read((await theirs.known())!))
    closing.push(() => other.close())
    expect(offered(other.places)).toEqual([])
    expect(reasons(other.places)).toEqual(['Only its owner can pause it', 'Only its owner can stop it'])
    await other.type('Amount', '1')
    expect([offered(other.places), reasons(other.places).at(-1)]).toEqual([[], 'You have 0.00 points'])
    // In a dispute nothing gives it room, and it can be stopped
    const known = (await world.known())!
    await it.told(read({ ...known, state: { ...(known.state as Record<string, unknown>), dispute: 'Committee equivocation at height 9' } }))
    expect([texts().includes('Ledger equivocation dispute'), offered(it.places)]).toEqual([true, ['Pause agent', 'Stop agent']])
    await press('Stop agent', 'Stop agent', killAgent(at, unit, who[0], mine(who[0])))
    expect([await purse(), (await state()).frozen, (await ledger.balances(mine(who[0]))).get(toHex(unit))]).toEqual([0n, true, 5000n])
    // Once let go, it is offered to nobody as theirs to stop: the program would refuse
    await does(graduateAgent(at, who[0], { windDownTo: who[0] }))
    expect((await world.known())!.state).toMatchObject({ owner: false })
  }, 60_000)

  it('has several people agree to a payment one after the other, each to just what stands on their sheet', async () => {
    const program = loadContract('account'), { ada, bea, who, points, gold, app, ledger, does } = await ledgerWith(program), terms = await ledger.terms(), unit = points.resourceId, cleo = key(9)
    const household = newAccount(program.id, accountRules(group(2, who[0], who[1]))), at = { at: household.at, program: program.id }
    await does(pay({ from: await from(ledger, who[0]), to: household, resourceId: unit, amount: 1000n }))
    const about = async () => ({ accountId: at.at, accountProgram: program.id, name: 'Household', currency: { name: 'points', asset: unit }, people: [{ key: who[0], name: 'Ada' }, { key: who[1], name: 'Bea' }, { key: cleo, name: 'Cleo' }] })
    const device = async (identity: typeof ada) => {
      const world = await ofShared(about)({ app, identity }, async () => {}), it = await Trial.of(sharedLean, read((await world.known())!))
      closing.push(() => world.close(), () => it.close())
      return { world, it, tell: async () => it.told(read((await world.known())!)) }
    }
    const a = await device(ada), work = await workFor(ledger)
    const purse = async (owner = at.at) => (await ledger.read({ kind: 'balance', owner, resourceId: unit }))[0], open = async () => openPlans(await ledger.stateOf(at.at))
    /** What the press comes to once the sheet is read; `is`: the deal that the kit makes of it. */
    const press = async ({ world, it, tell }: typeof a, button: string, says: readonly string[], is: (once: Uint8Array) => Signable | Promise<Signable>) => {
      expect((await it.click(button))?.kind).toBe('sheet')
      const { id, sentence } = it.guard.pendingSheet!, step = await it.guard.confirm('tab', id, ++it.press, ['sheet', onSheet(sentence)])
      expect([sentence.title, ...sentence.fields.map(f => f.value)]).toEqual(expect.arrayContaining([...says]))
      if (step?.kind !== 'send') throw new Error(`It was not sent: ${JSON.stringify(step)}`)
      const once = newOnce()
      expect(toHex(step.sign(once)!)).toBe(toHex(Deal.encode((await is(once)).deal)))
      const why = await world.send(toHex(once), step.command, step.sign, async () => { throw new Error('local key') })
      it.frame = await it.guard.answered(step.command, why)
      await tell()
      return why
    }
    const waits = (once: Uint8Array, amount: bigint) => openPlan(once, drawnAs(terms, pay({ from: acting(at, {}, { word: once }), to: mine(cleo), resourceId: unit, amount }), once, work))
    const tells = (plan: IntentPlan, once: Uint8Array) => drawnAs(terms, plan, once, work)

    await a.it.did('Select', 'onChange', ['picks', toHex(cleo)], labelled('To'))
    await a.it.type('Amount', '2.5')
    expect(await press(a, 'Propose', ['Propose a payment', 'Cleo (directory)', '2.50 points', 'It waits until it has 1 more vote'], once => tells(say(at, { signers: [who[0]] }, waits(once, 250n)), once))).toBeNull()
    expect([(await open()).map(o => o.said), await purse(), offered(a.it.places)]).toEqual([[[who[0]]], 1000n, ['Take your word back']])
    // They think again, and propose another
    expect(await press(a, 'Take back', ['Take your word back', '2.50 points'], async once => tells(unsay(at, { signers: [who[0]] }, (await open())[0]!.word), once))).toBeNull()
    expect(await open()).toEqual([])
    await a.it.did('Select', 'onChange', ['picks', toHex(cleo)], labelled('To'))
    await a.it.type('Amount', '3')
    await press(a, 'Propose', ['3.00 points'], once => tells(say(at, { signers: [who[0]] }, waits(once, 300n)), once))
    // A plan that is something else than a payment in this currency is shown to nobody by this app
    const other = newOnce()
    await does(say(at, { signers: [who[0]] }, openPlan(other, drawnAs(terms, pay({ from: acting(at, {}, { word: other }), to: mine(cleo), resourceId: gold.resourceId, amount: 1n }), other, work))))
    // In a dispute nobody can agree, and whoever did can take it back
    const b = await device(bea), known = (await b.world.known())!, dispute = { dispute: 'Committee equivocation at height 9' }
    expect(offered(b.it.places)).toEqual(['Agree to a payment'])
    expect(reasons(a.it.places)).toEqual(['You agreed to it already'])
    await b.it.told(read({ ...known, state: { ...(known.state as Record<string, unknown>), ...dispute } }))
    await a.it.told(read({ ...(await a.world.known())!, state: { ...((await a.world.known())!.state as Record<string, unknown>), ...dispute } }))
    expect([offered(b.it.places), offered(a.it.places)]).toEqual([[], ['Take your word back']])
    await Promise.all([a.tell(), b.tell()])
    // The other one agrees to the payment that their own app wrote anew, and enters it. What was proposed as something else stays
    const [plan] = (await open()).filter(o => !equalBytes(o.word, other))
    expect(await b.it.click('Agree')).toMatchObject({ kind: 'sheet', sheet: { sentence: { title: 'Agree to a payment' } } })
    const { id, sentence } = b.it.guard.pendingSheet!, step = await b.it.guard.confirm('tab', id, ++b.it.press, ['sheet', onSheet(sentence)])
    expect(sentence.fields.map(f => f.value)).toEqual(expect.arrayContaining(['Cleo (directory)', '3.00 points', 'Ada', 'It is paid now']))
    if (step?.kind !== 'send') throw new Error('It was not sent')
    const bytes = step.sign(newOnce())!
    expect(toHex(bytes)).toBe(toHex(Deal.encode(goesIn(plan!, who[1]).deal)))
    const agreed: Signable = { deal: Deal.decode(bytes), own: EMPTY_OWN }
    expect((await ledger.submit({ ...await drawnFrom(agreed, below => ledger.needs(below)), signatures: [signMLDSA65Sync(bea.signingSeed, toSign(agreed))] }, { commandId: 'bea-agrees', keys: [bea.publicKey] })).outcome).toBe('accepted')
    expect([await purse(), await purse(mine(cleo)), (await open()).length]).toEqual([700n, 300n, 1])
    await a.tell()
    await a.it.type('How much', '5')
    expect(await press(a, 'Put money in', ['Household', '5.00 points'], async once => tells(pay({ from: await from(ledger, who[0]), to: at.at, resourceId: unit, amount: 500n }), once))).toBeNull()
    expect(await purse()).toBe(1200n)
  }, 60_000)

  it('trades in a liquidity pool and lets members leave unconditionally (even under dispute)', async () => {
    const market = loadContract('market'), { ada, who, ref, points, gold, app, ledger, does } = await ledgerWith(market)
    const terms = await ledger.terms(), begins = newPool(market.id, who[0]), poolId = begins.asks![0]!.at, share = asset(ref, poolId, { name: 'pool-share', decimals: 2 })
    await does(begins)
    await does(openPool({ at: poolId, program: market.id }, share, await from(ledger, who[0]), [{ resourceId: points.resourceId, amount: 1000n }, { resourceId: gold.resourceId, amount: 1000n }]))

    let pool = poolId
    const world = await ofPool(async () => ({
      accountProgram: ACCOUNTS.id, poolId: pool, poolProgram: market.id,
      assetA: { name: 'points', asset: points.resourceId },
      assetB: { name: 'gold', asset: gold.resourceId },
      people: [{ key: who[0], name: 'Ada' }, { key: who[1], name: 'Bea' }],
    }))({ app, identity: ada }, async () => {})
    closing.push(() => world.close())

    const first = (await world.known())!, work = await workFor(ledger, market.id), it = await Trial.of(poolLean, read(first))
    closing.push(() => it.close())
    const readBook = async () => PoolBook.decode((await ledger.read({ kind: 'state', account: poolId, rowKey: BOOK_KEY }))[0]!)
    const onSheetFirst = async (step: GuardStepResult, title: string): Promise<GuardStepResult> => {
      expect(step).toMatchObject({ kind: 'sheet', sheet: { sentence: { title } } })
      const { id, sentence } = it.guard.pendingSheet!
      return await it.guard.confirm('tab', id, ++it.press, ['sheet', onSheet(sentence)])
    }
    const goes = async (step: GuardStepResult, plan: (once: Uint8Array) => Promise<IntentPlan>): Promise<void> => {
      if (step?.kind !== 'send') throw new Error(`It was not sent: ${JSON.stringify(step)}`)
      const once = newOnce(2)
      expect(toHex(step.sign(once)!)).toBe(bytesOf(terms, await plan(once), once, work))
      expect(await world.send(toHex(once), step.command, step.sign, async () => { throw new Error('local key') })).toBeNull()
      it.frame = await it.guard.answered(step.command, null)
      await it.told(read((await world.known())!))
    }

    // 1. Swap 2.00 points for at least 0.150 gold, which has other decimals, via Guard sheet — byte-for-byte identical to kit/market.ts `trade`
    await it.type('Bring (points)', '2')
    await it.type('Minimum (gold)', '0.15')
    const bookBefore = await readBook()
    await goes(await onSheetFirst(await it.click('Swap'), 'Swap in pool'), async () => trade({ at: poolId, program: market.id }, bookBefore, await from(ledger, who[0]), 0, 200n, 150n))
    const bookAfterSwap = await readBook()
    expect(bookAfterSwap.has[0]).toBe(1200n)
    expect(bookAfterSwap.has[1]!).toBeLessThan(1000n)

    // 2. Under an active equivocation dispute `swap` is halted while `Leave pool` (`always_can_leave`) still works!
    const kDisputed = (await world.known())!
    const stateDisputed = { ...(kDisputed.state as Record<string, unknown>), dispute: 'Committee equivocation at height 9', change: null }
    await it.told(read({ ...kDisputed, state: stateDisputed }))
    const screenTexts = [...it.places.keys()].flatMap(p => textsOf(it.places, p))
    expect(screenTexts).toContain('Ledger equivocation dispute')
    // Swap is disabled under dispute, and says so
    expect(offered(it.places)).not.toContain('Swap')
    await it.type('Bring (points)', '2'); await it.type('Minimum (gold)', '0.15')
    expect([offered(it.places), reasons(it.places)]).toEqual([['Leave pool'], ['Not while this ledger\u2019s signers contradict one another']])
    // Leave pool still opens the Guard sheet and burns all shares to reclaim both reserves!
    const myShares = (await ledger.balances(mine(who[0]))).get(toHex(bookAfterSwap.share))!
    expect(myShares).toBeGreaterThan(0n)
    await goes(await onSheetFirst(await it.click('Leave pool'), 'Leave pool'), async () => leavePool({ at: poolId, program: market.id }, bookAfterSwap, await from(ledger, who[0]), myShares))
    expect(await ledger.read({ kind: 'balance', owner: poolId, resourceId: points.resourceId }, { kind: 'balance', owner: poolId, resourceId: gold.resourceId })).toEqual([0n, 0n])

    // 3. A pool that lets half of it go in a day: leaving waits under the entry's own name, and what is through is collected
    const slower = newPool(market.id, who[0]), slow = { at: slower.asks![0]!.at, program: market.id }, slowShare = asset(ref, slow.at, { name: 'slow-share', decimals: 2 })
    await does(slower)
    await does(openPool(slow, slowShare, await from(ledger, who[0]), [{ resourceId: points.resourceId, amount: 1000n }, { resourceId: gold.resourceId, amount: 1000n }], { ...USUAL_LIMIT, days: 2 }))
    pool = slow.at
    await it.told(read((await world.known())!))
    const slowBook = async () => PoolBook.decode((await ledger.read({ kind: 'state', account: slow.at, rowKey: BOOK_KEY }))[0]!), atFirst = await slowBook()
    const sheet = await it.click('Leave pool')
    expect(JSON.stringify(sheet)).toContain('in turn, within 2 days')
    const left = await onSheetFirst(sheet, 'Leave pool')
    await goes(left, async once => leavePool(slow, atFirst, await from(ledger, who[0]), 1000n, once))
    expect([...it.places.keys()].flatMap(p => textsOf(it.places, p))).toContain('Coming to you')
    expect([offered(it.places).includes('Collect'), (await slowBook()).limit!.lines.map(l => l.through)]).toEqual([false, [500n, 500n]])
    expect(reasons(it.places)).toEqual(['You have no shares in it', 'Nothing of it is through yet'])
    // An app that is told too early that it is through sends what the kit would, and the pool refuses it
    const early = (await world.known())!, state = early.state as { waiting: { ticket: string } }, ticket = fromHex(state.waiting.ticket)
    await it.told(read({ ...early, state: { ...state, waiting: { ...state.waiting, ready: true } } }))
    const step = await onSheetFirst(await it.click('Collect'), 'Collect from pool'), once = newOnce(2), book = await slowBook()
    if (step?.kind !== 'send') throw new Error('It was not sent')
    const waits = PoolTicket.decode((await ledger.read({ kind: 'state', account: slow.at, rowKey: ticketKey(ticket) }))[0]!)
    expect(toHex(step.sign(once)!)).toBe(bytesOf(terms, collect(slow, book, ticket, waits, who[0]), once, work))
    expect(await world.send(toHex(once), step.command, step.sign, async () => { throw new Error('local key') })).toBe('The ledger says no:7')
  }, 60_000)

  it('coordinates a two-ledger deal as one screen act with unconditional timelock reclaim (even under dispute)', async () => {
    const termsMod = loadContract('terms')
    const ada = createLogIdentity(), bea = createLogIdentity(), host = new LogService({ identity: createLogIdentity(), store: new MemoryBytesStore() })
    const order = committeePolicy([ada.publicKeyHex], 1, { quietMs: 0, intervalMs: 0 })
    const genesis = await createLog(host, { creator: ada, finality: order, initialAuthority: admitAs(bea.id, 'writer'), settings: { ...ledgerSettings(order, { domain: 'ledger-a' }), ...ledgerSettings(order, { domain: 'ledger-b' }) } })
    const [appA, appB] = await Promise.all([ada, bea].map(async identity => {
      const app = await LogApplicationSession.open({ genesis, host, identity, store: new MemoryBytesStore(), syncIntervalMs: 0, checkpoints: { trust: 'none', publishEvery: 0 } })
      closing.push(() => app.close()); await app.sync()
      return app
    })) as [LogApplicationSession, LogApplicationSession]
    const who = [ada.publicKey, bea.publicKey].map(principalId) as [Uint8Array, Uint8Array]
    const refA = { logId: fromHex(genesis.logId), domainId: 'ledger-a' }, refB = { logId: fromHex(genesis.logId), domainId: 'ledger-b' }
    const points = asset(refA, who[0], { name: 'points', decimals: 2, supply: 'fixed' }), gold = asset(refB, who[1], { name: 'gold', decimals: 3, supply: 'fixed' })
    const ledgerA = LedgerSession.on(appA, { domain: 'ledger-a', accountProgram: ACCOUNTS.id })
    const ledgerB = LedgerSession.on(appA, { domain: 'ledger-b', accountProgram: ACCOUNTS.id })
    const programs = { ...await loadLedgerPrograms(), contracts: [ACCOUNTS.bytes, termsMod.bytes] }
    await ledgerA.bind(programs, genesisOf({ assets: [points], accounts: [{ owner: mine(who[0]), resourceId: points.resourceId, amount: 5000n }] }))
    await ledgerB.bind(programs, genesisOf({ assets: [gold], accounts: [{ owner: mine(who[1]), resourceId: gold.resourceId, amount: 3000n }] }))
    await appA.sync(); await appB.sync()

    const sideA = { label: 'Ledger A', domain: 'ledger-a', accountProgram: ACCOUNTS.id, termsProgram: termsMod.id, currency: { name: 'points', asset: points.resourceId } }
    const sideB = { label: 'Ledger B', domain: 'ledger-b', accountProgram: ACCOUNTS.id, termsProgram: termsMod.id, currency: { name: 'gold', asset: gold.resourceId } }
    const worldAda = await ofCrossLedger(async () => ({ counterparty: { key: who[1], name: 'Bea' }, meName: 'Ada', giveSide: sideA, getSide: sideB }))({ app: appA, identity: ada }, async () => {})
    const worldBea = await ofCrossLedger(async () => ({ counterparty: { key: who[0], name: 'Ada' }, meName: 'Bea', giveSide: sideB, getSide: sideA }))({ app: appB, identity: bea }, async () => {})
    closing.push(() => worldAda.close(), () => worldBea.close())

    const itAda = await Trial.of(crossLean, read((await worldAda.known())!)), workA = await workFor(ledgerA, termsMod.id), termsA = await ledgerA.terms()
    closing.push(() => itAda.close())
    const confirmSheet = async (it: Trial, button: string, title: string) => {
      const step = await it.click(button)
      expect(step).toMatchObject({ kind: 'sheet', sheet: { sentence: { title } } })
      const { id, sentence } = it.guard.pendingSheet!
      const confirmed = await it.guard.confirm('tab', id, ++it.press, ['sheet', onSheet(sentence)])
      if (confirmed?.kind !== 'send') throw new Error(`Expected send, got ${JSON.stringify(confirmed)}`)
      return confirmed
    }

    // 1. Ada locks 10.00 points on Ledger A for Bea (3 days), expecting 5.000 gold on Ledger B, which has other decimals — exact kit bytes
    await itAda.type('Amount to lock (points)', '10')
    await itAda.type('Expected in return (gold)', '5')
    await itAda.type('Reclaim timeout (days)', '3')
    const lockStep = await confirmSheet(itAda, 'Lock cross-ledger deal', 'Lock cross-ledger deal')
    if (lockStep.kind === 'send') expect(lockStep.command).toEqual(['lock', 1000, 5000, 3])
    const onceLock = newOnce(2)
    const expectedAside = terms.aside(termsMod.id, terms.hold({ owner: mine(who[0]), sum: { resourceId: points.resourceId, amount: 1000n }, to: mine(who[1]), until: terms.forDays(3) }), onceLock)
    expect(toHex(lockStep.sign(onceLock)!)).toBe(bytesOf(termsA, terms.setAside(expectedAside, await from(ledgerA, who[0])), onceLock, workA))
    expect(await worldAda.send(toHex(onceLock), lockStep.command, lockStep.sign, async () => { throw new Error('local key') })).toBeNull()
    itAda.frame = await itAda.guard.answered(lockStep.command, null)
    await appA.sync(); await appB.sync()
    expect((await ledgerA.balances(mine(who[0]))).get(toHex(points.resourceId))).toBe(4000n)

    // 2. Bea sees Ada's hold on her receive leg (Ledger A) and settles it — exact kit `takeAside` bytes
    const ledgerABea = LedgerSession.on(appB, { domain: 'ledger-a', accountProgram: ACCOUNTS.id })
    const itBea = await Trial.of(crossLean, read((await worldBea.known())!)), workABea = await workFor(ledgerABea, termsMod.id), termsABea = await ledgerABea.terms()
    closing.push(() => itBea.close())
    const settleStep = await confirmSheet(itBea, 'Claim counterparty lock', 'Claim counterparty lock')
    const onceSettle = newOnce(3)
    const [lot] = await ledgerABea.lots(mine(who[0]), termsMod.id)
    expect(toHex(settleStep.sign(onceSettle)!)).toBe(bytesOf(termsABea, terms.takeAside(lot!.aside, 1000n, { taker: mine(who[1]), to: mine(who[1]), by: terms.speaking(await from(ledgerABea, who[1])) }), onceSettle, workABea))
    expect(await worldBea.send(toHex(onceSettle), settleStep.command, settleStep.sign, async () => { throw new Error('local key') })).toBeNull()
    await appB.sync(); await appA.sync()
    expect((await ledgerA.balances(mine(who[1]))).get(toHex(points.resourceId))).toBe(1000n)

    // 3. Under an active equivocation dispute on EITHER ledger, `lock` is halted while `Reclaim expired lock` (`always_can_reclaim`) stays open!
    const freshAda = (await worldAda.known())!, rawState = freshAda.state as Record<string, unknown>
    const disputedState = {
      ...rawState,
      getSide: { ...(rawState['getSide'] as Record<string, unknown>), dispute: 'Committee equivocation on Ledger B' },
      giveHold: { id: 'deadbeef01020304', account: toHex(expectedAside.at), much: 400, counterparty: toHex(who[1]), until_: '2026-01-01', expired: true, mine: true },
    }
    await itAda.told(read({ ...freshAda, state: disputedState }))
    expect(offered(itAda.places)).not.toContain('Lock cross-ledger deal')
    expect(offered(itAda.places)).toContain('Reclaim expired lock')
    // One that isn't over yet says when it is, and what was typed says why it can't be set aside
    const standing = { ...disputedState, giveHold: { ...disputedState.giveHold, expired: false, until_: '2027-02-01' }, getSide: rawState['getSide'] as Record<string, never> }
    await itAda.told(read({ ...freshAda, state: standing }))
    await itAda.type('Amount to lock (points)', '40,5'); await itAda.type('Expected in return (gold)', '5'); await itAda.type('Reclaim timeout (days)', '31')
    expect([offered(itAda.places), reasons(itAda.places)]).toEqual([[], ['You have 40.00 points', 'You can have it back after 2027-02-01']])
    await itAda.type('Amount to lock (points)', '4,5')
    expect(reasons(itAda.places)).toContain('It can last for 30 days at most')
    await itAda.told(read({ ...freshAda, state: disputedState }))
    const reclaimStep = await confirmSheet(itAda, 'Reclaim expired lock', 'Reclaim expired lock')
    const onceReclaim = newOnce(4)
    const reclaimDeal = Deal.decode(reclaimStep.sign(onceReclaim)!)
    expect(reclaimDeal.domainId).toBe('ledger-a')
  }, 60_000)
})

describe('an app that nobody trusts', () => {
  it('has to have a proof of what the log asks and of what its user asks, about the same app', async () => {
    const [release, log, own, other, both] = await Promise.all([made('AgentControl.release'), made('AgentControl.spec.json'), made('AgentControl.always_can_stop.spec.json'), made('Pay.spec.json'), checkers()])
    const held = (release: Uint8Array, ...specs: Uint8Array[]) => verifyAlternativeUi({ module: 'AgentControl', release, specs, checkers: both })
    expect((await held(release, log, own)).program).toBe(new TextDecoder().decode(await made('AgentControl.program')))
    // By an author who leaves out that the owner can always stop the agent, and says nothing of it
    const rows = gunzipSync(release).toString().trim().split('\n'), at = rows.findIndex(row => /"str":"always_can_stop"/u.test(row)), id = (JSON.parse(rows[at]!) as { in: number }).in
    const without = new Uint8Array(gzipSync(rows.filter(row => !row.startsWith('{"thm"') || (JSON.parse(row) as { thm: { name: number } }).thm.name !== id).join('\n') + '\n'))
    await held(without, log)
    await expect(held(without, log, own)).rejects.toThrow('missing:AgentControl.always_can_stop')
    await expect(held(release, log, other)).rejects.toThrow()
    await expect(held(release)).rejects.toThrow('Nothing is asked')

    // CrossLedger release must satisfy both its main spec and `always_can_reclaim`
    const [crossRel, crossLog, crossReclaim] = await Promise.all([made('CrossLedger.release'), made('CrossLedger.spec.json'), made('CrossLedger.always_can_reclaim.spec.json')])
    const heldCross = (rel: Uint8Array, ...specs: Uint8Array[]) => verifyAlternativeUi({ module: 'CrossLedger', release: rel, specs, checkers: both })
    expect((await heldCross(crossRel, crossLog, crossReclaim)).program).toBe(new TextDecoder().decode(await made('CrossLedger.program')))
    const crossRows = gunzipSync(crossRel).toString().trim().split('\n'), cat = crossRows.findIndex(row => /"str":"always_can_reclaim"/u.test(row)), cid = (JSON.parse(crossRows[cat]!) as { in: number }).in
    const withoutReclaim = new Uint8Array(gzipSync(crossRows.filter(row => !row.startsWith('{"thm"') || (JSON.parse(row) as { thm: { name: number } }).thm.name !== cid).join('\n') + '\n'))
    await expect(heldCross(withoutReclaim, crossLog, crossReclaim)).rejects.toThrow('missing:CrossLedger.always_can_reclaim')
  }, 180_000)
})

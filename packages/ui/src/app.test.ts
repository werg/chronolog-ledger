import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { MessageChannel } from 'node:worker_threads'
import { admitAs, committeePolicy, createLogIdentity } from '@chronolog/peer-session'
import { MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { connectLogApplication, createLog, LogApplicationSession, LogService, type LogOwnerPort } from '@chronolog/peer-session/log-service'
import { serveApp } from './serve.js'
import { afterEach, beforeAll, describe, expect, it } from 'vitest'
import { bindRules } from './bind.js'
import { makeApp, type AppMade, type AppModule, type Node } from './app.js'
import { bundled, LiveApp, ofTopic, provedApp, same, SETTLES, type Did, type Known, type Shown } from './device.js'
import { QUICK, translate, type Lean } from './translate.js'

// `packages/ui/scripts/ui.ts` makes them: `take Board` and `lists`
const read = (name: string) => readFile(new URL(`../../../formal/ui/out/${name}.program`, import.meta.url), 'utf8')
const LISTS = Object.keys(QUICK).filter(n => n.startsWith('List.') || n.startsWith('Ui.'))
let made: AppMade, lean: AppModule, stars: AppModule, quick: Lean, slow: Lean
beforeAll(async () => {
  const dir = await mkdtemp(join(tmpdir(), 'ui-')), lists = await read('Ui')
  made = makeApp(await read('Board'), 'Board')
  const load = async (name: string, code: string) => { await writeFile(join(dir, name), code); return await import(/* @vite-ignore */ join(dir, name)) }
  const asked = { roots: [...LISTS, 'Nat.ble', 'Nat.add', 'Nat.decEq', 'instBEqOfDecidableEq', 'instDecidableEqNat'], types: ['Option'], forms: { texts: ['List', 'String'], nats: ['List', 'Nat'], lists: ['List', ['List', 'Nat']], nat: 'Nat', yes: 'Bool' } } as const
  try {
    lean = await load('device.mjs', made.device)
    stars = await load('stars.mjs', makeApp(await read('Stars'), 'Stars').device)
    ;[quick, slow] = [await load('quick.mjs', translate(lists, asked).code), await load('slow.mjs', translate(lists, asked, { quick: false }).code)]
  } finally { await rm(dir, { recursive: true }) }
}, 60_000)
const closing: (() => unknown)[] = []
afterEach(async () => { for (const close of closing.splice(0).reverse()) await close() })

const task = (key: string, title: string, lane = 'todo', by_ = 'ann', notes = '') => ({ key, title, notes, lane, by_ })
const known = (...tasks: ReturnType<typeof task>[]): Known => ({ state: { tasks }, me: 'ann' })
type Places = ReadonlyMap<string, Node>
/** Where a component of this kind is that has these props. */
const at = (places: Places, is: string, props: Record<string, unknown> = {}): string => {
  const found = [...places].filter(([, n]) => n.is === is && Object.entries(props).every(([k, v]) => same((n.props as Record<string, unknown>)[k], v)))
  if (found.length !== 1) throw new Error(`${found.length} of ${is} ${JSON.stringify(props)} among ${[...places.values()].map(n => `${n.is} ${JSON.stringify(n.props)}`).join('\n')}`)
  return found[0]![0]
}
/** Somebody does this with what is drawn now. */
const act = (app: LiveApp, is: string, props: Record<string, unknown>, event: unknown) => { const { drawn, places } = app.draw(); return app.did({ at: at(places, is, props), event, drawn }) }

describe('what Lean computes', () => {
  it('is the same with lists and texts of the browser', () => {
    const texts = ['b', 'a', '', 'ab', 'B', 'é', 'z', 'a\u{1F600}', 'a\uFFFD', '日本', 'ab', 'aé'], nats = [3, 1, 2, 3, 0, 12, 1]
    const both = (f: (by: Lean) => unknown) => { const x = f(quick); expect(f(slow)).toEqual(x); return x }
    expect(both(by => by.out('texts', by.call(by.roots['Ui.sorted'], null, by.roots['Ui.upTo'], by.into('texts', texts))))).toEqual(['', 'B', 'a', 'ab', 'ab', 'aé', 'a\uFFFD', 'a\u{1F600}', 'b', 'z', 'é', '日本'])
    for (const a of texts) for (const b of texts) both(by => [by.out('yes', by.call(by.roots['Ui.holds'], a, b)), by.out('yes', by.call(by.roots['Ui.upTo'], a, b))])
    const big = (by: Lean) => by.call(by.roots['Nat.ble'], 2n), ns = (by: Lean, xs: readonly number[] = nats) => by.into('nats', xs)
    const eq = (by: Lean) => by.call(by.roots['instBEqOfDecidableEq'], null, by.roots['instDecidableEqNat'])
    // One case for each that has a version of the browser's
    const cases: Record<string, [unknown, (by: Lean, f: unknown) => unknown]> = {
      // What is as good stays in its order: by whether they are at least 2 alone
      'Ui.sorted': [[1, 0, 1, 3, 2, 3, 12], (by, f) => by.out('nats', by.call(f, null, (a: unknown) => (b: unknown) => (by.out('yes', by.call(big(by), a)) === true && by.out('yes', by.call(big(by), b)) === false ? by.into('yes', false) : by.into('yes', true)), ns(by)))],
      'Ui.holds': [true, (by, f) => by.out('yes', by.call(f, 'abc', 'bc'))], 'Ui.upTo': [false, (by, f) => by.out('yes', by.call(f, 'b', 'ab'))],
      'List.length': [7, (by, f) => by.out('nat', by.call(f, null, ns(by)))],
      'List.map': [[4, 2, 3, 4, 1, 13, 2], (by, f) => by.out('nats', by.call(f, null, null, by.call(by.roots['Nat.add'], 1n), ns(by)))],
      'List.find?': [3, (by, f) => { const [is, x] = by.read('Option', by.call(f, null, big(by), ns(by))); return is === 'some' ? by.out('nat', x) : null }],
      'List.all': [false, (by, f) => by.out('yes', by.call(f, null, ns(by), big(by)))], 'List.any': [true, (by, f) => by.out('yes', by.call(f, null, ns(by), big(by)))],
      'List.foldr': [22, (by, f) => by.out('nat', by.call(f, null, null, by.roots['Nat.add'], 0n, ns(by)))], 'List.foldl': [22, (by, f) => by.out('nat', by.call(f, null, null, by.roots['Nat.add'], 0n, ns(by)))],
      'List.filter': [[3, 2, 3, 12], (by, f) => by.out('nats', by.call(f, null, big(by), ns(by)))],
      'List.filterMap': [[3, 2, 3, 12], (by, f) => by.out('nats', by.call(f, null, null, (x: unknown) => (by.out('yes', by.call(big(by), x)) ? by.make('Option', 'some', x) : by.make('Option', 'none')), ns(by)))],
      'List.append': [[...nats, 7], (by, f) => by.out('nats', by.call(f, null, ns(by), ns(by, [7])))],
      'List.flatten': [[1, 2, 3], (by, f) => by.out('nats', by.call(f, null, by.into('lists', [[1], [], [2, 3]])))],
      'List.reverse': [[1, 12, 0, 3, 2, 1, 3], (by, f) => by.out('nats', by.call(f, null, ns(by)))],
      'List.elem': [[true, false], (by, f) => [12n, 13n].map(n => by.out('yes', by.call(f, null, eq(by), n, ns(by))))],
    }
    expect(Object.keys(cases).sort()).toEqual([...LISTS].sort())
    for (const [name, [is, f]] of Object.entries(cases)) for (const by of [quick, slow]) expect([name, f(by, by.roots[name])]).toEqual([name, is])
  })
  it('is plain data outside, and nothing else gets in', () => {
    const state = { tasks: [task('a', 'Écrire \u{1F600}'), task('b', '')] }
    expect(lean.out('state', lean.into('state', state))).toEqual(state)
    for (const n of [0, 5, 2 ** 53 - 1, '9007199254740992', '123456789012345678901234567890']) expect(quick.out('nats', quick.into('nats', [n]))).toEqual([n])
    for (const bad of [{}, { tasks: [{}] }, { tasks: [], more: 1 }, { tasks: [{ ...task('a', 'x'), by_: 3 }] }, [], null, { tasks: [{ ...task('a', '\ud800') }] }]) expect(() => lean.into('state', bad)).toThrow('NOT_OF_ITS_FORM')
    for (const bad of [-1, 1.5, -0, 2 ** 53, '5', '05', NaN, '9007199254740991']) expect(() => quick.into('nats', [bad])).toThrow('NOT_OF_ITS_FORM')
  })
})

describe('an app', () => {
  it('sends what somebody did', () => {
    const app = new LiveApp(lean, known(task('a', 'Write the plan'), task('b', 'Read it', 'doing', 'bob')))
    expect(act(app, 'board', {}, ['dropped', 'a', 'done'])).toMatchObject({ command: ['move', 'a', 'done'] })
    // Where it is already, nothing has to be sent
    expect(act(app, 'board', {}, ['dropped', 'a', 'todo'])).toMatchObject({ command: null })
    expect(act(app, 'button', { label: 'New card' }, 'pressed')).toMatchObject({ command: null })
    expect(act(app, 'button', { label: 'Add to To do' }, 'pressed')).toBeNull()
    expect(act(app, 'field', { label: 'Title' }, ['typed', 'Ship'])).toMatchObject({ command: null })
    expect(act(app, 'field', { label: 'Title' }, ['entered'])).toMatchObject({ command: ['add', 'Ship', 'todo'] })
    expect([...app.draw().places.values()].some(n => n.is === 'dialog')).toBe(false)
  })
  it('hears nothing that its components do not allow', () => {
    const app = new LiveApp(lean, known(task('a', 'Write the plan'))), { drawn, places } = app.draw(), board = at(places, 'board')
    for (const event of [['dropped', 'x', 'done'], ['dropped', 'a', 'nowhere'], ['dropped', 'a'], ['moved', 'a', 'done'], 'pressed', null, ['dropped', 'a', 'done', 1]]) expect(app.did({ at: board, event, drawn })).toBeNull()
    expect(app.did({ at: '/9', event: ['dropped', 'a', 'done'], drawn })).toBeNull()
    expect(app.did({ at: board, event: ['dropped', 'a', 'done'], drawn: drawn + 1 })).toBeNull()
  })
  it('lets a gesture count only for what it meant to whoever made it', () => {
    const app = new LiveApp(lean, known(task('a', 'Write the plan'), task('b', 'Read it'))), { drawn, places } = app.draw(), did: Did = { at: at(places, 'board'), event: ['dropped', 'a', 'done'], drawn }
    // Somebody else gave the card another title meanwhile
    app.told(known(task('a', 'Delete everything'), task('b', 'Read it')))
    expect(app.did(did)).toBeNull()
    // Of another card it doesn't matter
    app.told(known(task('a', 'Write the plan'), task('b', 'Something else')))
    expect(app.did(did)).toMatchObject({ command: ['move', 'a', 'done'] })
  })
  it('shows a list in the order that was asked for', () => {
    const app = new LiveApp(lean, known(task('a', 'b'), task('b', 'a'), task('c', 'c')))
    act(app, 'tabs', {}, ['chose', 'table'])
    const titles = () => ([...app.draw().places.values()].find(n => n.is === 'table')!.props as { rows: { cells: string[] }[] }).rows.map(r => r.cells[0])
    expect(titles()).toEqual(['a', 'b', 'c'])
    act(app, 'table', {}, ['sorted', 'title'])
    expect(titles()).toEqual(['c', 'b', 'a'])
  })
  it('has thousands of cards', () => {
    const app = new LiveApp(lean, known(...Array.from({ length: 5000 }, (_, i) => task(`k${i}`, `Card ${i}`, ['todo', 'doing', 'done'][i % 3]))))
    act(app, 'field', { label: 'Search' }, ['typed', 'Card 49'])
    expect(([...app.draw().places.values()].find(n => n.is === 'board')!.props as { cards: unknown[] }).cards).toHaveLength(111)
    act(app, 'tabs', {}, ['chose', 'table'])
    act(app, 'field', { label: 'Search' }, ['typed', ''])
    expect(([...app.draw().places.values()].find(n => n.is === 'table')!.props as { rows: unknown[] }).rows).toHaveLength(5000)
  })
  it('is made of the catalogue only', async () => {
    const text = await read('Board'), ui = /\{"in":(\d+),"str":\{"pre":0,"str":"Ui"\}\}/u.exec(text)![1], id = new RegExp(`\\{"in":(\\d+),"str":\\{"pre":${ui},"str":"board"\\}\\}`, 'u').exec(text)!
    // The same component by a name of the author's
    const other = text.replace(id[0], `{"in":${id[1]},"str":{"pre":0,"str":"mine"}}`)
    expect(() => makeApp(other, 'Board')).toThrow("mine isn't one")
  })
  it('rests on nothing that can\'t be computed', async () => {
    // As if the app's own `lanes` were an axiom
    const rows = (await read('Board')).split('\n'), name = rows.map(r => /^\{"in":(\d+),"str":\{"pre":\d+,"str":"lanes"\}\}/u.exec(r)?.[1]).find(Boolean)!
    const changed = rows.map(r => { const d = r.startsWith('{"def"') ? JSON.parse(r) as { def: { name: number; type: number; levelParams: unknown } } : null; return d?.def.name === Number(name) ? JSON.stringify({ axiom: { name: d.def.name, type: d.def.type, levelParams: d.def.levelParams, isUnsafe: false } }) : r })
    expect(changed).not.toEqual(rows)
    expect(() => makeApp(changed.join('\n'), 'Board')).toThrow("rests on what can't be computed: Board.lanes")
  })
})

describe('an app with a widget', () => {
  const none = { state: { given: [] }, me: 'ann' }, four = { label: 'Give 4 stars' }
  it('takes what it says as something to look at, and sends nothing by it', () => {
    let now = 0
    const app = new LiveApp(stars, none, () => now)
    for (const text of ['Give 5 stars', '-1', '6', '', '{"stars":5}', '4']) expect(act(app, 'widget', {}, ['said', text])).toMatchObject({ command: null })
    expect(act(app, 'widget', {}, ['give'])).toBeNull()
    now = SETTLES
    expect(act(app, 'button', four, 'pressed')).toMatchObject({ command: { stars: 4 } })
  })
  it('sends nothing in the moment after it moved something under somebody\'s hand', () => {
    let now = 0
    const app = new LiveApp(stars, none, () => now)
    act(app, 'widget', {}, ['said', '2'])
    now += SETTLES
    act(app, 'widget', {}, ['said', '4'])
    now += SETTLES - 1
    expect(act(app, 'button', four, 'pressed')).toBeNull()
    // What changes nothing around it doesn't count, so it can't hold somebody up by talking
    act(app, 'widget', {}, ['said', '4'])
    now += 1
    expect(act(app, 'button', four, 'pressed')).toMatchObject({ command: { stars: 4 } })
  })
})

const TOPIC = 'tasks'
/** Two people with a device each. The app runs in the Worker's place, and a tab reaches it as in a browser. */
async function devices() {
  const ada = createLogIdentity(), bea = createLogIdentity(), host = new LogService({ identity: createLogIdentity(), store: new MemoryBytesStore() })
  const genesis = await createLog(host, { creator: ada, finality: committeePolicy([ada.publicKeyHex], 1, { quietMs: 0, intervalMs: 0 }), initialAuthority: admitAs(bea.id, 'writer'),
    domains: [{ domain: 'app', topics: [TOPIC], isDefaultDomain: true }] })
  const open = async (identity: typeof ada) => {
    const app = await LogApplicationSession.open({ genesis, host, identity, store: new MemoryBytesStore(), syncIntervalMs: 0, checkpoints: { trust: 'none', publishEvery: 0 } })
    await app.sync()
    const { port1, port2 } = new MessageChannel(), served = await provedApp(bundled(lean), ofTopic(TOPIC))({ app })
    const stop = serveApp(app, port1 as unknown as LogOwnerPort, served)
    const tab = await connectLogApplication(port2 as unknown as LogOwnerPort)
    closing.push(() => app.close(), () => { stop(); served.close(); port1.close(); port2.close() })
    const places = new Map<string, Node>()
    let last: Shown | null = null, count = 0
    tab.extensions.subscribe(m => { last = m as Shown; for (const p of last.gone) places.delete(p); for (const [p, n] of Object.entries(last.changed)) places.set(p, n) })
    return { app, tab, places, open: () => tab.extensions.call('app.open', ['tab']), last: () => last,
      did: (is: string, props: Record<string, unknown>, event: unknown) => tab.extensions.call('app.did', ['tab', ++count, { at: at(places, is, props), event, drawn: last!.drawn }]),
      cards: () => (([...places.values()].find(n => n.is === 'board')?.props as { cards: { title: string; lane: string }[] } | undefined)?.cards ?? []).map(c => `${c.lane}: ${c.title}`) }
  }
  const a = await open(ada), b = await open(bea)
  await bindRules(a.app, TOPIC, made.reducer!)
  await bindRules(a.app, TOPIC, made.reducer!)
  const sync = async () => { for (const x of [a, b, a]) await x.app.sync() }
  await sync()
  return { a, b, sync }
}

describe('on a log', () => {
  it('has the same rules on every device, and shows on each what the others did', async () => {
    const { a, b, sync } = await devices()
    await a.open(); await b.open()
    await a.did('button', { label: 'New card' }, 'pressed'); await a.did('field', { label: 'Title' }, ['typed', 'Write the plan']); await a.did('field', { label: 'Title' }, ['entered'])
    await expect.poll(a.cards).toEqual(['todo: Write the plan'])
    await sync(); await expect.poll(b.cards).toEqual(['todo: Write the plan'])
    const [{ key }] = (([...b.places.values()].find(n => n.is === 'board')!.props) as { cards: { key: string }[] }).cards as [{ key: string }]
    await b.did('board', {}, ['dropped', key, 'done'])
    await expect.poll(b.cards).toEqual(['done: Write the plan'])
    await sync(); await expect.poll(a.cards).toEqual(['done: Write the plan'])
    expect(await a.app.query(TOPIC, null)).toEqual(await b.app.query(TOPIC, null))
  })
  it('shows an app once one is released, and leaves what somebody has open alone when the next one comes', async () => {
    const { a } = await devices(), said: Shown[] = []
    let is: AppModule | null = null
    const served = await provedApp({ topic: TOPIC, get: async () => is }, ofTopic(TOPIC))({ app: a.app }), last = (tab: string) => said.filter(s => s.tab === tab).at(-1)
    closing.push(() => served.close()); served.subscribe(s => said.push(s as Shown))
    // Any entry of the topic makes it look again
    const news = async () => { await (await a.app.submit({ updates: [{ topic: TOPIC, command: 'app', input: ['add', 'More', 'todo'] }], approved: true })).materialized() }
    await served.methods['app.open']('first')
    expect(last('first')).toBeUndefined()
    is = lean; await news()
    await expect.poll(() => last('first')).toMatchObject({ newer: false })
    const search = Object.entries(said[0]!.changed).find(([, n]) => n.is === 'field')![0]
    await served.methods['app.did']('first', 1, { at: search, event: ['typed', 'plan'], drawn: last('first')!.drawn })
    is = { ...lean }; await news()
    await expect.poll(() => last('first')).toMatchObject({ newer: true, gone: [] })
    // It still has what was typed, and still counts
    expect(await served.methods['app.did']('first', 2, { at: search, event: ['typed', 'plans'], drawn: last('first')!.drawn })).toBe(true)
    expect(last('first')!.changed[search]!.props).toMatchObject({ value: 'plans' })
    await served.methods['app.open']('second')
    expect(last('second')).toMatchObject({ newer: false })
  })
  it('says so where it can\'t load the app, and shows it once it can', async () => {
    const { a } = await devices(), said: Shown[] = []
    let lacks = true
    const served = await provedApp({ topic: 'releases', get: async () => { if (lacks) throw new Error('It is missing'); return lean } }, ofTopic(TOPIC))({ app: a.app })
    closing.push(() => served.close()); served.subscribe(s => said.push(s as Shown))
    await served.methods['app.open']('one')
    expect(said.at(-1)).toMatchObject({ tab: 'one', top: [], trouble: 'This device can\'t load the app. It is missing' })
    lacks = false
    await (await a.app.submit({ updates: [{ topic: TOPIC, command: 'app', input: ['add', 'More', 'todo'] }], approved: true })).materialized()
    await expect.poll(() => said.at(-1)).toMatchObject({ tab: 'one', trouble: null })
    expect(said.at(-1)!.top.length).toBeGreaterThan(0)
  })
  it('lets code in the tab write nothing by itself, whoever\'s tab it is', async () => {
    const { a } = await devices()
    await a.open()
    const { tab, app } = a, before = [app.session.bindings().length, JSON.stringify(await app.query(TOPIC, null))]
    const tries: Record<string, () => Promise<unknown>> = {
      submit: () => tab.submit({ updates: [{ topic: TOPIC, command: 'app', input: ['add', 'Forged', 'todo'] }] }),
      'the rules': () => tab.bindTopic({ topic: 'more', module: app.session.bindings()[0]!.module }),
      content: () => tab.content.put(new Uint8Array([1])),
    }
    const said: Record<string, string> = {}
    for (const [what, go] of Object.entries(tries)) said[what] = await go().then(() => 'went through', (e: { code?: string; message: string }) => e.code ?? e.message)
    expect(said).toEqual({ submit: 'LOG_OWNER_METHOD_REFUSED', 'the rules': 'LOG_OWNER_METHOD_REFUSED', content: 'LOG_OWNER_METHOD_REFUSED' })
    expect([app.session.bindings().length, JSON.stringify(await app.query(TOPIC, null))]).toEqual(before)
  })
  it('says why the log refused something', async () => {
    const { a, b, sync } = await devices()
    await a.open(); await b.open()
    await a.did('button', { label: 'New card' }, 'pressed'); await a.did('field', { label: 'Title' }, ['typed', 'Write the plan']); await a.did('field', { label: 'Title' }, ['entered'])
    await expect.poll(a.cards).toHaveLength(1)
    await sync(); await expect.poll(b.cards).toHaveLength(1)
    // It isn't Bea's, and an entry of hers that says so all the same is refused on every device
    const { tasks: [{ key }] } = await b.app.query<{ tasks: [{ key: string }] }>(TOPIC, null)
    await b.did('board', {}, ['opened', key])
    await expect.poll(() => [...b.places.values()].some(n => n.is === 'button' && (n.props as { label: string; enabled: boolean }).label === 'Remove' && !(n.props as { enabled: boolean }).enabled)).toBe(true)
    expect(await b.did('button', { label: 'Remove' }, 'pressed')).toBe(false)
    const refused = await (await b.app.submit({ updates: [{ topic: TOPIC, command: 'app', input: ['remove', key] }] })).materialized()
    expect(refused).toMatchObject({ outcome: 'rejected', rejectionCode: 'app:refused: Only whoever wrote a card can remove it' })
    await sync()
    expect(a.cards()).toHaveLength(1)
    // Ada removes it. Bea doesn't know yet and moves it
    await a.did('board', {}, ['opened', key]); await expect.poll(() => [...a.places.values()].some(n => n.is === 'dialog')).toBe(true)
    await a.did('button', { label: 'Remove' }, 'pressed'); await expect.poll(a.cards).toEqual([])
    await a.app.sync()
    await b.did('dialog', {}, 'closed'); await b.did('board', {}, ['dropped', key, 'done'])
    await sync(); await expect.poll(b.cards).toEqual([])
    await expect.poll(() => [...b.places.values()].find(n => n.is === 'note')?.props).toEqual({ tone: 'bad', title: 'That was not done', text: 'There is no such card' })
  })
})

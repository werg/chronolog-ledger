import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { MessageChannel } from 'node:worker_threads'
import { admitAs, committeePolicy, createLogIdentity } from '@chronolog/peer-session'
import { MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { connectLogApplication, createLog, LogApplicationSession, LogService, type LogOwnerPort } from '@chronolog/peer-session/log-service'
import { afterEach, beforeAll, describe, expect, it } from 'vitest'
import { makeApp, type AppMade, type AppModule, type Event, type Inside, type Node } from './app.js'
import { bindRules } from './bind.js'
import { bundled, LiveApp, ofTopic, provedApp, type Did, type Known, type Shown } from './device.js'
import { CommandGuard } from './guard.js'
import { localVerified, verifyAlternativeUi } from './local-verify.js'
import { serveApp } from './serve.js'
import { QUICK, translate, type Lean } from './translate.js'
import { createAppWorkerHost, serveGuardPort } from './workers.js'

const read = (name: string) => readFile(new URL(`../../../formal/ui/out/${name}.program`, import.meta.url), 'utf8')
const readBytes = async (name: string) => new Uint8Array(await readFile(new URL(`../../../formal/ui/out/${name}`, import.meta.url)))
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
  if (node.sending) {
    out.push(node.sending.sentence.title)
    if (node.sending.sentence.confirm) out.push(node.sending.sentence.confirm)
  }
  return out
}

const find = (places: Places, el: string, match: (n: Node, txt: string[]) => boolean = () => true): string => {
  const found = [...places].filter(([at, n]) => n.el === el && match(n, textsOf(places, at)))
  if (found.length === 0) throw new Error(`no ${el} among ${[...places.values()].map(n => n.el).join(', ')}`)
  return found[0]![0]
}

const act = (app: LiveApp, el: string, name: string, event: Event, match?: (n: Node, txt: string[]) => boolean, seen?: string[]) => {
  const { drawn, places } = app.draw(), at = find(places, el, match)
  const words = seen ?? textsOf(places, at)
  return app.did({ at, name, event, drawn, seen: words })
}

describe('what Lean computes', () => {
  it('is the same with lists and texts of the browser', () => {
    const texts = ['b', 'a', '', 'ab', 'B', 'é', 'z', 'a\u{1F600}', 'a\uFFFD', '日本', 'ab', 'aé'], nats = [3, 1, 2, 3, 0, 12, 1]
    const both = (f: (by: Lean) => unknown) => { const x = f(quick); expect(f(slow)).toEqual(x); return x }
    expect(both(by => by.out('texts', by.call(by.roots['Ui.sorted'], null, by.roots['Ui.upTo'], by.into('texts', texts))))).toEqual(['', 'B', 'a', 'ab', 'ab', 'aé', 'a\uFFFD', 'a\u{1F600}', 'b', 'z', 'é', '日本'])
    for (const a of texts) for (const b of texts) both(by => [by.out('yes', by.call(by.roots['Ui.holds'], a, b)), by.out('yes', by.call(by.roots['Ui.upTo'], a, b))])
    const big = (by: Lean) => by.call(by.roots['Nat.ble'], 2n), ns = (by: Lean, xs: readonly number[] = nats) => by.into('nats', xs)
    const eq = (by: Lean) => by.call(by.roots['instBEqOfDecidableEq'], null, by.roots['instDecidableEqNat'])
    const cases: Record<string, [unknown, (by: Lean, f: unknown) => unknown]> = {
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

describe('the Guard and sending places (Spec 19)', () => {
  it('fills sending places from means and enforces preconditions + visibility', () => {
    const app = new LiveApp(lean, known(task('a', 'Write the plan'), task('b', 'Read it', 'doing', 'bob')))
    // Dragging a card sends `move` with its expectedTitle precondition
    expect(act(app, 'DragArea', 'onMove', ['moves', 'a', 'done'], undefined, ['Write the plan', 'Done'])).toMatchObject({ kind: 'send', command: ['move', 'a', 'Write the plan', 'done'] })
    // Dropping in the same lane emits nothing
    expect(act(app, 'DragArea', 'onMove', ['moves', 'a', 'todo'], undefined, ['Write the plan', 'To do'])).toBeNull()
    // Opening New card dialog is purely local
    expect(act(app, 'Button', 'onClick', ['here'], (_, t) => t.includes('New card'))).toEqual({ kind: 'local' })
    // Disabled Add button cannot fire
    expect(act(app, 'Button', 'onClick', ['here'], (_, t) => t.includes('Add to To do'))).toBeNull()
    // Typing title is local
    expect(act(app, 'TextField', 'onChange', ['tells', ['text', 'Ship']], n => n.is.says.some(([k, v]) => k === 'label' && v === 'Title'))).toEqual({ kind: 'local' })
    // Sending place is pre-filled from `means`
    const addNode = [...app.draw().places.values()].find(n => n.sending?.kind === 'form' && n.sending.sentence.confirm === 'Add to To do')
    expect(addNode?.sending?.sentence).toMatchObject({ kind: 'form', title: 'New card', confirm: 'Add to To do' })
    // If the button text wasn't readable, the Guard refuses with `unread`
    expect(act(app, 'Button', 'onClick', ['here'], n => n.sending?.sentence.confirm === 'Add to To do', ['Cancel'])).toEqual({ kind: 'unread', unread: ['Add to To do'] })
    // When readable, it sends and closes the dialog
    expect(act(app, 'Button', 'onClick', ['here'], n => n.sending?.sentence.confirm === 'Add to To do', ['Add to To do'])).toMatchObject({ kind: 'send', command: ['add', 'Ship', 'todo'] })
    expect([...app.draw().places.values()].some(n => n.el === 'Dialog' && !n.is.shut)).toBe(false)
  })

  it('enforces one-gesture-one-command and rejects stale gestures when state changes', () => {
    const app = new LiveApp(lean, known(task('a', 'Write the plan'), task('b', 'Read it')))
    const { drawn, places } = app.draw(), area = find(places, 'DragArea')
    const did: Did = { at: area, name: 'onMove', event: ['moves', 'a', 'done'], drawn, seen: ['Write the plan', 'Done'] }
    // Bob rewrites the card title meanwhile -> Guard rejects as stale because `means` changed
    app.told(known(task('a', 'Delete everything'), task('b', 'Read it')))
    expect(app.did(did, 't1', 7)).toBeNull()
    // Re-restoring card 'a' allows it once, and reusing gestureId 7 is refused (one-gesture-one-command)
    app.told(known(task('a', 'Write the plan'), task('b', 'Other')))
    expect(app.did(did, 't1', 7)).toMatchObject({ kind: 'send', command: ['move', 'a', 'Write the plan', 'done'] })
    expect(app.did(did, 't1', 7)).toBeNull()
  })

  it('supports Tier-1 external UI proposals via Guard Top-Layer confirmation sheets', () => {
    const guard = new CommandGuard(lean)
    const k = known(task('a', 'Old draft'))
    const sheet = guard.proposeExternal('ext', k, ['remove', 'a', 'Old draft'], 1)
    expect(sheet?.sentence).toMatchObject({ kind: 'sheet', title: 'Remove Old draft', confirm: 'Remove Old draft' })
    // Unread sheet cannot be confirmed
    expect(guard.confirmSheet({ tab: 'ext', sheetId: sheet!.id, gestureId: 1, current: k, seenWords: ['Wrong'] })).toMatchObject({ ok: false, reason: 'unread' })
    // Confirming with all rendered fields succeeds
    const sheet2 = guard.proposeExternal('ext', k, ['remove', 'a', 'Old draft'], 1)!
    expect(guard.confirmSheet({ tab: 'ext', sheetId: sheet2.id, gestureId: 2, current: k, seenWords: ['Remove Old draft', 'ID', 'a'] })).toMatchObject({ ok: true, command: ['remove', 'a', 'Old draft'] })
  })

  it('runs App Worker and Guard Worker separated over a MessageChannel', async () => {
    const { port1, port2 } = new MessageChannel()
    closing.push(() => { port1.close(); port2.close() })
    const approved: unknown[] = []
    serveGuardPort(stars, port1 as unknown as MessagePort, async (_tab, cmd) => { approved.push(cmd) })
    const shown: Shown[] = []
    const host = createAppWorkerHost(stars, { state: { given: [] }, me: 'ann' }, port2 as unknown as MessagePort, s => shown.push(s))
    host.open('tab1')
    const places1 = new Map(Object.entries(shown.at(-1)!.changed))
    const ratingAt = find(places1, 'Rating')
    expect(await host.did('tab1', 1, { at: ratingAt, name: 'onChange', event: ['tells', ['num', 4, 0]], drawn: shown.at(-1)!.drawn, seen: ['Stars'] })).toBe(true)
    const places2 = new Map(Object.entries(shown.at(-1)!.changed))
    const btnAt = find(places2, 'Button', n => n.sending?.sentence.title === 'Give 4 stars')
    expect(await host.did('tab1', 2, { at: btnAt, name: 'onClick', event: ['here'], drawn: shown.at(-1)!.drawn, seen: ['Give 4 stars'] })).toBe(true)
    expect(approved).toEqual([{ stars: 4 }])
  })

  it('verifies alternative UIs locally on the device without needing publisher rights', async () => {
    let secondRan = false
    const verified = await verifyAlternativeUi({
      module: 'Board',
      release: await readBytes('Board.release'),
      spec: await readBytes('Board.spec.json'),
      secondaryChecker: { name: 'secondary-test', check: async () => { secondRan = true } },
    })
    expect(secondRan).toBe(true)
    expect(verified.checkers).toEqual(['lean-program.wasm', 'secondary-test'])
    expect(verified.releaseHash).toMatch(/^sha256-[0-9a-f]{64}$/u)
    const src = localVerified(verified, async code => ({ code }) as unknown as AppModule)
    expect(((await src.get(null as never)) as unknown as { code: string }).code).toBe(verified.code)
  }, 60_000)

  it('rests on nothing that can\'t be computed', async () => {
    const rows = (await read('Board')).split('\n'), name = rows.map(r => /^\{"in":(\d+),"str":\{"pre":\d+,"str":"lanes"\}\}/u.exec(r)?.[1]).find(Boolean)!
    const changed = rows.map(r => { const d = r.startsWith('{"def"') ? JSON.parse(r) as { def: { name: number; type: number; levelParams: unknown } } : null; return d?.def.name === Number(name) ? JSON.stringify({ axiom: { name: d.def.name, type: d.def.type, levelParams: d.def.levelParams, isUnsafe: false } }) : r })
    expect(() => makeApp(changed.join('\n'), 'Board')).toThrow("rests on what can't be computed: Board.lanes")
  })
})

describe('an app that takes stars', () => {
  it('sends what the Guard fills on its button, and nothing as stars are chosen', () => {
    const app = new LiveApp(stars, { state: { given: [] }, me: 'ann' })
    expect(act(app, 'Rating', 'onChange', ['tells', ['num', 4, 0]])).toEqual({ kind: 'local' })
    expect(act(app, 'Button', 'onClick', ['here'], n => n.sending?.sentence.title === 'Give 4 stars', ['Give 4 stars'])).toMatchObject({ kind: 'send', command: { stars: 4 } })
  })
})

const TOPIC = 'tasks'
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
    return {
      app, tab, places, open: () => tab.extensions.call('app.open', ['tab']), last: () => last,
      did: (el: string, name: string, event: Event, match?: (n: Node, txt: string[]) => boolean, seen?: string[]) => {
        const at = find(places, el, match)
        return tab.extensions.call('app.did', ['tab', ++count, { at, name, event, drawn: last!.drawn, seen: seen ?? textsOf(places, at) }])
      },
      tasks: async () => ((await app.query<{ tasks: { key: string; title: string; lane: string }[] }>(TOPIC, null)).tasks).map(c => `${c.lane}: ${c.title}`),
    }
  }
  const a = await open(ada), b = await open(bea)
  await bindRules(a.app, TOPIC, made.reducer!)
  const sync = async () => { for (const x of [a, b, a]) await x.app.sync() }
  await sync()
  return { a, b, sync }
}

describe('on a log', () => {
  it('has the same rules on every device, and refuses post-click races via preconditions', async () => {
    const { a, b, sync } = await devices()
    await a.open(); await b.open()
    await a.did('Button', 'onClick', ['here'], (_, t) => t.includes('New card'))
    await a.did('TextField', 'onChange', ['tells', ['text', 'Old draft']], n => n.is.says.some(([k, v]) => k === 'label' && v === 'Title'))
    await a.did('Button', 'onClick', ['here'], n => n.sending?.sentence.confirm === 'Add to To do', ['Add to To do'])
    await expect.poll(a.tasks).toEqual(['todo: Old draft'])
    await sync(); await expect.poll(b.tasks).toEqual(['todo: Old draft'])
    const [{ key }] = (await a.app.query<{ tasks: [{ key: string }] }>(TOPIC, null)).tasks
    // Bob rewrites "Old draft" -> "Contract for Monday"
    const rewrite = await (await b.app.submit({ updates: [{ topic: TOPIC, command: 'app', input: ['write', key, 'Old draft', 'Contract for Monday', ''] }] })).materialized()
    expect(rewrite.outcome).toBe('accepted')
    await sync()
    // Ann's stale delete of "Old draft" is refused by `apply` because the card's title changed!
    const staleRemove = await (await a.app.submit({ updates: [{ topic: TOPIC, command: 'app', input: ['remove', key, 'Old draft'] }] })).materialized()
    expect(staleRemove).toMatchObject({ outcome: 'rejected', rejectionCode: 'app:refused: This card was changed before your edit arrived' })
    await expect.poll(a.tasks).toEqual(['todo: Contract for Monday'])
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
})

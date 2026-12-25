import { readFile } from 'node:fs/promises'
import { gunzipSync, gzipSync } from 'node:zlib'
import { admitAs, committeePolicy, createLogIdentity, generateEpochKey, groupEpoch } from '@chronolog/peer-session'
import { MemoryBytesStore, parseCasRef } from '@chronolog/peer-session/kernel'
import { createLog, LogApplicationSession, LogService } from '@chronolog/peer-session/log-service'
import { afterEach, beforeAll, describe, expect, it } from 'vitest'
import { makeApp, type AppModule } from './app.js'
import { checker } from './lean.js'
import { bindReleases, release, released } from './release.js'

// `packages/ui/scripts/ui.ts` makes them: `spec Board`, then `release Board` and `take Board`
const made = async (name: string) => new Uint8Array(await readFile(new URL(`../../../formal/ui/out/${name}`, import.meta.url)))
type Row = Record<string, any>
let good: Uint8Array, spec: Uint8Array, program: string, wasm: Uint8Array
beforeAll(async () => { [good, spec, wasm] = [await made('Board.release'), await made('Board.spec.json'), await checker()]; program = new TextDecoder().decode(await made('Board.program')) })
const closing: (() => unknown)[] = []
afterEach(async () => { for (const close of closing.splice(0).reverse()) await close() })

/** The release with something else in it, by somebody who can write whatever they like. */
function forged(change: (rows: Row[], id: (name: string) => number, of: (kind: string, name: string) => Row) => void): Uint8Array {
  const rows = gunzipSync(good).toString().split('\n').filter(Boolean).map(l => JSON.parse(l) as Row), names = [''], ids = new Map<string, number>()
  for (const r of rows) if (r['in'] !== undefined) { const n = r['str'] ?? r['num']; ids.set(names[r['in']] = (n.pre === 0 ? '' : `${names[n.pre]}.`) + (n.str ?? n.i), r['in']) }
  const id = (name: string) => ids.get(name) ?? (() => { throw new Error(`${name} isn't in the release`) })()
  change(rows, id, (kind, name) => rows.find(r => r[kind]?.name === id(name))!)
  return new Uint8Array(gzipSync(`${rows.map(r => JSON.stringify(r)).join('\n')}\n`))
}
/** Puts a row at the end, where everything that it may name has been said, with something else in it. */
const last = (rows: Row[], row: Row, kind: string, to: Row) => { rows.splice(rows.indexOf(row), 1); rows.push({ [kind]: { ...row[kind], ...to } }) }

async function log() {
  const people = [createLogIdentity(), createLogIdentity()] as const, host = new LogService({ identity: createLogIdentity(), store: new MemoryBytesStore() })
  const genesis = await createLog(host, { creator: people[0], finality: committeePolicy([people[0].publicKeyHex], 1, { quietMs: 0, intervalMs: 0 }), initialAuthority: admitAs(people[1].id, 'writer'), domains: [{ domain: 'app', topics: ['app'], isDefaultDomain: true }] })
  const [ann, ben] = await Promise.all(people.map(async identity => {
    const app = await LogApplicationSession.open({ genesis, host, identity, store: new MemoryBytesStore(), checkpoints: { trust: 'none', publishEvery: 0 } })
    closing.push(() => app.close())
    return app
  })) as [LogApplicationSession, LogApplicationSession]
  await ann.sync(); await bindReleases(ann, 'app', wasm, spec); await ann.sync(); await ben.sync()
  return { ann, ben }
}
/** A log that only its members can read. A device opened by `open` goes by the states that an administrator signed. */
async function sealed() {
  const ann = createLogIdentity(), group = '7'.repeat(64), key = generateEpochKey(), host = new LogService({ identity: createLogIdentity(), store: new MemoryBytesStore() })
  const genesis = await createLog(host, { creator: ann, finality: committeePolicy([ann.publicKeyHex], 1, { quietMs: 0, intervalMs: 0 }), initialGroups: [groupEpoch(group, key)],
    domains: [{ domain: 'app', topics: ['app'], isDefaultDomain: true, privacy: { content: { group } } }] })
  const open = async () => {
    const app = await LogApplicationSession.open({ genesis, host, identity: ann, store: new MemoryBytesStore(), syncIntervalMs: 0, checkpoints: { publishEvery: 0, checkEntries: 0 } })
    closing.push(() => app.close()); app.session.setGroupKey(group, key); await app.sync(); await app.caughtUp()
    return app
  }
  return open
}
let n = 0
const id = () => (++n).toString(16).padStart(32, '0')

describe('a log that asks for a proof', () => {
  it('has the program that the kernel read, on every device', async () => {
    const { ann, ben } = await log(), done = await release(ann, 'app', id(), good)
    expect(new TextDecoder().decode((await ann.content.get(parseCasRef(done.program)))!)).toBe(program)
    await ann.sync(); await ben.sync()
    expect(await ben.query('app', null)).toEqual(done)
    expect(new TextDecoder().decode((await ben.content.get(parseCasRef(done.program)))!)).toBe(program)
    // Whoever may write in the app may not say what the app is
    await expect(release(ben, 'app', id(), good)).rejects.toThrow('app:not_yours_to_release')
  }, 60_000)

  it('has it in a private log too, on a device that never ran the check', async () => {
    const open = await sealed(), first = await open()
    await bindReleases(first, 'app', wasm, spec); await release(first, 'app', id(), good); await first.sync(); await first.publishCheckpoint()
    const later = await open(), app = await released('app', 'Board', async code => ({ code }) as unknown as AppModule).get(later)
    expect((app as unknown as { code: string }).code).toBe(makeApp(program, 'Board').device)
  }, 60_000)

  const cases: [string, string, () => Uint8Array][] = [
    ['another proof', 'app:not_proved: not_proved:', () => forged((rows, _, of) => last(rows, of('thm', 'Board.keeps'), 'thm', { value: of('thm', 'Board.step')['thm'].type }))],
    ['a lemma of its own that isn\'t proved', 'app:not_proved: not_proved:', () => forged((rows, _, of) => { const r = of('thm', 'Board.step'); r['thm'].value = r['thm'].type })],
    ['an axiom in place of the proof', 'app:not_proved: disallowed_axiom:Board.keeps', () => forged((rows, _, of) => { const r = of('thm', 'Board.keeps'), { name, type, levelParams } = r['thm']; rows[rows.indexOf(r)] = { axiom: { name, type, levelParams, isUnsafe: false } } })],
    ['a proof of something else', 'app:not_proved: another_statement:Board.keeps', () => forged((rows, _, of) => { const { type, value } = of('thm', 'Board.step')['thm']; last(rows, of('thm', 'Board.keeps'), 'thm', { type, value }) })],
    ['another promise', 'app:not_proved: not_as_pinned:Board.promise', () => forged((rows, _, of) => last(rows, of('def', 'Board.promise'), 'def', { value: of('def', 'Board.app')['def'].value }))],
    ['another component by the name of one', 'app:not_proved: not_as_pinned:Ui.field', () => forged((rows, _, of) => last(rows, of('def', 'Ui.field'), 'def', { value: of('def', 'Ui.button')['def'].value }))],
    ['another function where a browser has its own', 'app:not_proved: not_as_pinned:List.map', () => forged((rows, _, of) => last(rows, of('def', 'List.map'), 'def', { value: of('def', 'List.map')['def'].type }))],
    ['a component of its own among the library\'s', 'app:not_proved: not_known_to_the_spec:Ui.mine', () => forged((rows, id, of) => {
      const name = Math.max(...rows.map(r => r['in'] ?? 0)) + 1; rows.push({ in: name, str: { pre: id('Ui'), str: 'mine' } }, { def: { ...of('def', 'Ui.field')['def'], name, all: [name] } })
    })],
    ['no proof', 'app:not_proved: missing:Board.keeps', () => forged((rows, _, of) => { rows.splice(rows.indexOf(of('thm', 'Board.keeps')), 1) })],
    ['something that is no export', 'app:not_proved: ', () => new Uint8Array(gzipSync('hello\n'))], ['something that isn\'t even compressed', 'app:not_proved: ', () => new TextEncoder().encode('hello')],
  ]
  it('has no app before there is a release, bound or not', async () => {
    const { ann } = await log()
    expect(await released('app', 'Board').get(ann)).toBeNull()
    expect(await released('nothing', 'Board').get(ann)).toBeNull()
  }, 60_000)
  it('takes nothing else', async () => {
    const { ann } = await log(), before = await release(ann, 'app', id(), good)
    for (const [what, why, bytes] of cases) await expect(release(ann, 'app', id(), bytes()), what).rejects.toThrow(why)
    expect(await ann.query('app', null)).toEqual(before)
  }, 60_000)
})

import { readFile } from 'node:fs/promises'
import { gunzipSync, gzipSync } from 'node:zlib'
import { admitAs, committeePolicy, createLogIdentity } from '@chronolog/peer-session'
import { casRef, MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { createLog, LogApplicationSession, LogService } from '@chronolog/peer-session/log-service'
import { afterEach, beforeAll, expect, it } from 'vitest'
import { makeApp } from './app.js'
import { bindRules } from './bind.js'
import { checkers } from './lean.js'
import { ownerOf, type Members } from './owner.js'
import { bindReleases, handIn, onlyItsWords, release, type Asks, type Released } from './release.js'

const made = async (name: string) => new Uint8Array(await readFile(new URL(`../../../formal/ui/out/${name}`, import.meta.url)))
let first: Uint8Array, second: Uint8Array, spec: Uint8Array, other: Uint8Array, reducer: string
const changed = (change: (spec: { pins: Record<string, string | null> }) => void): Uint8Array => { const is = JSON.parse(new TextDecoder().decode(spec)) as { pins: Record<string, string | null> }; change(is); return new TextEncoder().encode(JSON.stringify(is)) }
beforeAll(async () => {
  [first, spec] = [await made('Board.release'), await made('Board.spec.json')]
  // The same app under another number, and a spec that asks for less of what is the app's own
  second = new Uint8Array(gzipSync(gunzipSync(first), { level: 1 })); other = changed(({ pins }) => { delete pins['Board.promise'] })
  reducer = makeApp(new TextDecoder().decode(await made('Board.program')), 'Board').reducer!
})
const closing: (() => unknown)[] = []
afterEach(async () => { for (const close of closing.splice(0).reverse()) await close() })
const nobody: Members = { people: () => [], remove: async () => {}, setRole: async () => {}, invitations: () => [], invite: async () => ({ id: '', link: '' }), withdraw: async () => {} }

let n = 0
const id = () => (++n).toString(16).padStart(32, '0'), number = (ref: string) => ref.slice('cas:sha256-'.length)
/** A page that runs the first release, by rules that somebody wrote long ago. */
async function page() {
  const [ann, ben] = [createLogIdentity(), createLogIdentity()], host = new LogService({ identity: createLogIdentity(), store: new MemoryBytesStore() })
  const genesis = await createLog(host, { creator: ann, finality: committeePolicy([ann.publicKeyHex], 1, { quietMs: 0, intervalMs: 0 }), initialAuthority: admitAs(ben.id, 'writer'), domains: [{ domain: 'app', topics: ['app', 'tasks'], isDefaultDomain: true }] })
  const [a, b] = await Promise.all([ann, ben].map(async identity => {
    const app = await LogApplicationSession.open({ genesis, host, identity, store: new MemoryBytesStore(), checkpoints: { trust: 'none', publishEvery: 0 } })
    closing.push(() => app.close())
    return app
  })) as [LogApplicationSession, LogApplicationSession]
  await a.sync(); await bindReleases(a, 'app', await checkers(), spec); await bindRules(a, 'tasks', `// Long ago\n${reducer}`); await release(a, 'app', id(), first); await a.sync(); await b.sync()
  const bound = (topic: string) => a.session.bindings().find(it => it.topics.includes(topic))!
  return { a, b, owner: ownerOf(a, nobody, { module: 'Board', topic: 'tasks', releases: 'app' }), bound, sync: async () => { for (const app of [a, b, a, b]) await app.sync() }, now: async () => await a.query('app', null) as unknown as Released }
}
type Seen = { readonly release: { readonly admin: boolean; readonly now: string; readonly waits: { readonly release: string; readonly words: string; readonly by_: string; readonly changes: boolean } | null } }
const seenOf = async (owner: ReturnType<typeof ownerOf>): Promise<Seen> => (await owner.known()) as unknown as Seen

it('lets in a release that somebody handed in, under the words that the page has', async () => {
  const { a, b, owner, bound, sync, now } = await page(), rules = bound('tasks').programHash
  const waits = (await handIn(b, 'app', id(), second, spec)).waits!; await sync()
  const { release: seen } = await seenOf(owner)
  expect(seen).toEqual({ admin: true, now: number((await now()).release), waits: { release: number(waits.release), words: number(waits.spec), by_: b.identity.id, name: '', changes: false } })
  // Whoever handed it in can't let it in, and nobody can let in another than the one that waits
  await expect(release(b, 'app', id(), second)).rejects.toThrow('app:not_yours_to_release')
  expect(await owner.send(['release', ['take', seen.now, seen.waits!.words]])).toContain('Another version waits by now')
  expect(await owner.send(['release', ['take', seen.waits!.release, seen.waits!.words]])).toBeNull()
  expect(await now()).toEqual({ release: waits.release, program: expect.any(String), by: a.identity.id, at: expect.any(Number) })
  expect(bound('tasks').programHash).toBe(rules)
}, 60_000)

it('lets in one with other words, and the page goes by them from then on', async () => {
  const { b, owner, bound, sync, now } = await page()
  await handIn(b, 'app', id(), second, other); await sync()
  const { waits } = (await seenOf(owner)).release
  expect(waits!.changes).toBe(true)
  expect(await owner.send(['release', ['take', waits!.release, waits!.words]])).toBeNull()
  expect((await now()).release).toBe(casRef(waits!.release)); expect((await now()).waits).toBeUndefined()
  expect((bound('app').config as Asks).spec).toBe(casRef(waits!.words))
  // Its rules are those of the app that the log checked
  await sync()
  expect(new TextDecoder().decode((await b.content.get(number(bound('tasks').module)))!)).toBe(reducer)
}, 60_000)

it('leaves all as it was if the proof does not hold, and an owner can turn it down', async () => {
  const { b, owner, bound, sync, now } = await page(), before = await now(), was = [bound('app').config, bound('tasks').programHash]
  await handIn(b, 'app', id(), new Uint8Array(gzipSync('hello\n')), other); await sync()
  const { waits } = (await seenOf(owner)).release
  expect(await owner.send(['release', ['take', waits!.release, waits!.words]])).toBe('Its proof does not hold for what it says of itself, so the page stays as it was')
  expect([bound('app').config, bound('tasks').programHash]).toEqual(was)
  expect(await owner.send(['release', ['leave', waits!.release]])).toBeNull()
  expect(await now()).toEqual(before)
}, 60_000)

it('takes no other library with a version, whatever the version says', async () => {
  expect(() => { onlyItsWords(spec, other) }).not.toThrow()
  expect(() => { onlyItsWords(spec, changed(({ pins }) => { pins['Ui.Sentence.unread'] = pins['Ui.Sentence.safe']! })) }).toThrow('Ui.Sentence.unread')
  expect(() => { onlyItsWords(spec, changed(({ pins }) => { delete pins['List.map'] })) }).toThrow('List.map')
  expect(() => { onlyItsWords(spec, changed(is => { Object.assign(is, { closed: [] }) })) }).toThrow('Board.keeps')
  const { b, owner, sync, now } = await page(), before = await now()
  await handIn(b, 'app', id(), second, changed(({ pins }) => { delete pins['Ui.Sentence.unread'] })); await sync()
  const { waits } = (await seenOf(owner)).release
  expect(await owner.send(['release', ['take', waits!.release, waits!.words]])).toContain('another library')
  expect((await now()).release).toBe(before.release)
}, 60_000)

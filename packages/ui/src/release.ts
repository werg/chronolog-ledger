/**
 * The topic that says which app a log runs. It takes a release only if a proof comes with it, and the proof is checked where the log is computed: each device runs the check or goes by
 * what others say came of it, as the log has it for any derivation. Two kernels look at it that share no code, and both have to take it. What is asked of a release is fixed when the topic is bound (`Spec`), so whoever may hand in releases can change how
 * the app is made and looks, and not what its commands mean.
 *
 * Whoever may write but not release can hand one in, and with it what it is to be held to (`handIn`). It waits until an owner lets it in on a sheet (`formal/ui/Releases.lean`, `takeRelease`).
 */
import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
import { casRef, type ContentAddressedStore, parseCasRef, putBlobDag, putTreeDag, putWasiProcV3Descriptor, WASI_PROC_V3_DESCRIPTOR_FORMAT, WASI_PROC_V3_PROFILE } from '@chronolog/peer-session/kernel'
import { makeApp, type AppModule } from './app.js'
import { isBound } from './bind.js'
import type { Loaded, Source } from './device.js'
import { KNOWN } from './translate.js'

/**
 * The app of the last release that the log took, for `provedApp`. It is made on this device, of the program that came out of the check. `module`: its module in Lean.
 * `load`: makes a module of its text, for a host that can't do that as a browser does.
 */
const queryReleased = async (app: LogApplicationSession, topic: string): Promise<Released | null> =>
  isBound(app, topic) ? (await app.query(topic, null)) as unknown as Released | null : null

export function released(topic: string, module: string, load: (code: string) => Promise<AppModule> = loadApp): Source {
  let last: { readonly program: string; readonly made: Promise<Loaded> } | null = null
  const make = async (app: LogApplicationSession, program: string): Promise<Loaded> => {
    // The check wrote it. A device that went by what others say came of it has yet to get it
    const bytes = await bytesOf(app, topic, program)
    if (!bytes) throw new Error('This device does not have the released app yet')
    const code = makeApp(new TextDecoder().decode(bytes), module).device
    return { lean: await load(code), code }
  }
  return { topic, async get(app) {
    const is = await queryReleased(app, topic)
    if (!is) return null
    if (last?.program !== is.program) last = { program: is.program, made: make(app, is.program) }
    const { made } = last
    try { return await made } catch (error) { if (last?.made === made) last = null; throw error }
  } }
}
/** In a private log it is found by what the log's state says of it. */
const bytesOf = (app: LogApplicationSession, topic: string, ref: string): Promise<Uint8Array | null> => {
  const hash = parseCasRef(ref)
  return app.content.get(app.content.visibilityFor(app.session.domainOfTopic(topic)) === 'public' ? hash : { hash, visibility: 'private' } as unknown as Parameters<typeof app.content.get>[0])
}
/** A module of text that was made here. */
async function loadApp(code: string): Promise<AppModule> {
  const url = URL.createObjectURL(new Blob([code], { type: 'text/javascript' }))
  try { return await import(/* @vite-ignore */ url) as AppModule } finally { URL.revokeObjectURL(url) }
}

/** A release that was handed in. `spec`: what it is to be held to. */
export interface Waits { readonly release: string; readonly spec: string; readonly by: string; readonly at: number }
/** What stands in the topic. `program`: where the checked program is, to make the app of. */
export interface Released { readonly release: string; readonly program: string; readonly by: string; readonly at: number; readonly waits?: Waits }

/**
 * `{ release }`: the log runs it from here on, if its proof holds. What waited is over with that, but for `{ release, holds: true }`: then something is still to be done (`takeRelease`).
 * `{ handIn, spec }`: it waits, in place of what waited before. Nobody has checked it yet, so it costs nobody anything. `{ over }`: it doesn't wait any more.
 */
export const RELEASE_REDUCER = `import { derive } from 'chronolog:derive'
const REF = /^cas:sha256-[0-9a-f]{64}$/, isRef = x => typeof x === 'string' && REF.test(x);
export default {
  reduce(state, tx, ctx) {
    const { release, holds, handIn, spec, over } = tx.payload && typeof tx.payload === 'object' ? tx.payload : {};
    if (handIn !== undefined) {
      if (!isRef(handIn) || !isRef(spec)) return { ok: false, code: 'app:not_a_release' };
      if (!ctx.can('writer')) return { ok: false, code: 'app:not_yours_to_hand_in' };
      if (state === null) return { ok: false, code: 'app:nothing_released' };
      return { ok: true, state: { ...state, waits: { release: handIn, spec, by: tx.account ?? tx.author, at: tx.authorTimestampMs } } };
    }
    if (over !== undefined) {
      if (!ctx.can('publisher')) return { ok: false, code: 'app:not_yours_to_release' };
      if (!state || !state.waits || state.waits.release !== over) return { ok: false, code: 'app:does_not_wait' };
      const { waits, ...rest } = state;
      return { ok: true, state: rest };
    }
    if (!isRef(release)) return { ok: false, code: 'app:not_a_release' };
    if (!ctx.can('publisher')) return { ok: false, code: 'app:not_yours_to_release' };
    // The same questions whoever asks, so that one answer serves everybody
    const pins = '/pkg/spec/spec.json', [checker, second] = ctx.config.derive.descriptors;
    const [said, too] = [[checker, ['lean-program', 'check', pins]], [second, ['lean-second', pins]]].map(([fn, args]) => derive({ fn, inputs: { args, env: {}, stdinRef: release }, context: null }));
    for (const it of [said, too]) {
      if (it.rejected) return { ok: false, code: 'app:not_checked', detail: String(it.rejected) };
      if (it.exitCode !== 0) return { ok: false, code: 'app:not_proved', detail: it.stderr.slice(0, 300) };
    }
    const still = holds === true && state && state.waits && state.waits.release === release ? { waits: state.waits } : {};
    return { ok: true, state: { release, program: said.stdoutRef, by: tx.account ?? tx.author, at: tx.authorTimestampMs, ...still } };
  },
  query(state) { return state; },
};
`

/**
 * `checker`: lean-program.wasm, which says that a release is what its spec asks for, by the kernel nanoda. `second`: lean-second.wasm, which has con-ron look at the same proofs. Both are
 * Chronolog's (its specs/lean).
 */
export interface Checkers { readonly checker: Uint8Array; readonly second: Uint8Array }

/** What a log asks of a release, as one reference: a checker, and the spec that it holds releases to. */
export async function putChecker(cas: ContentAddressedStore, checker: Uint8Array, spec: Uint8Array): Promise<string> {
  const program = await putBlobDag(cas, checker, 'public'), pins = await putTreeDag(cas, { 'spec.json': spec }, 'public')
  return await putWasiProcV3Descriptor(cas, {
    format: WASI_PROC_V3_DESCRIPTOR_FORMAT, profile: WASI_PROC_V3_PROFILE, program: casRef(program.hash), packages: { spec: pins.ref }, maxMemoryBytes: 512 * 2 ** 20, maxFuel: 100_000_000_000,
  })
}

/** What the topic of the releases is bound with. `spec`, `checker` and `second` say of what the descriptors were made, so that others can be made of the same checkers. */
export interface Asks { readonly derive: { readonly descriptors: readonly [string, string] }; readonly spec: string; readonly checker: string; readonly second: string }
export async function asksOf(cas: ContentAddressedStore, { checker, second }: Checkers, spec: Uint8Array): Promise<Asks> {
  const put = async (bytes: Uint8Array): Promise<string> => casRef((await putBlobDag(cas, bytes, 'public')).hash)
  return { derive: { descriptors: [await putChecker(cas, checker, spec), await putChecker(cas, second, spec)] }, spec: await put(spec), checker: await put(checker), second: await put(second) }
}

/** Binds the topic, for an owner or administrator. `spec`: what `ui spec` made. */
export async function bindReleases(app: LogApplicationSession, topic: string, checkers: Checkers, spec: Uint8Array): Promise<void> {
  const config = await asksOf(app.cas, checkers, spec), module = casRef(await app.cas.put(new TextEncoder().encode(RELEASE_REDUCER), [], 'public')), bound = { topic, module, config }
  if (isBound(app, topic)) await app.rebindTopic(bound)
  else await app.bindTopic(bound)
}

/** Writes to the topic, and says why if the log refuses it. */
async function say(app: LogApplicationSession, topic: string, id: string, command: string, input: { readonly [name: string]: string | boolean }, content: readonly string[]): Promise<Released> {
  const done = await (await app.submit({ updates: [{ topic, command, input }], operationId: id, content: [...content] })).materialized()
  if (done.outcome === 'rejected') {
    await app.acknowledgeRefusal(id)
    throw Object.assign(new Error(`The log refused this release: ${done.rejectionCode ?? ''}`), { code: done.rejectionCode })
  }
  return (await queryReleased(app, topic))!
}
const put = async (app: LogApplicationSession, topic: string, bytes: Uint8Array): Promise<string> => (await putBlobDag(app.cas, bytes, app.content.visibilityFor(app.session.domainOfTopic(topic)))).hash
/** Releases an app: an export of it with its proof (`ui release`). */
export async function release(app: LogApplicationSession, topic: string, id: string, exported: Uint8Array): Promise<Released> {
  const hash = await put(app, topic, exported)
  return await say(app, topic, id, 'release', { release: casRef(hash) }, [hash])
}
/** Hands one in, for whoever may write but not release. `spec`: what `ui spec` made for it, whether that is another one than now or not. */
export async function handIn(app: LogApplicationSession, topic: string, id: string, exported: Uint8Array, spec: Uint8Array): Promise<Released> {
  const [hash, held] = [await put(app, topic, exported), await put(app, topic, spec)]
  return await say(app, topic, id, 'handIn', { handIn: casRef(hash), spec: casRef(held) }, [hash, held])
}

type Bound = ReturnType<LogApplicationSession['session']['bindings']>[number]
const boundTo = (app: LogApplicationSession, topic: string): Bound => {
  const is = app.session.bindings().find(b => b.topics.includes(topic))
  if (!is) throw new Error(`This page has no ${topic}`)
  return is
}
/** One topic, and nothing else of what the log runs: all that isn't named here stays. */
async function rebind(app: LogApplicationSession, topic: string, to: { readonly module?: string; readonly config?: unknown }): Promise<void> {
  const { topics, module, exportName, imports, builtins, config, interpreter } = boundTo(app, topic)
  // The log's service has to hold it before anybody is told to run it
  if (app.content.unpublished > 0) await app.sync()
  await app.rebindTopic({ topic: [...topics], module, exportName, imports, builtins, config, interpreter, ...to,
    ...to.module === undefined ? {} : { imports: Object.fromEntries(Object.entries(imports).map(([name, ref]) => [name, ref === module ? to.module! : ref])) } })
}

/** What waits, and whether its words are others than those that the page goes by. Null: nothing does. */
export async function waiting(app: LogApplicationSession, topic: string): Promise<{ readonly now: string; readonly waits: Waits & { readonly changes: boolean } | null } | null> {
  const is = await queryReleased(app, topic)
  if (!is) return null
  const { waits } = is
  // One that runs already waits for its rules, and that is where its words are
  return { now: is.release, waits: waits ? { ...waits, changes: waits.spec !== (boundTo(app, topic).config as Partial<Asks> | null)?.spec || waits.release === is.release } : null }
}

interface Spec { readonly format: string; readonly theorem: string; readonly statement: string; readonly program: readonly string[]; readonly closed: readonly string[]; readonly pins: Readonly<Record<string, string | null>> }
const AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']
/**
 * What of a spec isn't the app's own: which theorem there has to be and what it says, and everything that a device goes by whatever the app is, such as what the Guard asks and what a
 * browser computes in its own way. An owner's sheet says that the words of the app change, so nothing else may.
 */
export function onlyItsWords(before: Uint8Array, after: Uint8Array): void {
  const [a, b] = [before, after].map(bytes => JSON.parse(new TextDecoder().decode(bytes)) as Spec) as [Spec, Spec]
  const kept = ({ format, theorem, statement, program, closed }: Spec): string => JSON.stringify([format, theorem, statement, program, closed])
  const known = new Set([...KNOWN, ...AXIOMS]), names = [...new Set([...Object.keys(a.pins), ...Object.keys(b.pins)])].filter(n => known.has(n) || a.closed.some(p => n.startsWith(p)))
  const other = kept(a) !== kept(b) ? a.theorem : names.find(n => a.pins[n] !== b.pins[n])
  if (other !== undefined) throw Object.assign(new Error(`This version is made with another library than this page has (${other}), so it can't be let in here. Whoever publishes the page can bring both`), { code: 'app:another_library' })
}

/**
 * An owner lets in what waits: just the release and the spec that the sheet had on it. `rules`: the topic that runs the rules of the app (`module`).
 * First the log holds releases to the new spec, and then it takes this one, with its proof. If it refuses, all is as before. Only then does the topic get the rules, which are made here, of the
 * program that came out of the check: whoever handed it in has no say in that. If this device ends in between, it still waits, and the same again does the rest.
 */
export async function takeRelease(app: LogApplicationSession, { releases, rules, module }: { readonly releases: string; readonly rules: string; readonly module: string }, { release, spec }: Pick<Waits, 'release' | 'spec'>, id: () => string): Promise<void> {
  const is = await waiting(app, releases), was = boundTo(app, releases).config as Asks
  if (is?.waits?.release !== release || is.waits.spec !== spec) throw new Error('Another version waits by now. Please look again')
  if (is.now !== release) {
    if (spec !== was.spec) {
      const [checker, second, before, after] = await Promise.all([was.checker, was.second, was.spec, spec].map(async ref => {
        const bytes = ref === undefined ? null : await app.content.get(parseCasRef(ref)) ?? await bytesOf(app, releases, ref)
        if (!bytes) throw new Error('This device does not have all of the new version yet')
        return bytes
      })) as [Uint8Array, Uint8Array, Uint8Array, Uint8Array]
      onlyItsWords(before, after)
      await rebind(app, releases, { config: await asksOf(app.cas, { checker, second }, after) })
    }
    try { await say(app, releases, id(), 'release', { release, holds: true }, [parseCasRef(release)]) } catch (error) {
      if (spec !== was.spec) await rebind(app, releases, { config: was })
      throw String((error as { code?: unknown }).code).startsWith('app:not_proved') ? new Error('Its proof does not hold for what it says of itself, so the page stays as it was') : error
    }
  }
  if (is.waits.changes) {
    const { program } = (await queryReleased(app, releases))!, bytes = await bytesOf(app, releases, program)
    if (!bytes) throw new Error('This device does not have the new version yet')
    const { reducer } = makeApp(new TextDecoder().decode(bytes), module)
    if (reducer === null) throw new Error('The new version has no topic of its own')
    await rebind(app, rules, { module: casRef(await app.cas.put(new TextEncoder().encode(reducer), [], 'public')) })
  }
  await say(app, releases, id(), 'over', { over: release }, [])
}
/** An owner turns down what waits. */
export async function leaveRelease(app: LogApplicationSession, topic: string, release: string, id: string): Promise<void> { await say(app, topic, id, 'over', { over: release }, []) }

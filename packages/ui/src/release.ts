/**
 * The topic that says which app a log runs. It takes a release only if a proof comes with it, and the proof is checked where the log is computed: each device runs the check or goes by
 * what others say came of it, as the log has it for any derivation. What is asked of a release is fixed when the topic is bound (`Spec`), so whoever may hand in releases can change how
 * the app is made and looks, and not what its commands mean.
 */
import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
import { casRef, type ContentAddressedStore, parseCasRef, putBlobDag, putTreeDag, putWasiProcV3Descriptor, WASI_PROC_V3_DESCRIPTOR_FORMAT, WASI_PROC_V3_PROFILE } from '@chronolog/peer-session/kernel'
import { makeApp, type AppModule } from './app.js'
import type { Loaded, Source } from './device.js'

/**
 * The app of the last release that the log took, for `provedApp`. It is made on this device, of the program that came out of the check. `module`: its module in Lean.
 * `load`: makes a module of its text, for a host that can't do that as a browser does.
 */
export function released(topic: string, module: string, load: (code: string) => Promise<AppModule> = loadApp): Source {
  let last: { readonly program: string; readonly made: Promise<Loaded> } | null = null
  const make = async (app: LogApplicationSession, program: string): Promise<Loaded> => {
    // The check wrote it. A device that went by what others say came of it has yet to get it, and in a private log it is found by what the log's state says of it
    const hash = parseCasRef(program), bytes = await app.content.get(app.content.visibilityFor(app.session.domainOfTopic(topic)) === 'public' ? hash : { hash, visibility: 'private' } as unknown as Parameters<typeof app.content.get>[0])
    if (!bytes) throw new Error('This device does not have the released app yet')
    const code = makeApp(new TextDecoder().decode(bytes), module).device
    return { lean: await load(code), code }
  }
  return { topic, async get(app) {
    const bound = app.session.bindings().some(b => b.topics.includes(topic)), is = bound ? await app.query(topic, null) as unknown as Released | null : null
    if (!is) return null
    if (last?.program !== is.program) last = { program: is.program, made: make(app, is.program) }
    const { made } = last
    try { return await made } catch (error) { if (last?.made === made) last = null; throw error }
  } }
}
/** A module of text that was made here. */
async function loadApp(code: string): Promise<AppModule> {
  const url = URL.createObjectURL(new Blob([code], { type: 'text/javascript' }))
  try { return await import(/* @vite-ignore */ url) as AppModule } finally { URL.revokeObjectURL(url) }
}

/** What stands in the topic. `program`: where the checked program is, to make the app of. */
export interface Released { readonly release: string; readonly program: string; readonly by: string; readonly at: number }

export const RELEASE_REDUCER = `import { derive } from 'chronolog:derive'
export default {
  reduce(state, tx, ctx) {
    const release = tx.payload && tx.payload.release;
    if (typeof release !== 'string' || !/^cas:sha256-[0-9a-f]{64}$/.test(release)) return { ok: false, code: 'app:not_a_release' };
    if (!ctx.can('publisher')) return { ok: false, code: 'app:not_yours_to_release' };
    // The same question whoever asks, so that one answer serves everybody
    const said = derive({ fn: ctx.config.derive.descriptors[0], inputs: { args: ['lean-program', 'check', '/pkg/spec/spec.json'], env: {}, stdinRef: release }, context: null });
    if (said.rejected) return { ok: false, code: 'app:not_checked', detail: String(said.rejected) };
    if (said.exitCode !== 0) return { ok: false, code: 'app:not_proved', detail: said.stderr.slice(0, 300) };
    return { ok: true, state: { release, program: said.stdoutRef, by: tx.account ?? tx.author, at: tx.authorTimestampMs } };
  },
  query(state) { return state; },
};
`

/** What a log asks of a release, as one reference: the checker, and the spec that it holds releases to. */
export async function putChecker(cas: ContentAddressedStore, checker: Uint8Array, spec: Uint8Array): Promise<string> {
  const program = await putBlobDag(cas, checker, 'public'), pins = await putTreeDag(cas, { 'spec.json': spec }, 'public')
  return await putWasiProcV3Descriptor(cas, {
    format: WASI_PROC_V3_DESCRIPTOR_FORMAT, profile: WASI_PROC_V3_PROFILE, program: casRef(program.hash), packages: { spec: pins.ref }, maxMemoryBytes: 512 * 2 ** 20, maxFuel: 100_000_000_000,
  })
}

/** Binds the topic, for an owner or administrator. `checker`: wasm/lean-program.wasm. `spec`: what `ui spec` made. */
export async function bindReleases(app: LogApplicationSession, topic: string, checker: Uint8Array, spec: Uint8Array): Promise<void> {
  const descriptor = await putChecker(app.cas, checker, spec)
  const module = casRef(await app.cas.put(new TextEncoder().encode(RELEASE_REDUCER), [], 'public')), bound = { topic, module, config: { derive: { descriptors: [descriptor] } } }
  if (app.session.bindings().some(b => b.topics.includes(topic))) await app.rebindTopic(bound)
  else await app.bindTopic(bound)
}

/** Hands in a release: an export of the app with its proof (`ui release`). Says why if the log refuses it. */
export async function release(app: LogApplicationSession, topic: string, id: string, exported: Uint8Array): Promise<Released> {
  const { hash } = await putBlobDag(app.cas, exported, app.content.visibilityFor(app.session.domainOfTopic(topic)))
  const done = await (await app.submit({ updates: [{ topic, command: 'release', input: { release: casRef(hash) } }], operationId: id, content: [hash] })).materialized()
  if (done.outcome === 'rejected') {
    await app.acknowledgeRefusal(id)
    throw Object.assign(new Error(`The log refused this release: ${done.rejectionCode ?? ''}`), { code: done.rejectionCode })
  }
  return await app.query(topic, null) as unknown as Released
}

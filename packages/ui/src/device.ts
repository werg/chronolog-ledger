/**
 * What a Worker does for each tab that shows an app: it keeps the app's rules and the key, and is the only one who writes (Spec 19 §3). The app itself runs apart (`workers.ts`).
 */
import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
import type { AppModule, Node, Read } from './app.js'
import { sameData, type Known, type PendingSheet, type Refusal, type Sign } from './guard.js'
import type { ProvedGuardWasm } from './guard-wasm.js'
import type { Data } from './translate.js'
import { GuardWorkerController, serveAppWorkerPort, type Did, type GuardFrame, type GuardStepResult, type PortLike } from './workers.js'

export type { Did, Known, PendingSheet, Sign }
export const same = sameData

/** What somebody hears of a press that sent nothing. Null: they need not hear of it, since the same press sent something. */
export const said = (why: Refusal): string | null => (
  why.reason === 'unread' ? `Nothing was sent, because this could not be read there, or is not part of it: ${why.unread.map(t => t || 'a control without a name').join(', ')}`
    : why.reason === 'used' ? null
      : why.reason === 'changed' ? 'Nothing was sent, because this has just changed. Please look again.'
        : why.reason === 'barred' ? 'Nothing was sent. This can\u2019t be done now.'
          : 'Nothing was sent. This app asks for it in another way than its rules allow.'
)

/** What a tab is told: what changed on its screen, plus any Guard-owned Top-Layer confirmation sheet. */
export interface Shown {
  readonly tab: string
  readonly drawn: number
  readonly answered: number
  readonly top: readonly string[]
  readonly changed: Readonly<Record<string, Node>>
  readonly gone: readonly string[]
  readonly sheet: PendingSheet | null
  readonly trouble: string | null
  /** There is a newer release than what this tab shows. It has it once it opens the app again. */
  readonly newer: boolean
}
interface Tab {
  readonly lean: AppModule
  controller: GuardWorkerController | null
  closePort: (() => void) | null
  answered: number
  places: ReadonlyMap<string, Node>
  top: readonly string[]
  trouble: string | null
}
const TABS = 32, SENT = 256
const REFUSED = 'app:refused: '
const toHex = (b: Uint8Array) => Array.from(b, x => x.toString(16).padStart(2, '0')).join('')
/** The command name of every entry of an app. What it says is in the input. */
export const COMMAND = 'app'

/** What the Worker hands an extension (Tendriller's `worker-extensions.mjs`). */
export interface WorkerContext { readonly app: LogApplicationSession }

/** Hears what became of a command: why it was refused, or null if it was taken. */
export type Heard = (id: string, why: string | null) => Promise<void>
/** Where an app's state is and its commands go. What it says is what the app goes by, so this is trusted. */
export interface World {
  known(): Promise<Known | null>
  concerns(topics: readonly string[]): boolean
  send(id: string, command: Data, sign: Sign): Promise<string | null>
  close(): void
}
export type MakeWorld<C extends WorkerContext = WorkerContext> = (context: C, later: Heard) => Promise<World> | World

/** For an app over a topic that has its rules (`Ui.Rules`, `bindRules`). */
export const ofTopic = (topic: string): MakeWorld => ({ app }, later) => {
  const why = (code: string): string => (code.startsWith(REFUSED) ? code.slice(REFUSED.length) : code)
  const refused = async (id: string, code: string): Promise<string> => { await app.acknowledgeRefusal(id); return why(code) }
  const deaf = app.onRefusal(({ operationId, code, withdrawn }) => { if (!withdrawn && mine.has(operationId)) refused(operationId, code).then(said => later(operationId, said)).catch(() => {}) }), mine = new Set<string>()
  return {
    known: async () => ({ state: await app.query<Data>(topic, null), me: app.members().find(m => m.principalHex === app.identity.id)?.accountId ?? app.identity.id }),
    concerns: topics => topics.includes(topic),
    async send(id, command) {
      mine.add(id)
      for (const old of [...mine].slice(0, -SENT)) mine.delete(old)
      const done = await (await app.submit({ updates: [{ topic, command: COMMAND, input: command }], operationId: id, approved: true })).materialized()
      return done.outcome === 'rejected' ? await refused(id, done.rejectionCode ?? 'The log refused it') : null
    },
    close: deaf,
  }
}

/** Combine two Worlds into one composable World (Spec 19 §7, `World.combine`). */
export function combineWorlds<C extends WorkerContext>(a: MakeWorld<C>, b: MakeWorld<C>): MakeWorld<C> {
  return async (context, later) => {
    const wa = await a(context, later), wb = await b(context, later)
    return {
      async known() {
        const [ka, kb] = await Promise.all([wa.known(), wb.known()])
        return ka && kb ? { me: ka.me, state: [ka.state, kb.state] } : null
      },
      concerns: topics => wa.concerns(topics) || wb.concerns(topics),
      async send(id, command, sign) {
        if (!Array.isArray(command) || command.length !== 2) throw new Error('Combined command must be ["inl", c] or ["inr", c]')
        return command[0] === 'inl' ? wa.send(id, command[1] as Data, sign) : wb.send(id, command[1] as Data, sign)
      },
      close() { wa.close(); wb.close() },
    }
  }
}

/** Where a Worker has its app from. `get` gives the same module as long as it is the same app, and null if there is none yet. */
export interface Source { get(app: LogApplicationSession): Promise<AppModule | null>; readonly topic?: string }
export const bundled = (lean: AppModule): Source => ({ get: async () => lean })

export interface ProvedAppOptions {
  /** Optional custom factory connecting the Guard Worker to an isolated App Worker (e.g. a Dedicated Web Worker). */
  readonly appPort?: (lean: AppModule) => { readonly port: PortLike; readonly close: () => void }
  /** Optional custom Rattle-proved Guard Wasm instance (defaults to the pinned embedded `guard.wasm`). */
  readonly guardWasm?: ProvedGuardWasm
}

/** The Guard Worker host (`export default provedApp(released(…), ofTopic(…))`), running each tab's App in isolation behind a MessagePort. */
export function provedApp<C extends WorkerContext>(source: Source, makeWorld: MakeWorld<C>, options: ProvedAppOptions = {}) {
  return async (context: C) => {
    const { app } = context
    const tabs = new Map<string, Tab>(), waiting = new Set<string>(), hear = new Set<(shown: Shown) => void>()
    let lean: AppModule | null = null

    const emitFrame = (id: string, tab: Tab, frame: GuardFrame): void => {
      const { drawn, places, top, sheet } = frame, changed: Record<string, Node> = {}, kept = new Map<string, Node>()
      for (const [at, node] of places) {
        const was = tab.places.get(at)
        if (was && same(was, node)) kept.set(at, was)
        else { changed[at] = node; kept.set(at, node) }
      }
      const gone = [...tab.places.keys()].filter(at => !places.has(at))
      tab.places = kept; tab.top = top
      for (const tell of hear) tell({ tab: id, drawn, answered: tab.answered, top, changed, gone, sheet, trouble: tab.trouble, newer: tab.lean !== lean })
    }

    const ensureController = (tab: Tab): GuardWorkerController => {
      if (tab.controller) return tab.controller
      let guardPort: PortLike, closePort: () => void
      if (options.appPort) {
        const made = options.appPort(tab.lean)
        guardPort = made.port; closePort = made.close
      } else {
        const ch = new globalThis.MessageChannel()
        serveAppWorkerPort(tab.lean, ch.port2)
        guardPort = ch.port1
        closePort = () => { ch.port1.close(); ch.port2.close() }
      }
      tab.closePort = closePort
      tab.controller = new GuardWorkerController(tab.lean, guardPort, options.guardWasm)
      return tab.controller
    }

    let looking: Promise<void> | null = null, changed = false
    const refresh = (): Promise<void> => {
      changed = true
      return looking ??= (async () => {
        try {
          while (changed) {
            changed = false
            const known = await world.known()
            if (known) for (const [id, tab] of [...tabs]) {
              const ctrl = ensureController(tab)
              const frame = await ctrl.told(known)
              if (tabs.get(id) === tab) emitFrame(id, tab, frame)
            }
          }
        } finally { looking = null }
      })()
    }
    const dropTab = (id: string): void => {
      const old = tabs.get(id)
      old?.closePort?.()
      tabs.delete(id)
    }
    const tab = (id: string, lean: AppModule): void => {
      dropTab(id)
      tabs.set(id, { lean, controller: null, closePort: null, answered: 0, places: new Map(), top: [], trouble: null })
      for (const old of [...tabs.keys()].slice(0, -TABS)) dropTab(old)
    }
    const look = async (): Promise<void> => {
      let is: AppModule | null
      try { is = await source.get(app) } catch (error) {
        const trouble = `This device can't load the app. ${error instanceof Error ? error.message : String(error)}`
        for (const id of waiting) for (const tell of hear) tell({ tab: id, drawn: 0, answered: 0, top: [], changed: {}, gone: [], sheet: null, trouble, newer: false })
        return
      }
      if (is === lean || is === null) return
      lean = is
      for (const id of waiting) tab(id, lean)
      waiting.clear()
      if (tabs.size > 0) await refresh()
    }
    const sent = new Map<string, { readonly command: Data; readonly tab: Tab; readonly tabId: string }>()
    const heard: Heard = async (id, why) => {
      const it = sent.get(id)
      if (!it) return
      if (why !== null) sent.delete(id)
      it.tab.trouble = null
      if (it.tab.controller && tabs.get(it.tabId) === it.tab) {
        const frame = await it.tab.controller.answered(it.command, why)
        if (tabs.get(it.tabId) === it.tab) emitFrame(it.tabId, it.tab, frame)
      }
      await refresh()
    }
    const send = async (command: Data, sign: Sign, id: string, tab: Tab, count: number): Promise<void> => {
      const answer = () => { tab.answered = Math.max(tab.answered, count) }, operationId = toHex(crypto.getRandomValues(new Uint8Array(16)))
      sent.set(operationId, { command, tab, tabId: id })
      for (const old of [...sent.keys()].slice(0, -SENT)) sent.delete(old)
      tab.trouble = null
      let why: string | null
      try { why = await world.send(operationId, command, sign) } catch (error) {
        answer()
        tab.trouble = `This device could not write that to the log. ${error instanceof Error ? error.message : String(error)}`
        if (tab.controller) emitFrame(id, tab, tab.controller.frame)
        return
      }
      answer()
      await heard(operationId, why)
    }
    const world = await makeWorld(context, heard)
    const stop = app.onChange(change => {
      if (waiting.size > 0 || (source.topic !== undefined && change.changedTopics.includes(source.topic))) look().catch(() => {})
      if (tabs.size > 0 && world.concerns(change.changedTopics)) refresh().catch(() => {})
    })
    await look()
    const open = (id: string): Tab => {
      const tab = tabs.get(id)
      if (!tab?.controller) throw Object.assign(new Error('This app is not open here'), { code: 'APP_NOT_OPEN' })
      return tab
    }
    const done = (id: string, tab: Tab, count: number, is: GuardStepResult): boolean => {
      tab.trouble = is?.kind === 'refused' ? said(is.why) : null
      if (is?.kind !== 'send') tab.answered = Math.max(tab.answered, count)
      emitFrame(id, tab, is ? is.frame : tab.controller!.frame)
      if (is?.kind === 'send') void send(is.command, is.sign, id, tab, count)
      return is !== null && is.kind !== 'refused'
    }
    const methods = {
      async open(id: string): Promise<void> {
        if (!lean) { waiting.add(id); return await look() }
        tab(id, lean)
        await refresh()
      },
      async did(id: string, count: number, did: Did): Promise<boolean> { const tab = open(id); return done(id, tab, count, await tab.controller!.did(id, did)) },
      /** The button of a sheet was pressed. */
      async confirm(id: string, count: number, sheet: string, press: number, read: Read): Promise<boolean> { const tab = open(id); return done(id, tab, count, await tab.controller!.confirm(id, sheet, press, read)) },
      async cancel(id: string, sheet: string): Promise<void> { const tab = open(id); tab.trouble = null; emitFrame(id, tab, tab.controller!.cancelSheet(id, sheet)) },
      /** Any code may ask for a command. The Guard's sheet says what it is, and only somebody's hand on that sends it. */
      async propose(id: string, command: Data): Promise<PendingSheet | null> {
        const tab = open(id), sheet = tab.controller!.propose(id, command)
        emitFrame(id, tab, tab.controller!.frame)
        return sheet
      },
      async close(id: string): Promise<void> { dropTab(id); waiting.delete(id) },
    }
    return {
      methods: { 'app.open': methods.open, 'app.did': methods.did, 'app.confirm': methods.confirm, 'app.cancel': methods.cancel, 'app.propose': methods.propose, 'app.close': methods.close },
      access: { 'app.open': 'read', 'app.did': 'write', 'app.confirm': 'write', 'app.cancel': 'write', 'app.propose': 'write', 'app.close': 'read' } as const,
      subscribe(tell: (shown: unknown) => void) { hear.add(tell); return () => { hear.delete(tell) } },
      close() { stop(); world.close(); for (const id of [...tabs.keys()]) dropTab(id) },
    }
  }
}

/**
 * Turn a pre-verified device code string into a `Source` for `provedApp` (Spec 19 §7 Tier 3),
 * requiring zero `publisher` permission on the target log. Browser-safe (no `node:*` imports).
 */
export function localVerified(
  verified: { readonly code: string },
  load: (code: string) => Promise<AppModule>,
): Source {
  let cached: Promise<AppModule> | null = null
  return {
    get: async () => (cached ??= load(verified.code)),
  }
}

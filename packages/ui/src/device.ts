/**
 * An app in the page's Worker, beside the device's key. What it computes with are the terms that a proof checker read (`makeApp`). This file does what is asked of the device there
 * (`Ui.OnlySent`): it tells the app what the log says, lets nothing count as an event that the component's description doesn't allow, and signs the commands that the app sent
 * and no others.
 *
 * A tab gets names and plain values to draw, and says what somebody did, at which component, and which drawing they had before them.
 */
import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
import type { AppModule, Node } from './app.js'
import type { Data, Value } from './translate.js'

/** `drawn`: the number of the drawing that somebody saw. */
export interface Did { readonly at: string; readonly event: unknown; readonly drawn: number }
export interface Known { readonly state: Data; readonly me: string }

interface Placed { readonly part: string; readonly props: Value; readonly plain: Data; readonly on: Value; readonly inside: readonly string[] }
type Drawing = ReadonlyMap<string, Placed>
const SEEN = 256
export const ROOT = ''

export const same = (a: unknown, b: unknown): boolean => {
  if (a === b) return true
  if (typeof a !== 'object' || typeof b !== 'object' || a === null || b === null || Array.isArray(a) !== Array.isArray(b)) return false
  const x = Object.keys(a), y = Object.keys(b)
  return x.length === y.length && x.every(k => Object.hasOwn(b, k) && same((a as Record<string, unknown>)[k], (b as Record<string, unknown>)[k]))
}

/** One app in one tab, somewhere in its course (`Ui.App.Run`). */
export class LiveApp {
  readonly #app: { readonly next: Value; readonly answered: Value; readonly view: Value }
  /** The catalogue. A component is one of these very constants, and none that an author made to look like it. */
  readonly #parts: ReadonlyMap<unknown, string>
  readonly #acts: ReadonlyMap<string, Value>
  #model: Value
  #known: Value
  #drawing: Drawing | null = null
  /** What the log said when each of the last drawings was made. */
  #seen = new Map<number, Value>()
  #count = 0
  constructor(private readonly lean: AppModule, known: Known) {
    const { read, roots, now } = lean, [, , , start, next, answered, view] = read('Ui.App', roots[lean.app]), parts = Object.keys(roots).filter(name => name !== lean.app)
    this.#app = { next, answered, view }
    this.#parts = new Map(parts.map(name => [now(roots[name]), name]))
    this.#acts = new Map(parts.map(name => [name, read('Ui.Component', roots[name])[5]]))
    this.#model = start
    this.#known = this.#knows(known)
  }
  #knows({ state, me }: Known): Value { return this.lean.make('Ui.Known', 'mk', this.lean.into('state', state), me) }
  told(known: Known): void { this.#known = this.#knows(known); this.#drawing = null }
  /** What became of a command: `why` is null if the log took it. */
  answered(command: Data, why: string | null): void {
    const { lean } = this
    this.#model = lean.call(this.#app.answered, this.#model, lean.into('command', command), why === null ? lean.make('Option', 'none') : lean.make('Option', 'some', why))
    this.#drawing = null
  }
  /** What is on the screen now, by its places. The first of all is `ROOT`. */
  draw(): { readonly drawn: number; readonly places: ReadonlyMap<string, Node> } {
    this.#seen.set(++this.#count, this.#known)
    this.#seen.delete(this.#count - SEEN)
    return { drawn: this.#count, places: new Map([...this.#now()].map(([at, { part, plain, inside }]) => [at, { is: part.slice(part.lastIndexOf('.') + 1), props: plain, inside }])) }
  }
  #now(): Drawing { return this.#drawing ??= this.#view(this.#known) }
  #view(known: Value): Drawing {
    const { read, now, call, out } = this.lean, places = new Map<string, Placed>()
    // A place is named by the way to it, and that doesn't change with what stands beside it: `nothing` counts too, and what has a key goes by that
    const lay = (view: Value, at: string, into: string[]): void => {
      const keys = new Set<string>()
      let i = 0
      for (let [is, a, b] = read('Ui.View', view); ; [is, a, b] = read('Ui.View', view)) {
        one(is === 'both' ? a : view, `${at}/${i++}`, at, keys, into)
        if (is !== 'both') return
        view = b
      }
    }
    const one = (view: Value, at: string, around: string, keys: Set<string>, into: string[]): void => {
      const [is, a, b, on, within] = read('Ui.View', view)
      if (is === 'both') lay(view, at, into)
      if (is === 'named') {
        const key = encodeURIComponent(now(a))
        let mine = key
        for (let n = 2; keys.has(mine); n++) mine = `${key}~${n}`
        keys.add(mine)
        lay(b, `${around}/:${mine}`, into)
      }
      if (is !== 'use') return
      const part = this.#parts.get(now(a))
      if (part === undefined) throw Object.assign(new Error('There is something on the screen that is not of the catalogue'), { code: 'NOT_OF_THE_CATALOGUE' })
      const inside: string[] = []
      into.push(at)
      places.set(at, { part, props: b, plain: out(`${part}.props`, b), on, inside })
      lay(within, at, inside)
    }
    const top: string[] = []
    lay(call(this.#app.view, known, this.#model), ROOT, top)
    // Where nothing at all is drawn there is no component around it either
    this.#top.set(places, top)
    return places
  }
  readonly #top = new WeakMap<Drawing, readonly string[]>()
  /** The places that lie in no other. */
  top(): readonly string[] { return this.#top.get(this.#now())! }

  /** What an event at a place comes to: the words on what somebody acted on, and what happens. Null: it can't be there. */
  #comes(drawing: Drawing, at: string, event: Data): { readonly words: readonly string[]; readonly happens: Data } | null {
    const { call, read, into, items, now, out } = this.lean, there = drawing.get(at)
    if (!there) return null
    const ev = into(`${there.part}.event`, event), [acts, words] = read('Option', call(this.#acts.get(there.part)!, there.props, ev))
    if (acts === 'none') return null
    const [is, e] = read('Option', call(there.on, ev))
    return is === 'none' ? null : { words: items(words).map(w => now(w)), happens: out('happens', e) }
  }
  /**
   * Somebody did something. Null if nothing comes of it: their component isn't there, can't do that, or, since they saw it, the log has brought something by which the same gesture
   * would mean something else. Otherwise the app is where that leads, and `command` is what it sends, or null.
   */
  did({ at, event, drawn }: Did): { readonly command: Data | null } | null {
    const { lean } = this, saw = this.#seen.get(drawn)
    if (saw === undefined) return null
    let here: { readonly happens: Data } | null
    try {
      here = this.#comes(this.#now(), at, event as Data)
      if (here && saw !== this.#known && !same(here, this.#comes(this.#view(saw), at, event as Data))) return null
    } catch (error) {
      if ((error as { code?: unknown }).code === 'NOT_OF_ITS_FORM') return null
      throw error
    }
    if (!here) return null
    const [, model, sends] = lean.read('Prod', lean.call(this.#app.next, this.#known, this.#model, lean.into('happens', here.happens))), [is, command] = lean.read('Option', sends)
    // What the new model is has to be known before what it was is let go
    this.#model = lean.now(model)
    this.#drawing = null
    return { command: is === 'some' ? lean.out('command', command) : null }
  }
}

/** What a tab is told: what changed on its screen. `answered`: the last of its calls that this comes after, with what the log made of it. `trouble`: what the device itself has to say, which isn't the app's. */
export interface Shown {
  readonly tab: string
  readonly drawn: number
  readonly answered: number
  readonly top: readonly string[]
  readonly changed: Readonly<Record<string, Node>>
  readonly gone: readonly string[]
  readonly trouble: string | null
  /** There is a newer release than what this tab shows. It has it once it opens the app again. */
  readonly newer: boolean
}
interface Tab { readonly lean: AppModule; live: LiveApp | null; answered: number; places: ReadonlyMap<string, Node>; top: readonly string[]; trouble: string | null }
const TABS = 32, SENT = 256
const REFUSED = 'app:refused: '
const toHex = (b: Uint8Array) => Array.from(b, x => x.toString(16).padStart(2, '0')).join('')
/** The command name of every entry of an app. What it says is in the input. */
export const COMMAND = 'app'

/** What the Worker hands an extension (Tendriller's `worker-extensions.mjs`). */
export interface WorkerContext { readonly app: LogApplicationSession }
export interface AppOptions {
  /** The topic that has the app's reducer (`makeApp`). */
  readonly topic: string
}

/** Where a Worker has its app from. `get` gives the same module as long as it is the same app, and null if there is none yet. */
export interface Source { get(app: LogApplicationSession): Promise<AppModule | null>; /** The topic that says so, if a log does. */ readonly topic?: string }
/** One that came with the Worker. It is for trying an app out: nobody has checked it. */
export const bundled = (lean: AppModule): Source => ({ get: async () => lean })

/** The app that a Worker serves: `export default provedApp(released(…), …)` is a whole `worker-extensions.mjs`. */
export function provedApp(source: Source, { topic }: AppOptions) {
  return async ({ app }: WorkerContext) => {
    const tabs = new Map<string, Tab>(), waiting = new Set<string>(), hear = new Set<(shown: Shown) => void>()
    let lean: AppModule | null = null
    // As the reducer has it: the person if the log knows them, and else the device
    const me = (): string => app.members().find(m => m.principalHex === app.identity.id)?.accountId ?? app.identity.id

    const show = (id: string, tab: Tab): void => {
      if (!tab.live) return
      const { drawn, places } = tab.live.draw(), top = tab.live.top(), changed: Record<string, Node> = {}, kept = new Map<string, Node>()
      for (const [at, node] of places) {
        const was = tab.places.get(at)
        if (was && was.is === node.is && same(was.inside, node.inside) && same(was.props, node.props)) kept.set(at, was)
        else { changed[at] = node; kept.set(at, node) }
      }
      const gone = [...tab.places.keys()].filter(at => !places.has(at))
      tab.places = kept; tab.top = top
      for (const tell of hear) tell({ tab: id, drawn, answered: tab.answered, top, changed, gone, trouble: tab.trouble, newer: tab.lean !== lean })
    }

    let looking: Promise<void> | null = null, changed = false
    const refresh = (): Promise<void> => {
      changed = true
      return looking ??= (async () => {
        try {
          while (changed) {
            changed = false
            const known: Known = { state: await app.query<Data>(topic, null), me: me() }
            for (const [id, tab] of tabs) {
              if (tab.live) tab.live.told(known); else tab.live = new LiveApp(tab.lean, known)
              show(id, tab)
            }
          }
        } finally { looking = null }
      })()
    }
    const tab = (id: string, lean: AppModule): void => {
      tabs.set(id, { lean, live: null, answered: 0, places: new Map(), top: [], trouble: null })
      for (const old of [...tabs.keys()].slice(0, -TABS)) tabs.delete(old)
    }
    /** Another release leaves alone what is open: somebody may be in the middle of something there. */
    const look = async (): Promise<void> => {
      const is = await source.get(app)
      if (is === lean || is === null) return
      lean = is
      for (const id of waiting) tab(id, lean)
      waiting.clear()
      if (tabs.size > 0) await refresh()
    }
    await look()
    const stop = app.onChange(change => {
      if (source.topic !== undefined && change.changedTopics.includes(source.topic)) look().catch(() => {})
      if (tabs.size > 0 && change.changedTopics.includes(topic)) refresh().catch(() => {})
    })

    /** What was sent and not refused yet. An entry that this device took can still be refused, once one of somebody else's turns out to come before it. */
    const sent = new Map<string, { readonly command: Data; readonly tab: Tab }>()
    const refused = async (operationId: string, code: string): Promise<void> => {
      const it = sent.get(operationId)
      if (!it) return
      sent.delete(operationId)
      it.tab.live!.answered(it.command, code.startsWith(REFUSED) ? code.slice(REFUSED.length) : code)
      await app.acknowledgeRefusal(operationId)
      await refresh()
    }
    const deaf = app.onRefusal(({ operationId, code, withdrawn }) => { if (!withdrawn) refused(operationId, code).catch(() => {}) })
    const send = async (command: Data, id: string, tab: Tab, count: number): Promise<void> => {
      const answer = () => { tab.answered = Math.max(tab.answered, count) }
      const operationId = toHex(crypto.getRandomValues(new Uint8Array(16)))
      sent.set(operationId, { command, tab })
      for (const old of [...sent.keys()].slice(0, -SENT)) sent.delete(old)
      tab.trouble = null
      try {
        const done = await (await app.submit({ updates: [{ topic, command: COMMAND, input: command }], operationId, approved: true })).materialized()
        answer()
        if (done.outcome === 'rejected') return await refused(operationId, done.rejectionCode ?? 'The log refused it')
      } catch (error) {
        // Whether it is on the log isn't known then, so the app isn't told that it was refused
        answer()
        tab.trouble = error instanceof Error ? error.message : String(error)
        return show(id, tab)
      }
      tab.live!.answered(command, null)
      await refresh()
    }
    const open = (id: string): Tab => {
      const tab = tabs.get(id)
      if (!tab?.live) throw Object.assign(new Error('This app is not open here'), { code: 'APP_NOT_OPEN' })
      return tab
    }
    const methods = {
      /** `id`: what the tab calls itself. Where no app has been released yet it shows one as soon as there is. */
      async open(id: string): Promise<void> {
        if (!lean) return void waiting.add(id)
        tab(id, lean)
        await refresh()
      },
      /** The answer comes as soon as the screen has it, and before the log does. */
      async did(id: string, count: number, did: Did): Promise<boolean> {
        const tab = open(id), done = tab.live!.did(did)
        // What the tab holds of a gesture that sent something, such as a card where it was dropped, it holds until the log has that
        if (done?.command == null) tab.answered = Math.max(tab.answered, count)
        show(id, tab)
        if (done?.command != null) void send(done.command, id, tab, count)
        return done !== null
      },
      async close(id: string): Promise<void> { tabs.delete(id); waiting.delete(id) },
    }
    return {
      methods: { 'app.open': methods.open, 'app.did': methods.did, 'app.close': methods.close }, access: { 'app.open': 'read', 'app.did': 'write', 'app.close': 'read' } as const,
      subscribe(tell: (shown: unknown) => void) { hear.add(tell); return () => { hear.delete(tell) } },
      close() { stop(); deaf(); tabs.clear() },
    }
  }
}

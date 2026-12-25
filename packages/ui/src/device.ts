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

/** What the key signs for a command (`Ui.Signed`). `once`: 32 bytes that no other one has. Null: nothing can be signed for it, or the app is of another kind. */
export type Sign = (once: Uint8Array) => Uint8Array | null

interface Placed { readonly part: string; readonly props: Value; readonly plain: Data; readonly on: Value; readonly inside: readonly string[] }
type Drawing = ReadonlyMap<string, Placed>
const SEEN = 256
/** What others made says things when it likes (`Ui.widget`), and by that it could put something under somebody's hand as they press. So for this many milliseconds after it changed what is drawn around it, nothing that somebody does sends anything. */
export const SETTLES = 500
const WIDGET = 'Ui.widget'
export const ROOT = ''

export const same = (a: unknown, b: unknown): boolean => {
  if (a === b) return true
  if (typeof a !== 'object' || typeof b !== 'object' || a === null || b === null || Array.isArray(a) !== Array.isArray(b)) return false
  const x = Object.keys(a), y = Object.keys(b)
  return x.length === y.length && x.every(k => Object.hasOwn(b, k) && same((a as Record<string, unknown>)[k], (b as Record<string, unknown>)[k]))
}

/** Whether two drawings are the same but for what is in widgets. */
const sameAround = (a: Drawing, b: Drawing): boolean => a.size === b.size && [...a].every(([at, x]) => {
  const y = b.get(at)
  return y !== undefined && x.part === y.part && same(x.inside, y.inside) && (x.part === WIDGET ? same(size(x), size(y)) : same(x.plain, y.plain))
})
const size = ({ plain }: Placed): unknown => { const { title, height } = plain as { title: string; height: Data }; return { title, height } }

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
  #stirred = -Infinity
  constructor(private readonly lean: AppModule, known: Known, private readonly clock: () => number = () => performance.now()) {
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
   * would mean something else. Otherwise the app is where that leads, and `command` is what it sends, or null. `sign`: that command's bytes, as of what the device knew then.
   */
  did({ at, event, drawn }: Did): { readonly command: Data | null; readonly sign: Sign } | null {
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
    const known = this.#known, [, model, sends] = lean.read('Prod', lean.call(this.#app.next, known, this.#model, lean.into('happens', here.happens))), [is, command] = lean.read('Option', sends)
    const widget = this.#now().get(at)!.part === WIDGET
    if (is === 'some' && !widget && this.clock() - this.#stirred < SETTLES) return null
    // What the new model is has to be known before what it was is let go
    const before = widget ? this.#now() : null
    this.#model = lean.now(model)
    this.#drawing = null
    if (before && !sameAround(before, this.#now())) this.#stirred = this.clock()
    return { command: is === 'some' ? lean.out('command', command) : null, sign: once => {
      if (lean.signed === null) return null
      const [, , bytes] = lean.read('Ui.Signed', lean.roots[lean.signed]), [is, made] = lean.read('Option', lean.call(bytes, lean.read('Ui.Known', known)[1], command, once))
      return is === 'some' ? lean.bytesOf(made) : null
    } }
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

/** Hears what became of a command: why it was refused, or null if it was taken. */
export type Heard = (id: string, why: string | null) => Promise<void>
/** Where an app's state is and its commands go. What it says is what the app goes by, so this is trusted. */
export interface World {
  /** What there is to know now, or null as long as there is nothing for the app yet. */
  known(): Promise<Known | null>
  /** Whether that may be another after these topics changed. */
  concerns(topics: readonly string[]): boolean
  /** Sends a command, and says what became of it as `Heard` does. It throws if that isn't known. `id`: 32 hex digits that no other command has. */
  send(id: string, command: Data, sign: Sign): Promise<string | null>
  close(): void
}
/** `later`: for what becomes of a command after `send` said something else, or didn't know. */
export type MakeWorld<C extends WorkerContext = WorkerContext> = (context: C, later: Heard) => Promise<World> | World

/** For an app over a topic that has its rules (`Ui.Rules`, `bindRules`). */
export const ofTopic = (topic: string): MakeWorld => ({ app }, later) => {
  const why = (code: string): string => (code.startsWith(REFUSED) ? code.slice(REFUSED.length) : code)
  const refused = async (id: string, code: string): Promise<string> => { await app.acknowledgeRefusal(id); return why(code) }
  const deaf = app.onRefusal(({ operationId, code, withdrawn }) => { if (!withdrawn && mine.has(operationId)) refused(operationId, code).then(said => later(operationId, said)).catch(() => {}) }), mine = new Set<string>()
  return {
    // As the reducer has it: the person if the log knows them, and else the device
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

/** Where a Worker has its app from. `get` gives the same module as long as it is the same app, and null if there is none yet. */
export interface Source { get(app: LogApplicationSession): Promise<AppModule | null>; /** The topic that says so, if a log does. */ readonly topic?: string }
/** One that came with the Worker. It is for trying an app out: nobody has checked it. */
export const bundled = (lean: AppModule): Source => ({ get: async () => lean })

/** The app that a Worker serves: `export default provedApp(released(…), ofTopic(…))` is a whole `worker-extensions.mjs`. */
export function provedApp<C extends WorkerContext>(source: Source, makeWorld: MakeWorld<C>) {
  return async (context: C) => {
    const { app } = context
    const tabs = new Map<string, Tab>(), waiting = new Set<string>(), hear = new Set<(shown: Shown) => void>()
    let lean: AppModule | null = null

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
            const known = await world.known()
            if (known) for (const [id, tab] of tabs) {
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
      let is: AppModule | null
      try { is = await source.get(app) } catch (error) {
        const trouble = `This device can't load the app. ${error instanceof Error ? error.message : String(error)}`
        for (const id of waiting) for (const tell of hear) tell({ tab: id, drawn: 0, answered: 0, top: [], changed: {}, gone: [], trouble, newer: false })
        return
      }
      if (is === lean || is === null) return
      lean = is
      for (const id of waiting) tab(id, lean)
      waiting.clear()
      if (tabs.size > 0) await refresh()
    }
    /** What was sent and not refused yet. An entry that this device took can still be refused, once one of somebody else's turns out to come before it. */
    const sent = new Map<string, { readonly command: Data; readonly tab: Tab }>()
    const heard: Heard = async (id, why) => {
      const it = sent.get(id)
      if (!it) return
      if (why !== null) sent.delete(id)
      it.tab.trouble = null
      it.tab.live!.answered(it.command, why)
      await refresh()
    }
    const send = async (command: Data, sign: Sign, id: string, tab: Tab, count: number): Promise<void> => {
      const answer = () => { tab.answered = Math.max(tab.answered, count) }, operationId = toHex(crypto.getRandomValues(new Uint8Array(16)))
      sent.set(operationId, { command, tab })
      for (const old of [...sent.keys()].slice(0, -SENT)) sent.delete(old)
      tab.trouble = null
      let why: string | null
      try { why = await world.send(operationId, command, sign) } catch (error) {
        // Whether it is on the log isn't known then, so the app isn't told that it was refused
        answer()
        tab.trouble = `This device could not write that to the log. ${error instanceof Error ? error.message : String(error)}`
        return show(id, tab)
      }
      answer()
      await heard(operationId, why)
    }
    const world = await makeWorld(context, heard)
    const stop = app.onChange(change => {
      // What it lacked may have come with anything
      if (waiting.size > 0 || (source.topic !== undefined && change.changedTopics.includes(source.topic))) look().catch(() => {})
      if (tabs.size > 0 && world.concerns(change.changedTopics)) refresh().catch(() => {})
    })
    await look()
    const open = (id: string): Tab => {
      const tab = tabs.get(id)
      if (!tab?.live) throw Object.assign(new Error('This app is not open here'), { code: 'APP_NOT_OPEN' })
      return tab
    }
    const methods = {
      /** `id`: what the tab calls itself. Where no app has been released yet it shows one as soon as there is. */
      async open(id: string): Promise<void> {
        if (!lean) { waiting.add(id); return await look() }
        tab(id, lean)
        await refresh()
      },
      /** The answer comes as soon as the screen has it, and before the log does. */
      async did(id: string, count: number, did: Did): Promise<boolean> {
        const tab = open(id), done = tab.live!.did(did)
        // What the tab holds of a gesture that sent something, such as a card where it was dropped, it holds until the log has that
        if (done?.command == null) tab.answered = Math.max(tab.answered, count)
        show(id, tab)
        if (done?.command != null) void send(done.command, done.sign, id, tab, count)
        return done !== null
      },
      async close(id: string): Promise<void> { tabs.delete(id); waiting.delete(id) },
    }
    return {
      methods: { 'app.open': methods.open, 'app.did': methods.did, 'app.close': methods.close }, access: { 'app.open': 'read', 'app.did': 'write', 'app.close': 'read' } as const,
      subscribe(tell: (shown: unknown) => void) { hear.add(tell); return () => { hear.delete(tell) } },
      close() { stop(); world.close(); tabs.clear() },
    }
  }
}

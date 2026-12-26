/**
 * Three-context separation (Spec 19 §3):
 * - Tab (`screen.ts`, `seen.ts`): draws pinned libraries, fills sending places from `means`, checks gestures.
 * - App Worker (`LiveApp`): runs `Model`, `view`, `next`; NEVER holds keys or writes to the log.
 * - Guard Worker (`CommandGuard` + `provedApp`): holds the key, checks `means`, enforces one-gesture-one-command,
 *   manages Top-Layer confirmation sheets, and is the sole writer to the log.
 */
import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
import { COMES, STATIC_SEND, type AppModule, type Event, type HandlerKind, type Inside, type Is, type Node, type PlaceKind } from './app.js'
import { CommandGuard, sameData, type Known, type PendingSheet, type Sign } from './guard.js'
import type { Data, Value } from './translate.js'

export type { Known, PendingSheet, Sign }
export const same = sameData

/** `name`: the handler that heard it. `drawn`: the number of the drawing that somebody saw. `seen`: readable texts on what they acted on. */
export interface Did { readonly at: string; readonly name: string; readonly event: Event; readonly drawn: number; readonly seen: readonly string[] }

interface Placed { readonly node: Node; /** The `Ui.View` there. */ readonly view: Value }
interface Drawing { readonly places: ReadonlyMap<string, Placed>; /** Those that lie in no other. */ readonly top: readonly string[] }
const SEEN = 256
export const ROOT = ''

export type StepResult =
  | { readonly kind: 'local' }
  | { readonly kind: 'send'; readonly command: Data; readonly sign: Sign; readonly sheet?: undefined }
  | { readonly kind: 'sheet'; readonly sheet: PendingSheet }
  | { readonly kind: 'unread'; readonly unread: readonly string[] }

/**
 * One app in one tab (`App Worker` + `CommandGuard`).
 * In-process for unit tests and single-worker setups, and wire-compatible with separate App/Guard Workers via `appWorker` + `guardWorker`.
 */
export class LiveApp {
  readonly #app: { readonly next: Value; readonly answered: Value; readonly view: Value }
  readonly #guard: CommandGuard
  #model: Value
  #known: Value
  #knownPlain: Known
  #drawing: Drawing | null = null
  #seen = new Map<number, { readonly val: Value; readonly plain: Known }>()
  #count = 0
  #gestureSeq = 0
  #pendingSheet: { readonly sheet: PendingSheet; readonly after: Value | null } | null = null

  constructor(private readonly lean: AppModule, known: Known, guard?: CommandGuard) {
    const [, , , start, next, answered, view] = lean.read('Ui.App', lean.roots[lean.app])
    this.#app = { next, answered, view }
    this.#guard = guard ?? new CommandGuard(lean)
    this.#model = start
    this.#knownPlain = known
    this.#known = this.#knows(known)
  }

  get guard(): CommandGuard { return this.#guard }
  get pendingSheet(): PendingSheet | null { return this.#pendingSheet?.sheet ?? null }

  #knows({ state, me }: Known): Value { return this.lean.make('Ui.Known', 'mk', this.lean.into('state', state), me) }
  told(known: Known): void { this.#knownPlain = known; this.#known = this.#knows(known); this.#drawing = null }

  /** What became of a command: `why` is null if the log took it. */
  answered(command: Data, why: string | null): void {
    const { lean } = this
    this.#model = lean.call(this.#app.answered, this.#model, lean.into('command', command), why === null ? lean.make('Option', 'none') : lean.make('Option', 'some', why))
    this.#drawing = null
  }

  /** What is on the screen now, by its places. Sending places are pre-filled directly from the Guard's `means`. */
  draw(): { readonly drawn: number; readonly places: ReadonlyMap<string, Node>; readonly top: readonly string[] } {
    this.#seen.set(++this.#count, { val: this.#known, plain: this.#knownPlain })
    this.#seen.delete(this.#count - SEEN)
    const { places, top } = this.#now()
    return { drawn: this.#count, places: new Map([...places].map(([at, { node }]) => [at, node])), top }
  }

  #now(): Drawing { return this.#drawing ??= this.#view(this.#known, this.#knownPlain) }

  #view(known: Value, plainKnown: Known): Drawing {
    const { read, now, call, out, items, roots } = this.lean, places = new Map<string, Placed>()
    const lay = (view: Value, at: string, into: Inside[]): void => {
      const keys = new Set<string>()
      let i = 0
      for (let [is, a, b] = read('Ui.View', view); ; [is, a, b] = read('Ui.View', view)) {
        one(is === 'both' ? a : view, `${at}/${i++}`, at, keys, into)
        if (is !== 'both') return
        view = b
      }
    }
    const one = (view: Value, at: string, around: string, keys: Set<string>, into: Inside[]): void => {
      const [is, a, b, on, within] = read('Ui.View', view)
      if (is === 'text') into.push({ text: now(a) })
      if (is === 'both') lay(view, at, into)
      if (is === 'slot') { const inside: Inside[] = []; lay(b, at, inside); into.push({ slot: now(a), inside }) }
      if (is === 'named') {
        const key = encodeURIComponent(now(a))
        let mine = key
        for (let n = 2; keys.has(mine); n++) mine = `${key}~${n}`
        keys.add(mine)
        lay(b, `${around}/:${mine}`, into)
      }
      if (is !== 'el') return
      const inside: Inside[] = []
      into.push(at)
      const isPlain = out('is', b) as unknown as Is
      const handlers = items(on).map(o => {
        const [how, name, pk] = read('Ui.On', o)
        const kind = (how as string).startsWith('send') ? out('placeKind', pk) as PlaceKind : undefined
        return (kind ? [now(name), how, kind] : [now(name), how]) as Node['on'][number]
      })
      // If this element carries a static `sendHere` command, ask the Guard for `means` so the renderer fills it directly
      let sending: Node['sending']
      const [hasStatic, pair] = read('Option', call(roots[STATIC_SEND], null, null, view))
      if (hasStatic === 'some') {
        const [, pkVal, cmdVal] = read('Prod', pair)
        const pk = out('placeKind', pkVal) as PlaceKind, cmd = out('command', cmdVal)
        const sentence = this.#guard.means(plainKnown, cmd)
        if (sentence && sentence.kind === pk) sending = { kind: pk, sentence }
      }
      places.set(at, { view, node: { el: now(a), is: isPlain, on: handlers, inside, ...(sending ? { sending } : {}) } })
      lay(within, at, inside)
    }
    const top: Inside[] = []
    lay(call(this.#app.view, known, this.#model), ROOT, top)
    return { places, top: top.map(x => { if (typeof x === 'string') return x; throw new Error('What an app draws has to be in an element') }) }
  }

  #comes({ places }: Drawing, { at, name, event }: Did): { readonly outcome: Value; readonly kind: 'local_' | 'send' } | null {
    const { call, read, into, roots } = this.lean, there = places.get(at)
    if (!there) return null
    const [is, both] = read('Option', call(roots[COMES], null, null, name, into('event', event), there.view))
    if (is === 'none') return null
    const [, , outcome] = read('Prod', both)
    const [oKind] = read('Ui.Outcome', outcome)
    return { outcome, kind: oKind as 'local_' | 'send' }
  }

  /**
   * Process a gesture from the tab. Local events update the App Worker model immediately;
   * sending gestures are gated by `CommandGuard` (truthful `means`, one-gesture-one-command, visibility, Top-Layer sheet).
   */
  did(did: Did, tab = 'local', gestureId = ++this.#gestureSeq): StepResult | null {
    const { lean } = this, saw = this.#seen.get(did.drawn)
    if (saw === undefined) return null
    let here: { readonly outcome: Value; readonly kind: 'local_' | 'send' } | null
    try {
      here = this.#comes(this.#now(), did)
    } catch (error) {
      if ((error as { code?: unknown }).code === 'NOT_OF_ITS_FORM') return null
      throw error
    }
    if (!here) return null

    if (here.kind === 'local_') {
      const [, e] = lean.read('Ui.Outcome', here.outcome)
      this.#model = lean.now(lean.call(this.#app.next, this.#known, this.#model, e))
      this.#drawing = null
      return { kind: 'local' }
    }

    const [, pkVal, cmdVal, afterVal] = lean.read('Ui.Outcome', here.outcome)
    const pk = lean.out('placeKind', pkVal) as PlaceKind
    const command = lean.out('command', cmdVal)
    const decision = this.#guard.check({
      tab, gestureId, current: this.#knownPlain, seenState: saw.plain, kind: pk, command, seenWords: did.seen, drawn: did.drawn,
    })

    if (!decision.ok) {
      if (decision.reason === 'unread') return { kind: 'unread', unread: decision.unread! }
      if (decision.reason === 'sheet_pending') {
        this.#pendingSheet = { sheet: decision.sheet!, after: afterVal }
        return { kind: 'sheet', sheet: decision.sheet! }
      }
      return null
    }

    this.#applyAfter(afterVal)
    return { kind: 'send', command: decision.command, sign: decision.sign }
  }

  /** Confirm a Guard-rendered Top-Layer sheet after a fresh trusted hand click on the sheet's commit button. */
  confirmSheet(tab: string, sheetId: string, seenWords: readonly string[], gestureId = ++this.#gestureSeq): StepResult | null {
    const pending = this.#pendingSheet
    if (!pending || pending.sheet.id !== sheetId) return null
    this.#pendingSheet = null
    const decision = this.#guard.confirmSheet({ tab, sheetId, gestureId, current: this.#knownPlain, seenWords })
    if (!decision.ok) return decision.reason === 'unread' ? { kind: 'unread', unread: decision.unread! } : null
    this.#applyAfter(pending.after)
    return { kind: 'send', command: decision.command, sign: decision.sign }
  }

  cancelSheet(tab: string, sheetId: string): void {
    if (this.#pendingSheet?.sheet.id === sheetId) this.#pendingSheet = null
    this.#guard.cancelSheet(tab, sheetId)
  }

  #applyAfter(afterVal: Value | null): void {
    if (!afterVal) return
    const [hasAfter, e] = this.lean.read('Option', afterVal)
    if (hasAfter === 'some') {
      this.#model = this.lean.now(this.lean.call(this.#app.next, this.#known, this.#model, e))
      this.#drawing = null
    }
  }
}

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

/** The app and Guard that the Worker serves: `export default provedApp(released(…), ofTopic(…))`. */
export function provedApp<C extends WorkerContext>(source: Source, makeWorld: MakeWorld<C>) {
  return async (context: C) => {
    const { app } = context
    const tabs = new Map<string, Tab>(), waiting = new Set<string>(), hear = new Set<(shown: Shown) => void>()
    let lean: AppModule | null = null

    const show = (id: string, tab: Tab): void => {
      if (!tab.live) return
      const { drawn, places, top } = tab.live.draw(), changed: Record<string, Node> = {}, kept = new Map<string, Node>()
      for (const [at, node] of places) {
        const was = tab.places.get(at)
        if (was && same(was, node)) kept.set(at, was)
        else { changed[at] = node; kept.set(at, node) }
      }
      const gone = [...tab.places.keys()].filter(at => !places.has(at))
      tab.places = kept; tab.top = top
      for (const tell of hear) tell({ tab: id, drawn, answered: tab.answered, top, changed, gone, sheet: tab.live.pendingSheet, trouble: tab.trouble, newer: tab.lean !== lean })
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
        answer()
        tab.trouble = `This device could not write that to the log. ${error instanceof Error ? error.message : String(error)}`
        return show(id, tab)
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
      if (!tab?.live) throw Object.assign(new Error('This app is not open here'), { code: 'APP_NOT_OPEN' })
      return tab
    }
    const methods = {
      async open(id: string): Promise<void> {
        if (!lean) { waiting.add(id); return await look() }
        tab(id, lean)
        await refresh()
      },
      async did(id: string, count: number, did: Did): Promise<boolean> {
        const tab = open(id), done = tab.live!.did(did, id, count)
        if (done?.kind === 'unread') {
          tab.answered = Math.max(tab.answered, count)
          tab.trouble = `Nothing was sent, because this could not be read there: ${done.unread.join(', ')}`
          show(id, tab)
          return false
        }
        tab.trouble = null
        if (done?.kind !== 'send') tab.answered = Math.max(tab.answered, count)
        show(id, tab)
        if (done?.kind === 'send') void send(done.command, done.sign, id, tab, count)
        return done !== null
      },
      /** Confirm a Guard-rendered Top-Layer confirmation sheet. */
      async confirm(id: string, count: number, sheetId: string, seen: readonly string[]): Promise<boolean> {
        const tab = open(id), done = tab.live!.confirmSheet(id, sheetId, seen, count)
        if (done?.kind === 'unread') {
          tab.answered = Math.max(tab.answered, count)
          tab.trouble = `Nothing was sent, because this could not be read there: ${done.unread.join(', ')}`
          show(id, tab)
          return false
        }
        tab.trouble = null
        if (done?.kind !== 'send') tab.answered = Math.max(tab.answered, count)
        show(id, tab)
        if (done?.kind === 'send') void send(done.command, done.sign, id, tab, count)
        return done !== null
      },
      async cancel(id: string, sheetId: string): Promise<void> {
        const tab = open(id)
        tab.live!.cancelSheet(id, sheetId)
        tab.trouble = null
        show(id, tab)
      },
      /** Tier-1 external UI proposal: opens a Guard Top-Layer sheet for a candidate command. */
      async propose(id: string, command: Data): Promise<PendingSheet | null> {
        const tab = open(id), known = await world.known()
        if (!known) return null
        const sheet = tab.live!.guard.proposeExternal(id, known, command, tab.answered)
        show(id, tab)
        return sheet
      },
      async close(id: string): Promise<void> { tabs.delete(id); waiting.delete(id) },
    }
    return {
      methods: { 'app.open': methods.open, 'app.did': methods.did, 'app.confirm': methods.confirm, 'app.cancel': methods.cancel, 'app.propose': methods.propose, 'app.close': methods.close },
      access: { 'app.open': 'read', 'app.did': 'write', 'app.confirm': 'write', 'app.cancel': 'write', 'app.propose': 'write', 'app.close': 'read' } as const,
      subscribe(tell: (shown: unknown) => void) { hear.add(tell); return () => { hear.delete(tell) } },
      close() { stop(); world.close(); tabs.clear() },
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

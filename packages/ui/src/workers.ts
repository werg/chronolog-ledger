/**
 * Three-context Web Worker isolation (Spec 19 §3):
 *
 *   [ Tab: screen.ts + seen.ts ]
 *        │  (Guard-stamped Nodes, gestures, Top-Layer sheet confirmations)
 *        ▼
 *   [ Guard Worker ] ◀── isolated Worker holding key, World/log session, authoritative state history,
 *        │               CommandGuard (Rattle-proved guard.wasm), and pending Top-Layer sheets
 *        │  (MessagePort: state revs & gesture queries; NEVER shares keys or log session)
 *        ▼
 *   [ App Worker ]   ◀── isolated Worker running ONLY Model / view / next / answered
 *                        (NO signing key, NO CommandGuard, NO World, NO authority over state or means)
 *
 * Security invariant: even a compromised App Worker cannot spoof `current`/`seenState`, forge `means`,
 * bypass `guard.wasm`, emit two commands per gesture, or confirm a Guard Top-Layer sheet.
 */
import { COMES, STATIC_SEND, type AppModule, type Event, type Inside, type Is, type Node, type PlaceKind, type Read, type Sentence } from './app.js'
import { CommandGuard, sameData, type Decision, type Known, type PendingSheet, type Refusal, type Sign } from './guard.js'
import type { ProvedGuardWasm } from './guard-wasm.js'
import type { Data, Value } from './translate.js'

const ROOT = ''
const SEEN = 256

/** Raw element tree returned by the isolated App Worker before the Guard stamps `means` into sending places. */
export interface AppRawDrawing {
  readonly places: readonly (readonly [at: string, node: Node])[]
  readonly top: readonly string[]
  /** Candidate static `sendHere` bindings extracted from `Ui.View`; Guard validates and fills `node.sending`. */
  readonly staticSends: readonly { readonly at: string; readonly kind: PlaceKind; readonly command: Data }[]
}

/** Messages from Guard Worker → App Worker. */
export type GuardToApp =
  | { readonly type: 'state'; readonly id: number; readonly rev: number; readonly known: Known }
  | { readonly type: 'gesture'; readonly id: number; readonly at: string; readonly name: string; readonly event: Event }
  | { readonly type: 'commit'; readonly id: number; readonly pendingId: number }
  | { readonly type: 'discard'; readonly pendingId: number }
  | { readonly type: 'answered'; readonly id: number; readonly command: Data; readonly why: string | null }

/** Messages from App Worker → Guard Worker (NEVER carries signing authority or authoritative state). */
export type AppToGuard =
  | { readonly type: 'drawn'; readonly id: number; readonly drawing: AppRawDrawing }
  | { readonly type: 'gesture.none'; readonly id: number }
  | { readonly type: 'gesture.local'; readonly id: number; readonly drawing: AppRawDrawing }
  | { readonly type: 'gesture.send'; readonly id: number; readonly pendingId: number; readonly placeKind: PlaceKind; readonly command: Data }

export type PortLike = Pick<MessagePort, 'postMessage' | 'addEventListener'> & { start?: () => void }

/**
 * Isolated **App Worker** side: holds ONLY `Model`, `view`, `next`, `answered`.
 * Has zero access to keys, `CommandGuard`, `Signed.bytes`, or `LogApplicationSession`.
 */
export function serveAppWorkerPort(lean: AppModule, port: PortLike): void {
  const [, , , start, next, answeredFn, viewFn] = lean.read('Ui.App', lean.roots[lean.app])
  let model: Value = start
  let knownVal: Value | null = null
  let currentViews = new Map<string, Value>()
  const pendingAfter = new Map<number, Value | null>()
  let pendingSeq = 0

  const drawRaw = (): AppRawDrawing => {
    if (!knownVal) return { places: [], top: [], staticSends: [] }
    const { read, now, call, out, items, roots } = lean
    const places: [string, Node][] = []
    const views = new Map<string, Value>()
    const staticSends: { readonly at: string; readonly kind: PlaceKind; readonly command: Data }[] = []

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
      const [hasStatic, pair] = read('Option', call(roots[STATIC_SEND], null, null, view))
      if (hasStatic === 'some') {
        const [, pkVal, cmdVal] = read('Prod', pair)
        staticSends.push({ at, kind: out('placeKind', pkVal) as PlaceKind, command: out('command', cmdVal) })
      }
      views.set(at, view)
      places.push([at, { el: now(a), is: isPlain, on: handlers, inside }])
      lay(within, at, inside)
    }

    const top: Inside[] = []
    lay(call(viewFn, knownVal, model), ROOT, top)
    currentViews = views
    return {
      places,
      top: top.map(x => { if (typeof x === 'string') return x; throw new Error('What an app draws has to be in an element') }),
      staticSends,
    }
  }

  port.addEventListener('message', (event: MessageEvent<GuardToApp>) => {
    const msg = event.data
    if (msg.type === 'state') {
      knownVal = lean.make('Ui.Known', 'mk', lean.into('state', msg.known.state), msg.known.me)
      port.postMessage({ type: 'drawn', id: msg.id, drawing: drawRaw() } satisfies AppToGuard)
    } else if (msg.type === 'gesture') {
      const there = currentViews.get(msg.at)
      if (!there) { port.postMessage({ type: 'gesture.none', id: msg.id } satisfies AppToGuard); return }
      let comesRes: Value
      try {
        comesRes = lean.call(lean.roots[COMES], null, null, msg.name, lean.into('event', msg.event), there)
      } catch (error) {
        if ((error as { code?: unknown }).code === 'NOT_OF_ITS_FORM') {
          port.postMessage({ type: 'gesture.none', id: msg.id } satisfies AppToGuard)
          return
        }
        throw error
      }
      const [is, both] = lean.read('Option', comesRes)
      if (is === 'none') { port.postMessage({ type: 'gesture.none', id: msg.id } satisfies AppToGuard); return }
      const [, , outcome] = lean.read('Prod', both)
      const [oKind, a, b, c] = lean.read('Ui.Outcome', outcome)
      if (oKind === 'local_') {
        model = lean.now(lean.call(next, knownVal!, model, a))
        port.postMessage({ type: 'gesture.local', id: msg.id, drawing: drawRaw() } satisfies AppToGuard)
      } else {
        const pendingId = ++pendingSeq
        pendingAfter.set(pendingId, c)
        if (pendingAfter.size > 64) {
          const oldest = pendingAfter.keys().next().value
          if (oldest !== undefined) pendingAfter.delete(oldest)
        }
        port.postMessage({
          type: 'gesture.send',
          id: msg.id,
          pendingId,
          placeKind: lean.out('placeKind', a) as PlaceKind,
          command: lean.out('command', b),
        } satisfies AppToGuard)
      }
    } else if (msg.type === 'commit') {
      const afterVal = pendingAfter.get(msg.pendingId) ?? null
      pendingAfter.delete(msg.pendingId)
      if (afterVal && knownVal) {
        const [hasAfter, e] = lean.read('Option', afterVal)
        if (hasAfter === 'some') model = lean.now(lean.call(next, knownVal, model, e))
      }
      port.postMessage({ type: 'drawn', id: msg.id, drawing: drawRaw() } satisfies AppToGuard)
    } else if (msg.type === 'discard') {
      pendingAfter.delete(msg.pendingId)
    } else if (msg.type === 'answered') {
      model = lean.call(
        answeredFn,
        model,
        lean.into('command', msg.command),
        msg.why === null ? lean.make('Option', 'none') : lean.make('Option', 'some', msg.why),
      )
      port.postMessage({ type: 'drawn', id: msg.id, drawing: drawRaw() } satisfies AppToGuard)
    }
  })
  port.start?.()
}

export interface GuardFrame {
  readonly drawn: number
  readonly places: ReadonlyMap<string, Node>
  readonly top: readonly string[]
  readonly sheet: PendingSheet | null
}

export type GuardStepResult =
  | { readonly kind: 'local'; readonly frame: GuardFrame }
  | { readonly kind: 'send'; readonly command: Data; readonly sign: Sign; readonly frame: GuardFrame }
  | { readonly kind: 'sheet'; readonly sheet: PendingSheet; readonly frame: GuardFrame }
  | { readonly kind: 'refused'; readonly why: Refusal; readonly frame: GuardFrame }
  | null

/** What a tab says of a gesture. `name`: the handler that heard it. `drawn`: the drawing that somebody saw. `press`: which press of their hand it was. `read`: what stood where they acted, for what sends. */
export interface Did { readonly at: string; readonly name: string; readonly event: Event; readonly drawn: number; readonly press: number; readonly read: Read | null }

/**
 * Isolated **Guard Worker** host connected to a separate App Worker over `appPort`.
 * The Guard owns:
 * - authoritative state history (`drawn -> Known`)
 * - Guard-filled `node.sending` sentences (`drawn -> Map<at, Sentence>`)
 * - Rattle-proved `CommandGuard` (`guard.wasm`)
 * - pending Top-Layer confirmation sheets (`PendingSheet`)
 */
export class GuardWorkerController {
  readonly guard: CommandGuard
  #reqId = 0
  #rev = 0
  #drawn = 0
  #currentKnown: Known | null = null
  #lastDrawing: AppRawDrawing = { places: [], top: [], staticSends: [] }
  #lastFrame: GuardFrame = { drawn: 0, places: new Map(), top: [], sheet: null }
  readonly #history = new Map<number, { readonly known: Known; readonly rendered: ReadonlyMap<string, Sentence> }>()
  readonly #waiting = new Map<number, (msg: AppToGuard) => void>()
  #pendingSheet: { readonly sheet: PendingSheet; readonly pendingId: number | null } | null = null
  /** Strict FIFO serialization across async App Worker RPCs so concurrent clicks never race `Model` transitions (`no_second`). */
  #serial: Promise<unknown> = Promise.resolve()

  #enqueue<T>(fn: () => Promise<T>): Promise<T> {
    const run = this.#serial.then(fn, fn)
    this.#serial = run.then(() => undefined, () => undefined)
    return run
  }

  constructor(
    lean: AppModule,
    private readonly appPort: PortLike,
    wasm?: ProvedGuardWasm,
  ) {
    this.guard = new CommandGuard(lean, wasm)
    appPort.addEventListener('message', (event: MessageEvent<AppToGuard>) => {
      const msg = event.data
      const resolve = this.#waiting.get(msg.id)
      if (resolve) { this.#waiting.delete(msg.id); resolve(msg) }
    })
    appPort.start?.()
  }

  get frame(): GuardFrame { return this.#lastFrame }
  get pendingSheet(): PendingSheet | null { return this.#pendingSheet?.sheet ?? null }

  #rpc(msg: GuardToApp & { readonly id: number }): Promise<AppToGuard> {
    return new Promise(resolve => {
      this.#waiting.set(msg.id, resolve)
      this.appPort.postMessage(msg)
    })
  }

  /** Stamp an untrusted App Worker drawing with Guard-computed `means` sentences and record authoritative history. */
  #stamp(raw: AppRawDrawing): GuardFrame {
    this.#lastDrawing = raw
    const known = this.#currentKnown!
    const sends = new Map<string, Node['sending']>(), rendered = new Map<string, Sentence>()
    for (const { at, kind, command } of raw.staticSends) {
      const sentence = this.guard.means(known, command)
      // The Guard asks for a sheet by itself, whatever place the app has for the command
      const is = sentence && (sentence.kind === kind || sentence.kind === 'sheet') ? { kind: sentence.kind, sentence } : null
      sends.set(at, is)
      if (is && is.kind !== 'sheet') rendered.set(at, is.sentence)
    }
    const places = new Map<string, Node>()
    // Whatever an app itself says of `sending` goes
    for (const [at, { el, is, on, inside }] of raw.places) places.set(at, { el, is, on, inside, ...(sends.has(at) ? { sending: sends.get(at)! } : {}) })
    const drawn = ++this.#drawn
    this.#history.set(drawn, { known, rendered })
    this.#history.delete(drawn - SEEN)
    this.#lastFrame = { drawn, places, top: raw.top, sheet: this.pendingSheet }
    return this.#lastFrame
  }

  told(known: Known): Promise<GuardFrame> {
    return this.#enqueue(async () => {
      this.#currentKnown = known
      const id = ++this.#reqId, rev = ++this.#rev
      const reply = await this.#rpc({ type: 'state', id, rev, known })
      if (reply.type !== 'drawn') throw new Error(`Unexpected App Worker reply to state: ${reply.type}`)
      return this.#stamp(reply.drawing)
    })
  }

  answered(command: Data, why: string | null): Promise<GuardFrame> {
    return this.#enqueue(async () => {
      const id = ++this.#reqId
      const reply = await this.#rpc({ type: 'answered', id, command, why })
      if (reply.type !== 'drawn') throw new Error(`Unexpected App Worker reply to answered: ${reply.type}`)
      return this.#stamp(reply.drawing)
    })
  }

  #refused(why: Refusal): GuardStepResult { return { kind: 'refused', why, frame: this.#lastFrame } }

  did(tab: string, { at, name, event, drawn, press, read }: Did): Promise<GuardStepResult> {
    return this.#enqueue(async () => {
      const saw = this.#history.get(drawn)
      if (!saw || !this.#currentKnown) return null
      const reply = await this.#rpc({ type: 'gesture', id: ++this.#reqId, at, name, event })
      if (reply.type === 'gesture.local') return { kind: 'local', frame: this.#stamp(reply.drawing) }
      if (reply.type !== 'gesture.send') return null
      const { command, pendingId } = reply
      const is = this.guard.check({ by: { tab, press, at }, now: this.#currentKnown, then: saw.known, stood: reply.placeKind === 'action' && event[0] === 'here' ? saw.rendered.get(at) : undefined, kind: reply.placeKind, command, seen: read })
      if (is.go === 'send') return await this.#go(is, pendingId)
      if (is.go === 'sheet') {
        if (this.#pendingSheet?.pendingId != null) this.#forget(this.#pendingSheet.pendingId)
        this.#pendingSheet = { sheet: is.sheet, pendingId }
        return { kind: 'sheet', sheet: is.sheet, frame: this.#lastFrame = { ...this.#lastFrame, sheet: is.sheet } }
      }
      this.#forget(pendingId)
      return this.#refused(is.why)
    })
  }

  #forget(pendingId: number): void { this.appPort.postMessage({ type: 'discard', pendingId } satisfies GuardToApp) }
  /** The app hears that its command goes out, and draws what comes of that for itself. */
  async #go({ command, sign }: Extract<Decision, { go: 'send' }>, pendingId: number | null): Promise<GuardStepResult> {
    const done = pendingId === null ? null : await this.#rpc({ type: 'commit', id: ++this.#reqId, pendingId })
    return { kind: 'send', command, sign, frame: done?.type === 'drawn' ? this.#stamp(done.drawing) : this.#lastFrame = { ...this.#lastFrame, sheet: this.pendingSheet } }
  }

  /** A command that no place of the app stands for (`CommandGuard.propose`). */
  propose(tab: string, command: Data): PendingSheet | null {
    if (!this.#currentKnown) return null
    const sheet = this.guard.propose(tab, this.#currentKnown, command)
    if (!sheet) return null
    if (this.#pendingSheet?.pendingId != null) this.#forget(this.#pendingSheet.pendingId)
    this.#pendingSheet = { sheet, pendingId: null }
    this.#lastFrame = { ...this.#lastFrame, sheet }
    return sheet
  }

  confirm(tab: string, id: string, press: number, read: Read | null): Promise<GuardStepResult> {
    return this.#enqueue(async () => {
      const it = this.#pendingSheet
      if (!it || it.sheet.id !== id || !this.#currentKnown) return null
      const is = this.guard.confirm({ by: { tab, press, at: id }, id, now: this.#currentKnown, seen: read })
      if (is.go === 'send') { this.#pendingSheet = null; return await this.#go(is, it.pendingId) }
      // Somebody who couldn't read all of it can try again. If it isn't what it was, the sheet goes
      if (is.go === 'no' && is.why.reason === 'changed') this.cancelSheet(tab, id)
      return is.go === 'no' ? this.#refused(is.why) : null
    })
  }

  cancelSheet(tab: string, sheetId: string): GuardFrame {
    const pending = this.#pendingSheet
    if (pending?.sheet.id === sheetId) {
      this.#pendingSheet = null
      if (pending.pendingId !== null) this.appPort.postMessage({ type: 'discard', pendingId: pending.pendingId } satisfies GuardToApp)
    }
    this.guard.cancel(tab, sheetId)
    this.#lastFrame = { ...this.#lastFrame, sheet: this.pendingSheet }
    return this.#lastFrame
  }
}

/** Convenience: wire an isolated App Worker pair over a `MessageChannel` (usable in Node, Worker, or Browser). */
export function createIsolatedPair(lean: AppModule, portForGuard: PortLike, portForApp: PortLike, wasm?: ProvedGuardWasm): GuardWorkerController {
  serveAppWorkerPort(lean, portForApp)
  return new GuardWorkerController(lean, portForGuard, wasm)
}

export { sameData }

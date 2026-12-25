/// <reference lib="dom" />
/// <reference lib="dom.iterable" />
/**
 * What a tab has of an app: it draws the components that the Worker names, and says what somebody did with them. Nothing here knows what an app is about, and nothing that it
 * says counts unless the component's description allows it there.
 */
import { createContext, Fragment, memo, useCallback, useContext, useMemo, useState, useSyncExternalStore, type ReactNode } from 'react'
import { createRoot } from 'react-dom/client'
import type { Node } from '../app.js'
import type { Catalogue } from '../catalogue.js'
import type { Did, Shown } from '../device.js'

/** `say`: somebody did this. `inside`: what lies in it. */
export interface Part<K extends keyof Catalogue> { readonly props: Catalogue[K]['props']; readonly say: (event: Catalogue[K]['event']) => void; readonly inside: ReactNode }
export type Parts = { readonly [K in keyof Catalogue]: (part: Part<K>) => ReactNode }
/** The catalogue as one library draws it. `Around`: what the library wants around all of it, such as its theme. */
export interface Library { readonly parts: Parts; readonly Around?: (inside: { readonly children: ReactNode }) => ReactNode }

/** What is on the screen, piece by piece, so that only what changed is drawn again. */
export class Screen {
  #places = new Map<string, Node>()
  #top: readonly string[] = []
  #hear = new Map<string, Set<() => void>>()
  #drawn = 0
  #count = 0
  answered = 0
  trouble: string | null = null
  newer = false
  constructor(private readonly did: (count: number, did: Did) => void) {}
  show({ drawn, answered, top, changed, gone, trouble, newer }: Omit<Shown, 'tab'>): void {
    const news = new Set([...gone, ...Object.keys(changed)]), was = this.answered
    this.#drawn = drawn; this.answered = answered
    for (const at of gone) this.#places.delete(at)
    for (const [at, node] of Object.entries(changed)) this.#places.set(at, node)
    if (top.join('\n') !== this.#top.join('\n')) { this.#top = top; news.add(TOP) }
    if (trouble !== this.trouble) { this.trouble = trouble; news.add(TROUBLE) }
    if (newer !== this.newer) { this.newer = newer; news.add(NEWER) }
    if (answered !== was) news.add(ANSWERED)
    for (const at of news) for (const tell of this.#hear.get(at) ?? []) tell()
  }
  /** The number by which `answered` says that the screen has what came of it. */
  say(at: string, event: unknown): number { this.did(++this.#count, { at, event, drawn: this.#drawn }); return this.#count }
  at(place: string): Node | undefined { return this.#places.get(place) }
  top(): readonly string[] { return this.#top }
  on(place: string, tell: () => void): () => void {
    const all = this.#hear.get(place) ?? new Set()
    this.#hear.set(place, all.add(tell))
    return () => { all.delete(tell); if (all.size === 0) this.#hear.delete(place) }
  }
}
const TOP = 'top', TROUBLE = 'trouble', ANSWERED = 'answered', NEWER = 'newer'

const Here = createContext<{ readonly screen: Screen; readonly parts: Parts } | null>(null)
const Saying = createContext<{ readonly screen: Screen; readonly last: { count: number } } | null>(null)
const useIs = <T,>(screen: Screen, what: string, is: () => T): T => useSyncExternalStore(useCallback(tell => screen.on(what, tell), [screen, what]), is)

const Place = memo(function Place({ at }: { readonly at: string }) {
  const { screen, parts } = useContext(Here)!, node = useIs(screen, at, () => screen.at(at)), saying = useMemo(() => ({ screen, last: { count: 0 } }), [screen])
  const say = useCallback((event: unknown) => { saying.last.count = screen.say(at, event) }, [screen, at, saying])
  if (!node) return null
  const Is = parts[node.is as keyof Catalogue] as (part: { props: unknown; say: (event: unknown) => void; inside: ReactNode }) => ReactNode
  return <Saying.Provider value={saying}><Is props={node.props} say={say} inside={node.inside.map(p => <Place key={p} at={p} />)} /></Saying.Provider>
})
function Whole({ again }: { readonly again: () => void }) {
  const { screen } = useContext(Here)!, top = useIs(screen, TOP, () => screen.top()), trouble = useIs(screen, TROUBLE, () => screen.trouble), newer = useIs(screen, NEWER, () => screen.newer)
  return <>{top.map(p => <Place key={p} at={p} />)}{trouble !== null && <div role="alert" className="ui-trouble">{trouble}</div>}
    {newer && <div role="status" className="ui-newer">There is a newer version. <button type="button" onClick={again}>Use it</button></div>}</>
}

/**
 * What somebody just put somewhere, until the app has answered: `hold` it, and then say it. A field shows what is typed at once, and what the app makes of it as soon as that is
 * there. The last that was typed counts, so an answer to an earlier key doesn't take back a later one.
 */
export function useHeld<T>(is: T): readonly [T, (held: T) => void] {
  const { screen, last } = useContext(Saying)!, answered = useIs(screen, ANSWERED, () => screen.answered), [held, set] = useState<{ readonly value: T; readonly after: number } | null>(null)
  // It is held before it is said, so what it waits for is the answer to what is said next
  const hold = useCallback((value: T) => set({ value, after: last.count }), [last])
  return [held !== null && (last.count === held.after || answered < last.count) ? held.value : is, hold]
}

export function mount(element: Element, screen: Screen, { parts, Around = Fragment }: Library, again: () => void = () => {}): () => void {
  const root = createRoot(element)
  element.classList.add('ui')
  root.render(<Here.Provider value={{ screen, parts }}><Around><Whole again={again} /></Around></Here.Provider>)
  return () => root.unmount()
}

/** The page's session, of which this needs the calls to the Worker alone. */
export interface Session { readonly extensions: { call(name: string, args: unknown[]): Promise<unknown>; subscribe(tell: (message: unknown) => void): () => void } }
/** Show the app that the page's Worker has (`provedApp`) in an element. */
export async function showApp(element: Element, session: Session, library: Library): Promise<() => void> {
  let close = await start()
  async function start(): Promise<() => void> {
    const tab = crypto.randomUUID(), screen = new Screen((count, did) => { session.extensions.call('app.did', [tab, count, did]).catch((error: unknown) => console.error(error)) })
    const deaf = session.extensions.subscribe(message => { if ((message as Partial<Shown> | null)?.tab === tab) screen.show(message as Shown) })
    const gone = mount(element, screen, library, () => { close(); void start().then(next => { close = next }) })
    await session.extensions.call('app.open', [tab])
    return () => { deaf(); gone(); session.extensions.call('app.close', [tab]).catch(() => {}) }
  }
  return () => close()
}

/// <reference lib="dom" />
/**
 * Makes the elements that a proved page is drawn as (`Drawn`), in the tab, and tells the page's Worker what somebody does with them. It knows nothing of pages, payments or buttons:
 * what is on an element and what comes of a press is Lean's, and proved there (formal/pages). Trusted here is that the browser shows just these elements, that a press is told only
 * when somebody presses that (`Doc.Done`), and that a picture stays in its box.
 */
import type { PageSession } from '../client.js'
import type { Did, Drawn, Picture, Shown } from './device.js'

export const STYLE = `
:host, .page { --ink: #1c2024; --soft: #5b6570; --line: #d9dde1; --paper: #fff; --off: #f0f1f3; --good: #126b3a; --bad: #a11; --does: #1f7a4d; }
@media (prefers-color-scheme: dark) { .page { --ink: #e8eaed; --soft: #a3abb4; --line: #3a4047; --paper: #1a1d21; --off: #24282d; --good: #6fcf97; --bad: #ff8a80; } }
.page { font: 16px/1.5 system-ui, sans-serif; color: var(--ink); max-width: 34rem; margin: 2rem auto; padding: 0 1rem; }
.page, .page .stack, .page .card, .page .sent { display: flex; flex-direction: column; gap: .75rem; }
.page .row, .page .line { display: flex; align-items: center; gap: .75rem; justify-content: space-between; }
.page .card { border: 1px solid var(--line); border-radius: 12px; padding: 1.1rem; background: var(--paper); }
.page .sent { border-left: 4px solid var(--does); padding-left: .9rem; }
.page .table > * { border-top: 1px solid var(--line); padding: .45rem 0; }
.page p { margin: 0; white-space: pre-wrap; overflow-wrap: anywhere; }
.page .quiet { color: var(--soft); font-size: .9em; } .page .strong { font-weight: 650; } .page .title { font-size: 1.6em; font-weight: 650; }
.page .good { color: var(--good); } .page .bad { color: var(--bad); }
.page button { font: inherit; padding: .5rem .9rem; border-radius: 8px; border: 1px solid var(--line); background: var(--paper); color: inherit; cursor: pointer; }
.page button.send { background: var(--does); border-color: var(--does); color: #fff; font-weight: 600; }
.page button:disabled { background: var(--off); color: var(--soft); cursor: default; }
.page label { display: grid; gap: .25rem; font-size: .9em; color: var(--soft); }
.page input { font: inherit; font-size: 1.1em; padding: .5rem; border: 1px solid var(--line); border-radius: 8px; background: var(--paper); color: var(--ink); }
.page .art { contain: strict; overflow: clip; isolation: isolate; pointer-events: none; flex: none; max-width: 100%; }
`
const SVG = 'http://www.w3.org/2000/svg'
type Node = ChildNode & { kind?: string }
interface Part { drawn: Extract<Drawn, { tag: string }>; at: readonly number[] }

/** Draws in `root`, and tells `did` what somebody does there. */
export class Screen {
  readonly #parts = new WeakMap<Element, Part>()
  readonly #pictures = new WeakMap<Element, { readonly inside: ShadowRoot; is: string }>()
  constructor(private readonly root: HTMLElement, private readonly did: (did: Did) => void) { root.classList.add('page') }

  /** `behind`: the Worker doesn't know yet all that was typed here. Then the inputs keep what they have. */
  show(drawn: readonly Drawn[], behind = false): void { this.#put(this.root, drawn, [], behind) }

  /** What is there already is kept where the same kind of element stays, so that somebody can go on typing. */
  #put(into: Element, drawn: readonly Drawn[], way: readonly number[], behind: boolean): void {
    drawn.forEach((d, i) => {
      const kind = 'text' in d ? '#text' : 'picture' in d ? '#picture' : d.tag, old = into.childNodes[i] as Node | undefined
      let node: Node = old!
      if (old?.kind !== kind) { node = this.#make(kind); node.kind = kind; if (old) old.replaceWith(node); else into.append(node) }
      if ('picture' in d) this.#paint(node as HTMLElement, d)
      else if ('tag' in d) this.#fill(node as HTMLElement, d, [...way, i], behind)
      else if ((node as Text).data !== d.text) (node as Text).data = d.text
    })
    while (into.childNodes.length > drawn.length) into.lastChild!.remove()
  }
  #make(kind: string): Node {
    const dom = this.root.ownerDocument
    if (kind === '#text') return dom.createTextNode('')
    const el = dom.createElement(kind === '#picture' ? 'div' : kind)
    if (kind === '#picture') {
      el.className = 'art'; el.inert = true; el.ariaHidden = 'true'
      this.#pictures.set(el, { inside: el.appendChild(dom.createElement('div')).attachShadow({ mode: 'closed' }), is: '' })
    }
    if (el instanceof HTMLButtonElement) el.type = 'button'
    const tell = (event: Event, listens: 'click' | 'input', typed: string | null) => {
      const part = this.#parts.get(el)
      if (event.isTrusted && part?.drawn.listens === listens) this.did({ at: part.at, saw: part.drawn.says, typed })
    }
    el.addEventListener('click', event => tell(event, 'click', null))
    el.addEventListener('input', event => { if (event.target === el) tell(event, 'input', (el as HTMLInputElement).value) })
    return el
  }
  #fill(el: HTMLElement, drawn: Part['drawn'], at: readonly number[], behind: boolean): void {
    this.#parts.set(el, { drawn, at })
    if (el.className !== drawn.cls) el.className = drawn.cls
    if (el instanceof HTMLInputElement && drawn.value !== null && el.value !== drawn.value && !behind) el.value = drawn.value
    if (el instanceof HTMLButtonElement) el.disabled = drawn.disabled
    this.#put(el, drawn.inside, at, behind)
  }
  #paint(el: HTMLElement, { width, height, picture }: Extract<Drawn, { picture: Picture }>): void {
    el.style.width = `${width}px`; el.style.height = `${height}px`
    const it = this.#pictures.get(el)!, is = JSON.stringify(picture)
    if (it.is === is) return
    it.is = is
    it.inside.replaceChildren()
    this.#picture(it.inside, picture, false)
  }
  #picture(into: Element | ShadowRoot, picture: Picture, inSvg: boolean): void {
    const dom = this.root.ownerDocument
    for (const p of picture) {
      if (typeof p === 'string') { into.append(p); continue }
      const isSvg = inSvg || p.tag === 'svg'
      let el: Element
      // A name that no element or attribute can have is left out
      try { el = isSvg ? dom.createElementNS(SVG, p.tag) : dom.createElement(p.tag); for (const [name, value] of p.attrs) el.setAttribute(name, value) } catch { continue }
      this.#picture(el, p.inside, isSvg)
      into.append(el)
    }
  }
}

/** The session of a page, as far as this needs it. */
export interface ShownSession extends PageSession {
  readonly extensions: PageSession['extensions'] & { subscribe(listener: (message: unknown) => void): () => void }
}
/** Shows the page that the Worker runs (`provedPage`) in `root`. */
export function showProved(session: ShownSession, root: HTMLElement): { close(): void } {
  const id = crypto.randomUUID(), dom = root.ownerDocument, style = dom.createElement('style')
  style.textContent = STYLE
  dom.head.append(style)
  let count = 0
  const open = () => { count = 0; void session.extensions.call('page.open', [id]) }
  // Where the Worker began anew, so does the page
  const screen = new Screen(root, did => { session.extensions.call('page.did', [id, ++count, did]).catch((error: { code?: string }) => { if (error.code === 'PAGE_NOT_OPEN') open() }) })
  const nothing: Drawn[] = [{ tag: 'p', cls: 'text quiet', value: null, disabled: false, listens: null, says: '', inside: [{ text: 'There is no money here yet.' }] }]
  const stop = session.extensions.subscribe(message => { const it = message as Shown; if (it.page === id) screen.show(it.drawn ?? nothing, it.answered < count) })
  open()
  return { close() { stop(); void session.extensions.call('page.close', [id]); root.replaceChildren(); style.remove() } }
}

/// <reference lib="dom" />
/**
 * What a tab has of an app (Spec 19 §3, §6):
 * - Draws only pinned library elements validated against `elements.json`.
 * - Fills sending places directly from the Guard's `means` (`node.sending.sentence`), forbidding
 *   app images, CSS-generated text, and untrusted fonts inside sending places.
 * - Renders Guard confirmation sheets in the browser's native Top Layer (`<dialog>` + `showModal()`).
 * - Checks real hand gestures (`byHand`), multi-point covering (closing `pointer-events: none`),
 *   contrast/font-size/opacity, and scoped dwell stability (exempting dragging).
 */
import * as material from '@mui/material'
import { createElement, isValidElement, useEffect, useRef, useSyncExternalStore, type ComponentType, type ReactNode } from 'react'
import { createRoot } from 'react-dom/client'
import table from '../../../../formal/ui/Ui/elements.json' with { type: 'json' }
import type { HandlerKind, Inside, Node, PlaceKind, Val } from '../app.js'
import type { Did, PendingSheet, Shown } from '../device.js'
import type { Kind, Shape, Table } from '../elements.js'
import * as extra from './extra.js'
import { RADIX_PACK_COMPONENTS } from './radix-pack.js'
import { byHand, DwellTracker, readable } from './seen.js'
import { DEFAULT_LIGHT_THEME, themeCssVars, type UiTheme } from './theme.js'

const { elements, styles } = table as unknown as Table
const LOADED: Record<string, Readonly<Record<string, unknown>>> = { '@mui/material': material, './extra.js': extra }
const LATER: Readonly<Record<string, () => Promise<Readonly<Record<string, unknown>>>>> = {
  './editor.js': () => import('./editor.js'), '@mui/x-charts': () => import('@mui/x-charts'), '@mui/x-tree-view': () => import('@mui/x-tree-view'),
}

const no = (what: string): never => { throw new Error(`The app draws what can't be drawn: ${what}`) }
type Plain = boolean | number | string | readonly Plain[] | { readonly [name: string]: Plain }

/** Validates safe `sx` properties. Forbids `pointerEvents`, `content`, negative positioning, and `url(...)`. */
const styled = (name: string, x: Plain): boolean => (
  typeof x === 'object' && !Array.isArray(x)
    ? Object.entries(x).every(([at, y]) => /^(?:xs|sm|md|lg|xl)$/u.test(at) && styled(name, y))
    : typeof x === 'number'
      ? x >= 0
      : typeof x === 'string'
        && !/-\s*[\d.(]|calc|var|env|url/u.test(x)
        && (name === 'display'
          ? /^(?:inline-)?(?:flex|grid|block)$/u.test(x)
          : name.startsWith('overflow')
            ? x === 'auto'
            : /^grid(?:Row|Column)$/u.test(name)
              ? /^span \d+$/u.test(x)
              : /^[\w .,()%#-]*$/u.test(x))
)

const fits = (shape: Shape, x: Plain): boolean => (
  shape === 'flag' ? typeof x === 'boolean'
    : shape === 'num' ? typeof x === 'number'
      : shape === 'text' ? typeof x === 'string'
        : shape === 'style' ? typeof x === 'object' && !Array.isArray(x) && Object.entries(x).every(([name, y]) => styles.includes(name) && styled(name, y))
          : 'one' in shape ? typeof x === 'string' && shape.one.includes(x)
            : 'any' in shape ? shape.any.some(s => fits(s, x))
              : 'list' in shape ? Array.isArray(x) && x.every(y => fits(shape.list, y))
                : typeof x === 'object' && !Array.isArray(x) && Object.entries(x).every(([name, y]) => Object.hasOwn(shape.has, name) && fits(shape.has[name]!, y))
)

const plain = ([is, x, y]: Val): Plain => (is === 'num' ? Number(x) / 10 ** Number(y) : is === 'list' ? x.map(plain) : is === 'fields' ? Object.fromEntries(x.map(([name, v]) => [name, plain(v)])) : x)

function told(x: unknown): Val | null {
  if (typeof x === 'boolean') return ['flag', x]
  if (typeof x === 'string') return ['text', x.toWellFormed()]
  const digits = typeof x === 'number' ? /^(-?\d+)(?:\.(\d+))?$/u.exec(String(x)) : null
  return digits ? ['num', Number(digits[1] + (digits[2] ?? '')), digits[2]?.length ?? 0] : null
}

const isSendHandler = (h: HandlerKind): boolean => h.startsWith('send')
const baseHandler = (h: HandlerKind): 'here' | 'tells' | 'picks' | 'moves' =>
  h === 'sendHere' ? 'here' : h === 'sendTells' ? 'tells' : h === 'sendPicks' ? 'picks' : h === 'sendMoves' ? 'moves' : h

interface Held { readonly prop: string; readonly value: unknown; readonly after: number }

export interface ScreenCallbacks {
  readonly did: (count: number, did: Did) => void
  readonly confirm?: (count: number, sheetId: string, seen: readonly string[]) => void
  readonly cancel?: (sheetId: string) => void
}

export interface ScreenOptions {
  /** Select which hash-pinned Library Pack renders the verified Lean `View` (`mui`, `radix-tailwind`, or zero-library `safe-mode`). */
  readonly pack?: 'mui' | 'radix-tailwind' | 'safe-mode'
  /** Optional validated `UiTheme` overriding shell design tokens (contrast/font checked once at load). */
  readonly theme?: UiTheme
}

/** What is on the screen. A piece is made anew only if it or something in it changed. */
export class Screen {
  readonly id = crypto.randomUUID().slice(0, 8)
  readonly pack: 'mui' | 'radix-tailwind' | 'safe-mode'
  readonly themeVars: Readonly<Record<string, string>>
  #places = new Map<string, Node>()
  #around = new Map<string, string>()
  #made = new Map<string, ReactNode>()
  #held = new Map<string, Held>()
  #dwell = new DwellTracker(200)
  #top: readonly string[] = []
  #hear = new Set<() => void>()
  #drawn = 0
  #count = 0
  #last: Element | null = null
  #whole: ReactNode = null
  sheet: PendingSheet | null = null
  trouble: string | null = null
  newer = false
  readonly #cb: ScreenCallbacks

  constructor(cb: ScreenCallbacks | ((count: number, did: Did) => void), options: ScreenOptions = {}) {
    this.#cb = typeof cb === 'function' ? { did: cb } : cb
    this.pack = options.pack ?? 'mui'
    this.themeVars = themeCssVars(options.theme ?? DEFAULT_LIGHT_THEME)
  }

  show({ drawn, answered, top, changed, gone, sheet, trouble, newer }: Omit<Shown, 'tab'>): void {
    this.#drawn = drawn; this.#top = top; this.sheet = sheet ?? null; this.trouble = trouble; this.newer = newer
    for (const at of gone) { this.#stale(at); this.#places.delete(at); this.#around.delete(at); this.#held.delete(at); this.#dwell.forget(at) }
    for (const [at, node] of Object.entries(changed)) {
      this.#places.set(at, node); this.#stale(at)
      const lies = (all: readonly Inside[]): void => { for (const x of all) if (typeof x === 'string') this.#around.set(x, at); else if ('slot' in x) lies(x.inside) }
      lies(node.inside)
    }
    for (const [at, { after }] of this.#held) if (after <= answered) { this.#held.delete(at); this.#stale(at) }
    this.#draw()
  }

  #stale(place: string): void { for (let at: string | undefined = place; at !== undefined; at = this.#around.get(at)) this.#made.delete(at) }
  #draw(): void {
    try { this.#whole = this.#top.map(at => this.#make(at)) } catch (error) { this.trouble = error instanceof Error ? error.message : String(error); this.#whole = null }
    for (const tell of this.#hear) tell()
  }
  /** Observe sending places after React commits to the DOM so the dwell clock tracks actual screen changes. */
  observeDwell(): void {
    for (const [at, node] of this.#places) if (node.sending || node.on.some(([, h]) => isSendHandler(h))) this.#dwell.observe(at, this.#at(at))
  }
  whole = (): ReactNode => this.#whole
  on = (tell: () => void): (() => void) => { this.#hear.add(tell); return () => { this.#hear.delete(tell) } }

  /** Confirm the Guard's Top-Layer confirmation sheet after verifying a real hand gesture and readable sheet text. */
  confirmSheet(sheetId: string, dialogEl: Element | null): void {
    if (!byHand(false) || !dialogEl) return
    const seen = readable(dialogEl, true, true)
    const count = ++this.#count
    this.#cb.confirm?.(count, sheetId, seen)
  }

  cancelSheet(sheetId: string): void { this.#cb.cancel?.(sheetId) }

  #make(at: string): ReactNode {
    const was = this.#made.get(at)
    if (was !== undefined) return was
    const node = this.#places.get(at)!, kind: Kind = Object.hasOwn(elements, node.el) ? elements[node.el]! : no(node.el), { is } = node, held = this.#held.get(at)
    const props: Record<string, unknown> = { key: at, 'data-ui': this.id + at }, own = is.says.some(([, text]) => text !== '')
    const put = (name: string, value: unknown): void => { if (Object.hasOwn(props, name)) no(`${node.el} with ${name} twice`); props[name] = value }
    for (const [name, text] of is.says) { if (!kind.slots.includes(name) && !(name === 'value' && kind.typed)) no(`${node.el} with the text ${name}`); if (text !== '' || name === 'value') put(name, text) }
    for (const [name, val] of is.looks) {
      const value = plain(val)
      if (name === 'value' && kind.typed) { if (!is.looks.some(([n, v]) => n === 'type' && v[1] === 'password')) no(`${node.el} with a value that isn't said`) }
      else if (!Object.hasOwn(kind.looks, name) || !fits(kind.looks[name]!, value)) no(`${node.el} with ${name} as ${JSON.stringify(value)}`)
      if (name === 'href') { if (!/^https:\/\//u.test(String(value))) no(`a link to ${String(value)}`); put('target', '_blank'); put('rel', 'noopener noreferrer') }
      put(name, value)
    }
    if (is.looks.some(([n, v]) => n === 'type' && v[1] === 'password') && is.says.some(([n]) => n === 'value')) no('a secret that is said')
    if (is.value !== null) put(kind.known ?? no(`${node.el} with a value`), is.value)
    if (is.place !== null) put(kind.place ?? no(`${node.el} as a place`), is.place)
    if (is.off) put(kind.off ? 'disabled' : no(`${node.el} that is off`), true)
    if (kind.opens) put(kind.opens, !is.shut); else if (is.shut !== (kind.closed ?? false)) no(`${node.el} that is ${is.shut ? 'shut' : 'open'}`)
    if (Object.hasOwn(kind.looks, 'anchorOrigin') && kind.opens && node.el !== 'Snackbar') put('anchorEl', () => (this.#last?.isConnected ? this.#last : document.body))
    for (const [name, rawHow, sendKind] of node.on) {
      const how = baseHandler(rawHow), sending = isSendHandler(rawHow)
      const says = Object.hasOwn(kind.on, name) ? kind.on[name]! : no(`${node.el} with ${name}`)
      if (how !== (says === 'flag' || says === 'num' || says === 'text' ? 'tells' : says)) no(`${node.el} with ${name} for something else`)
      if (how === 'here' && props['aria-label'] !== undefined && (own || node.inside.length > 0) && node.el !== 'IconButton') no(`${node.el} with a text and another name`)
      if (name === 'onEnter') put('onKeyDown', (event: React.KeyboardEvent) => { if (event.key === 'Enter' && !event.nativeEvent.isComposing && props['multiline'] !== true) { event.preventDefault(); this.#say(at, name, ['here'], sending, sendKind) } })
      else put(name, (event: unknown, value: unknown) => {
        if (says === 'here') this.#say(at, name, ['here'], sending, sendKind)
        else if (says === 'picks') { if (typeof value === 'string') this.#say(at, name, ['picks', value], sending, sendKind, name === 'onItemExpansionToggle' ? null : [Object.hasOwn(props, 'selectedItems') ? 'selectedItems' : 'value', value]) }
        else if (says === 'moves') this.#say(at, name, ['moves', String(event), String(value)], sending, sendKind)
        else {
          const isVal = says === 'text' && typeof value !== 'string' ? (event as React.ChangeEvent<HTMLInputElement>).target.value : value, val = told(isVal)
          if (val) this.#say(at, name, ['tells', val], sending, sendKind, [says === 'flag' ? 'checked' : 'value', isVal])
        }
      })
    }
    if (held) props[held.prop] = held.value
    const lay = (all: readonly Inside[]): ReactNode[] => all.flatMap((x): ReactNode[] => {
      if (typeof x === 'string') return [this.#make(x)]
      if ('text' in x) return [x.text]
      if (!kind.slots.includes(x.slot)) no(`${node.el} with something as ${x.slot}`)
      const there = lay(x.inside)
      put(x.slot, there.length === 1 && isValidElement(there[0]) ? there[0] : there)
      return []
    })

    // Spec 19 §3: for a static sending place filled by `means`, the renderer owns its exact text!
    let inside: ReactNode[]
    if (node.sending && (node.sending.kind === 'action' || node.sending.kind === 'form')) {
      const label = node.sending.kind === 'form' ? (node.sending.sentence.confirm ?? node.sending.sentence.title) : node.sending.sentence.title
      if (node.el === 'IconButton') {
        props['data-sending'] = node.sending.kind
        props['aria-label'] = label
        inside = lay(node.inside)
      } else if (node.el === 'Chip') {
        props['data-sending'] = node.sending.kind
        props['label'] = label
        inside = []
      } else if (node.el === 'Button' || node.el === 'Fab') {
        props['data-sending'] = node.sending.kind
        // Keep only pinned icon slots (startIcon/endIcon); fill exact text from `means`
        lay(node.inside.filter(x => typeof x === 'object' && 'slot' in x))
        inside = [label]
      } else {
        inside = lay(node.inside)
      }
    } else {
      inside = lay(node.inside)
    }

    if (this.pack === 'safe-mode') {
      const made = node.sending
        ? createElement('button', {
            key: at,
            type: 'button',
            'data-ui': this.id + at,
            'data-sending': node.sending.kind,
            disabled: Boolean(props['disabled']),
            className: 'ui-safe-btn',
            onClick: props['onClick'] as (() => void) | undefined,
          }, node.sending.kind === 'form' ? (node.sending.sentence.confirm ?? node.sending.sentence.title) : node.sending.sentence.title)
        : createElement('div', { key: at, 'data-ui': this.id + at, className: 'ui-safe-node' }, ...inside)
      this.#made.set(at, made)
      return made
    }

    const comp = this.pack === 'radix-tailwind' && Object.hasOwn(RADIX_PACK_COMPONENTS, node.el)
      ? RADIX_PACK_COMPONENTS[node.el]
      : LOADED[kind.from]![node.el]
    const made = createElement(comp as ComponentType, props, ...inside)
    this.#made.set(at, made)
    return made
  }

  #at(place: string): Element | null { return document.querySelector(`[data-ui="${CSS.escape(this.id + place)}"]`) }

  #find(place: string, by: 'value' | 'place', key: string): string | null {
    const look = (all: readonly Inside[]): string | null => {
      for (const x of all) {
        if (typeof x === 'string') { const { is, inside } = this.#places.get(x)!, found = is[by] === key && !is.off ? x : look(inside); if (found !== null) return found }
        else if ('slot' in x) { const found = look(x.inside); if (found !== null) return found }
      }
      return null
    }
    return look(this.#places.get(place)!.inside)
  }

  #say(at: string, name: string, event: Did['event'], sending: boolean, sendKind?: PlaceKind, hold: readonly [prop: string, value: unknown] | null = null): void {
    // Spec 19 §3: NEVER allow deferred `userActivation` fallback for anything that sends a command
    if (!byHand(!sending && event[0] === 'tells', event[0] === 'moves')) return
    const root = this.#at(at)
    // Scoped dwell check: only on click/pointer sending places (exempting dragging, direct inputs, and Enter-to-submit while typing)
    if (sending && event[0] !== 'moves' && sendKind !== 'input' && name !== 'onEnter' && !this.#dwell.isStable(at, root)) return
    const read = (place: string | null, clear: boolean, strict: boolean): string[] => { const el = place === null ? null : this.#at(place); return el ? readable(el, clear, strict) : [] }
    let seen: string[]
    if (event[0] === 'picks') {
      seen = [...read(at, false, false), ...read(this.#find(at, 'value', event[1]), true, sending)]
    } else if (event[0] === 'moves') {
      seen = [...read(this.#find(at, 'value', event[1]), false, false), ...read(this.#find(at, 'place', event[2]), false, false)]
    } else if (sending && sendKind === 'form' && name === 'onEnter' && root) {
      // Whole-form Enter submission: read the form/dialog container and strictly check its form submit button
      const form = root.closest('[role="dialog"], form') ?? root
      const submit = form.querySelector('[data-sending="form"]')
      seen = [...readable(form, false, false), ...(submit ? readable(submit, true, true) : [])]
    } else {
      seen = read(at, true, sending)
    }
    if (event[0] === 'here' && root) this.#last = root
    const count = ++this.#count, { is } = this.#places.get(at)!
    if (hold && [...is.says, ...is.looks].some(([n]) => n === hold[0])) { this.#held.set(at, { prop: hold[0], value: hold[1], after: count }); this.#stale(at); this.#draw() }
    this.#cb.did(count, { at, name, event, drawn: this.#drawn, seen })
  }
}

async function load(changed: Readonly<Record<string, Node>>): Promise<void> {
  const wanted = new Set(Object.values(changed).flatMap(({ el }) => (Object.hasOwn(elements, el) && !LOADED[elements[el]!.from] ? [elements[el]!.from] : [])))
  await Promise.all([...wanted].map(async from => { LOADED[from] = await LATER[from]!() }))
}

/** Guard-rendered confirmation sheet in the browser's native Top Layer (`<dialog>` + `showModal()`). */
function GuardSheet({ sheet, screen }: { readonly sheet: PendingSheet | null; readonly screen: Screen }): ReactNode {
  const ref = useRef<HTMLDialogElement | null>(null)
  useEffect(() => {
    const d = ref.current
    if (!d) return
    if (sheet && !d.open) d.showModal()
    else if (!sheet && d.open) d.close()
  }, [sheet])
  if (!sheet) return null
  const { sentence } = sheet
  return createElement('dialog', {
    ref,
    className: 'ui-guard-sheet',
    'data-guard-sheet': sheet.id,
    onCancel: (e: Event) => { e.preventDefault(); screen.cancelSheet(sheet.id) },
  },
    createElement('h2', { className: 'ui-guard-title' }, sentence.title),
    sentence.fields.length > 0 && createElement('dl', { className: 'ui-guard-fields' },
      ...sentence.fields.flatMap((f, i) => [
        createElement('dt', { key: `dt-${i}` }, f.label),
        createElement('dd', { key: `dd-${i}` }, f.value),
      ]),
    ),
    createElement('div', { className: 'ui-guard-actions' },
      createElement('button', { type: 'button', className: 'ui-guard-cancel', onClick: () => screen.cancelSheet(sheet.id) }, 'Cancel'),
      createElement('button', { type: 'button', className: 'ui-guard-confirm', onClick: () => screen.confirmSheet(sheet.id, ref.current) }, sentence.confirm ?? sentence.title),
    ),
  )
}

const theme = material.createTheme({ colorSchemes: { light: true, dark: true }, typography: { button: { textTransform: 'none' }, overline: { textTransform: 'none' } } })

function Whole({ screen, again }: { readonly screen: Screen; readonly again: () => void }): ReactNode {
  const all = useSyncExternalStore(screen.on, screen.whole)
  useEffect(() => { screen.observeDwell() }, [all, screen])
  return createElement(material.ThemeProvider, { theme }, all,
    createElement(GuardSheet, { sheet: screen.sheet, screen }),
    screen.trouble !== null && createElement(material.Snackbar, { open: true }, createElement(material.Alert, { severity: 'error' }, screen.trouble)),
    screen.newer && createElement(material.Snackbar, { open: true, anchorOrigin: { vertical: 'bottom', horizontal: 'right' }, message: 'There is a newer version.', action: createElement(material.Button, { size: 'small', color: 'inherit', onClick: again }, 'Use it') }))
}

export interface Session { readonly extensions: { call(name: string, args: unknown[]): Promise<unknown>; subscribe(tell: (message: unknown) => void): () => void } }

/** Show the app that the page's Guard Worker serves (`provedApp`) in an element. */
export async function show(element: Element, session: Session, options: ScreenOptions = {}): Promise<() => void> {
  let close = await start()
  async function start(): Promise<() => void> {
    const tab = crypto.randomUUID(), screen = new Screen({
      did: (count, did) => { session.extensions.call('app.did', [tab, count, did]).catch((error: unknown) => console.error(error)) },
      confirm: (count, sheetId, seen) => { session.extensions.call('app.confirm', [tab, count, sheetId, seen]).catch((error: unknown) => console.error(error)) },
      cancel: sheetId => { session.extensions.call('app.cancel', [tab, sheetId]).catch((error: unknown) => console.error(error)) },
    }, options), root = createRoot(element)
    if (element instanceof HTMLElement) for (const [k, v] of Object.entries(screen.themeVars)) element.style.setProperty(k, v)
    let last = Promise.resolve()
    const deaf = session.extensions.subscribe(message => {
      const shown = message as Shown
      if ((message as Partial<Shown> | null)?.tab === tab) last = last.then(async () => { if (screen.pack === 'mui') await load(shown.changed); screen.show(shown) }).catch((error: unknown) => console.error(error))
    })
    element.classList.add('ui')
    root.render(createElement(Whole, { screen, again: () => { close(); void start().then(next => { close = next }) } }))
    await session.extensions.call('app.open', [tab])
    return () => { deaf(); root.unmount(); session.extensions.call('app.close', [tab]).catch(() => {}) }
  }
  return () => close()
}

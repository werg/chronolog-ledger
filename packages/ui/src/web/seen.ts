/// <reference lib="dom" />
/// <reference lib="dom.iterable" />
/**
 * What was before somebody's eyes as they acted on a sending place (Spec 19 §3).
 *
 * - Keeps `window.event?.isTrusted` (verified across Chromium, Firefox, Safari including MUI cloned events).
 * - NEVER falls back to `navigator.userActivation.isActive` for commands (`forSend = true`).
 * - Closes `pointer-events: none` opaque overlays during the covering check.
 * - Samples 5 points per text range rect (4 inset corners + center) to prevent partial occlusion.
 * - Rejects CSS-generated text (`::before`/`::after` `content`), untrusted images inside sending places,
 *   insufficient effective opacity, unreadable font size (< 10px), and low foreground/background contrast.
 * - Scoped dwell window: tracks each sending place's own text and position (exempting dragging).
 */

/** Events that somebody's hand makes. Others (focus, hover, scroll) come by themselves. */
const HAND = new Set(['click', 'dblclick', 'keydown', 'keyup', 'input', 'change', 'pointerup', 'mouseup', 'touchend', 'pointerdown', 'mousedown', 'touchstart', 'touchmove', 'paste', 'cut', 'drop', 'compositionend'])

/** Single-use trusted drop token recorded synchronously inside a genuine `isTrusted` drop/pointerup/keydown on a trusted `Droppable`. */
let trustedDropAt = 0
export function markTrustedDrop(isTrusted: boolean): void {
  if (isTrusted) trustedDropAt = performance.now()
}
function consumeTrustedDrop(): boolean {
  const ok = trustedDropAt > 0 && (performance.now() - trustedDropAt) < 100
  trustedDropAt = 0
  return ok
}

/**
 * Whether a genuine hand gesture is happening right now.
 * `allowDeferred`: true ONLY for non-sending local events (e.g. deferred CodeMirror typing);
 * for anything that sends a command, `allowDeferred` MUST be false (never accepts `userActivation`).
 * `isDrop`: true ONLY for `moves` (drag-and-drop) where `react-aria` resolves `DataTransfer` in a microtask after a genuine `isTrusted` drop event.
 */
export function byHand(allowDeferred = false, isDrop = false): boolean {
  const { event } = window
  if (event?.isTrusted && (HAND.has(event.type) || ((event.type === 'mousemove' || event.type === 'pointermove') && (event as MouseEvent).buttons > 0))) return true
  if (isDrop && consumeTrustedDrop()) return true
  return allowDeferred && navigator.userActivation.isActive
}

const plain = (text: string): string => text.replace(/\s+/gu, ' ').trim()
const EDGE = 1.5
const MIN_FONT_PX = 10
const MIN_OPACITY = 0.85
const MIN_CONTRAST = 2.5

interface Rgba { readonly r: number; readonly g: number; readonly b: number; readonly a: number }

function parseColor(css: string): Rgba | null {
  const m = /^rgba?\(\s*([\d.]+)[,\s]+([\d.]+)[,\s]+([\d.]+)(?:[,/\s]+([\d.]+))?\s*\)$/u.exec(css.trim())
  if (!m) return null
  return { r: Number(m[1]), g: Number(m[2]), b: Number(m[3]), a: m[4] === undefined ? 1 : Number(m[4]) }
}

function luminance({ r, g, b }: Rgba): number {
  const ch = (v: number) => { const s = v / 255; return s <= 0.03928 ? s / 12.92 : ((s + 0.055) / 1.055) ** 2.4 }
  return 0.2126 * ch(r) + 0.7152 * ch(g) + 0.0722 * ch(b)
}

function contrast(fg: Rgba, bg: Rgba): number {
  const l1 = luminance(fg), l2 = luminance(bg)
  return (Math.max(l1, l2) + 0.05) / (Math.min(l1, l2) + 0.05)
}

function compositeOver(fg: Rgba, bg: Rgba): Rgba {
  const a = fg.a + bg.a * (1 - fg.a)
  if (a === 0) return { r: 255, g: 255, b: 255, a: 0 }
  return { r: (fg.r * fg.a + bg.r * bg.a * (1 - fg.a)) / a, g: (fg.g * fg.a + bg.g * bg.a * (1 - fg.a)) / a, b: (fg.b * fg.a + bg.b * bg.a * (1 - fg.a)) / a, a }
}

/** Effective background color painted behind `el`. */
function effectiveBg(el: Element, style: (e: Element) => CSSStyleDeclaration): Rgba {
  const layers: Rgba[] = []
  for (let at: Element | null = el; at; at = at.parentElement) {
    const bg = parseColor(style(at).backgroundColor)
    if (bg && bg.a > 0) {
      layers.push(bg)
      if (bg.a >= 0.999) break
    }
  }
  let base: Rgba = { r: 255, g: 255, b: 255, a: 1 }
  for (let i = layers.length - 1; i >= 0; i--) base = compositeOver(layers[i]!, base)
  return base
}

/** Effective accumulated opacity along ancestors. */
function effectiveOpacity(el: Element, style: (e: Element) => CSSStyleDeclaration): number {
  let op = 1
  for (let at: Element | null = el; at && at !== document.documentElement; at = at.parentElement) {
    op *= Number(style(at).opacity || '1')
    if (op < MIN_OPACITY) return op
  }
  return op
}

/** Check whether an element or any descendant has visible CSS-generated `::before`/`::after` text content. */
export function hasCssText(root: Element): boolean {
  const check = (el: Element): boolean => {
    for (const pseudo of ['::before', '::after'] as const) {
      const c = getComputedStyle(el, pseudo).content
      if (!c || c === 'none' || c === 'normal') continue
      const inner = c.replace(/^["']|["']$/gu, '').replace(/[\u00A0\u200B\u200C\u200D\uFEFF]/gu, ' ').trim()
      if (inner !== '') return true
    }
    return false
  }
  if (check(root)) return true
  for (const el of root.querySelectorAll('*')) if (check(el)) return true
  return false
}

/**
 * Temporarily force `pointer-events: auto` on any fixed/absolute/sticky/high-z overlay elements
 * that currently have `pointer-events: none` so opaque pass-through overlays cannot hide from `elementFromPoint`.
 */
function withPointerOverlaysActive<T>(root: Element, fn: () => T): T {
  const restored: Array<{ readonly el: HTMLElement; readonly prev: string; readonly prio: string }> = []
  for (const node of document.querySelectorAll('*')) {
    if (!(node instanceof HTMLElement) || root.contains(node) || node.contains(root)) continue
    const st = getComputedStyle(node)
    if (st.pointerEvents === 'none' && st.display !== 'none' && st.visibility !== 'hidden' && Number(st.opacity || '1') > 0.05) {
      const bg = parseColor(st.backgroundColor)
      const opaque = (bg !== null && bg.a > 0.1) || st.backgroundImage !== 'none'
      if (opaque) {
        restored.push({ el: node, prev: node.style.getPropertyValue('pointer-events'), prio: node.style.getPropertyPriority('pointer-events') })
        node.style.setProperty('pointer-events', 'auto', 'important')
      }
    }
  }
  try { return fn() } finally {
    for (const { el, prev, prio } of restored) {
      if (prev) el.style.setProperty('pointer-events', prev, prio)
      else el.style.removeProperty('pointer-events')
    }
  }
}

/**
 * All texts inside `root` that can genuinely be read by a human right now:
 * - Rejects CSS `::before`/`::after` spoof text and arbitrary `<img>` inside a sending place (`strict = true`).
 * - Rejects low opacity, tiny font (< 10px), low foreground/background contrast, overflow clipping.
 * - When `clear = true`, checks 5 sample points (4 inset corners + center) per text box against overlays,
 *   including `pointer-events: none` opaque overlays.
 */
export function readable(root: Element, clear: boolean, strict = false): string[] {
  if (strict) {
    if (hasCssText(root)) return []
    if (root.querySelector('img')) return []
  }
  return withPointerOverlaysActive(root, () => {
    const out = new Set<string>(), styles = new Map<Element, CSSStyleDeclaration>(), style = (el: Element) => styles.get(el) ?? styles.set(el, getComputedStyle(el)).get(el)!
    const shown = (el: Element, box: DOMRect, textStyle = true): boolean => {
      if (box.width <= 1 || box.height <= 1 || !el.checkVisibility({ opacityProperty: true, visibilityProperty: true })) return false
      if (effectiveOpacity(el, style) < MIN_OPACITY) return false
      const st = style(el)
      if (textStyle) {
        const fontPx = Number.parseFloat(st.fontSize)
        if (!Number.isFinite(fontPx) || fontPx < MIN_FONT_PX) return false
        const fg = parseColor(st.color)
        if (fg) {
          const bg = effectiveBg(el, style)
          if (contrast(compositeOver(fg, bg), bg) < MIN_CONTRAST) return false
        }
      }
      const middle = { x: box.left + box.width / 2, y: box.top + box.height / 2 }
      for (let at: Element | null = el; at && at !== document.documentElement; at = at.parentElement) {
        const { overflowX, overflowY, position } = style(at), cuts = (o: string) => o === 'hidden' || o === 'clip'
        if (cuts(overflowX) || cuts(overflowY)) {
          const edge = at.getBoundingClientRect()
          if ((cuts(overflowX) && (box.left < edge.left - EDGE || box.right > edge.right + EDGE)) || (cuts(overflowY) && (middle.y < edge.top || middle.y > edge.bottom))) return false
        }
        if (position === 'fixed') break
      }
      if (!clear || middle.x < 0 || middle.y < 0 || middle.x >= innerWidth || middle.y >= innerHeight) return true
      // Sample 5 points (center + 4 inset corners) so partial covering (e.g. hiding "1" in "100.00") is caught
      const dx = Math.min(2, box.width / 4), dy = Math.min(2, box.height / 4)
      const pts: readonly [number, number][] = [
        [middle.x, middle.y],
        [box.left + dx, box.top + dy],
        [box.right - dx, box.top + dy],
        [box.left + dx, box.bottom - dy],
        [box.right - dx, box.bottom - dy],
      ]
      for (const [px, py] of pts) {
        if (px < 0 || py < 0 || px >= innerWidth || py >= innerHeight) continue
        const over = document.elementFromPoint(px, py)
        if (over !== null && !root.contains(over) && !over.contains(el)) return false
      }
      return true
    }
    const walk = document.createTreeWalker(root, NodeFilter.SHOW_TEXT | NodeFilter.SHOW_ELEMENT)
    for (let node: Node | null = root; node; node = walk.nextNode()) {
      if (node instanceof HTMLInputElement || node instanceof HTMLTextAreaElement) {
        const text = plain(node.value)
        if (text !== '' && (node instanceof HTMLTextAreaElement || !['password', 'hidden', 'checkbox', 'radio', 'range'].includes(node.type)) && shown(node, node.getBoundingClientRect())) out.add(text)
      }
      if (node instanceof HTMLElement) {
        const aria = node.getAttribute('aria-label')
        if (aria && plain(aria) !== '' && shown(node, node.getBoundingClientRect(), false)) out.add(plain(aria))
      } else if (node.nodeType === Node.TEXT_NODE) {
        const text = plain(node.nodeValue ?? '')
        if (text === '' || out.has(text)) continue
        const range = document.createRange()
        range.selectNodeContents(node)
        if (shown(node.parentElement!, range.getBoundingClientRect())) out.add(text)
      }
    }
    return [...out]
  })
}

/** Scoped dwell tracker: blocks clicks only if THAT sending place's own words or document position changed within `ms`. */
export class DwellTracker {
  readonly #state = new Map<string, { text: string; x: number; y: number; changedAt: number }>()
  constructor(private readonly dwellMs = 250) {}

  observe(place: string, el: Element | null, now = performance.now()): void {
    if (!el) return
    const text = plain(el.textContent ?? ''), r = el.getBoundingClientRect()
    const x = r.left + window.scrollX, y = r.top + window.scrollY
    const prev = this.#state.get(place)
    if (!prev) { this.#state.set(place, { text, x, y, changedAt: 0 }); return }
    if (prev.text !== text || Math.abs(prev.x - x) > 4 || Math.abs(prev.y - y) > 4) {
      this.#state.set(place, { text, x, y, changedAt: now })
    }
  }

  isStable(place: string, el: Element | null, now = performance.now()): boolean {
    this.observe(place, el, now)
    const st = this.#state.get(place)
    return !st || st.changedAt === 0 || (now - st.changedAt) >= this.dwellMs
  }

  forget(place: string): void { this.#state.delete(place) }
}

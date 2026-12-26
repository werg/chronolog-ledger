/**
 * The Guard (Spec 19 §1–§3, §7): runs in its own isolated context beside the signing key,
 * apart from both the Tab and the App Worker.
 *
 * Enforces for EVERY app (proved or unproved, including Tier-1 external UIs):
 * - Truthful structured `means`: a command leaves only if `means(state, me, cmd)` allows it.
 * - State consistency up to the click: `means` at seen state equals `means` at current state.
 * - One gesture, one command: each `(tab, gestureId)` can emit at most one command.
 * - Top-Layer confirmation sheet: commands whose `means.kind === 'sheet'` (or proposed by a Tier-1
 *   external UI) pause in `pendingSheet` and only commit on a separate confirmed hand gesture.
 * - Exact visible text verification: checks the browser's `seen` report against the exact `Sentence`.
 */
import type { AppModule, PlaceKind, Sentence } from './app.js'
import type { Data, Value } from './translate.js'

export interface Known { readonly state: Data; readonly me: string }
/** What the key signs for a command (`Ui.Signed`). `once`: 32 bytes that no other one has. */
export type Sign = (once: Uint8Array) => Uint8Array | null

export interface PendingSheet {
  readonly id: string
  readonly sentence: Sentence
  readonly drawn: number
}

export type GuardDecision =
  | { readonly ok: true; readonly command: Data; readonly sentence: Sentence; readonly sign: Sign }
  | { readonly ok: false; readonly reason: 'disallowed' | 'stale' | 'duplicate_gesture' | 'wrong_kind' | 'unread' | 'sheet_pending'; readonly unread?: readonly string[]; readonly sheet?: PendingSheet }

const norm = (text: string): string => text.replace(/\s+/gu, ' ').trim()

/** Compare two plain values structurally. */
export const sameData = (a: unknown, b: unknown): boolean => {
  if (a === b) return true
  if (typeof a !== 'object' || typeof b !== 'object' || a === null || b === null || Array.isArray(a) !== Array.isArray(b)) return false
  const x = Object.keys(a), y = Object.keys(b)
  return x.length === y.length && x.every(k => Object.hasOwn(b, k) && sameData((a as Record<string, unknown>)[k], (b as Record<string, unknown>)[k]))
}

/** Extract the expected ordered text pieces of a `Sentence`. */
export function sentenceTexts(s: Sentence): string[] {
  const out: string[] = [s.title]
  for (const f of s.fields) {
    if (f.label !== '') out.push(f.label)
    if (f.value !== '') out.push(f.value)
  }
  if (s.confirm !== null && s.confirm !== '') out.push(s.confirm)
  return out.map(norm).filter(Boolean)
}

/**
 * The Guard instance for one World (`AppModule`). Holds no UI `Model` and never executes `view` or `next`:
 * it only evaluates the owner's `means` (and `Signed.bytes` when applicable) and enforces Guard invariants.
 */
export class CommandGuard {
  readonly #meansFn: Value
  readonly #signedBytesFn: Value | null
  /** Enforces one-gesture-one-command per tab (`tab:gestureCount`). */
  readonly #usedGestures = new Set<string>()
  /** Pending Top-Layer confirmation sheets waiting for explicit user confirmation. */
  readonly #sheets = new Map<string, { readonly tab: string; readonly command: Data; readonly sentence: Sentence; readonly seenState: Data; readonly me: string }>()
  #sheetSeq = 0

  constructor(private readonly lean: AppModule) {
    const { read, roots, rulesName, signed } = lean
    const worldVal = signed !== null ? read('Ui.Signed', roots[rulesName])[1] : read('Ui.Rules', roots[rulesName])[1]
    this.#meansFn = read('Ui.World', worldVal)[3]
    this.#signedBytesFn = signed !== null ? read('Ui.Signed', roots[signed])[2] : null
  }

  /** Compute the owner's structured `Sentence` for `(known, command)`, or null if disallowed in this state. */
  means(known: Known, command: Data): Sentence | null {
    const { call, read, into, out } = this.lean
    try {
      const [is, s] = read('Option', call(this.#meansFn, into('state', known.state), known.me, into('command', command)))
      return is === 'some' ? out('sentence', s) as unknown as Sentence : null
    } catch (error) {
      if ((error as { code?: unknown }).code === 'NOT_OF_ITS_FORM') return null
      throw error
    }
  }

  /** Produce the `Sign` function for a verified command using `Ui.Signed.bytes`. */
  #signer(state: Data, command: Data): Sign {
    return once => {
      if (this.#signedBytesFn === null) return null
      const { call, read, into, bytesOf } = this.lean
      const [is, made] = read('Option', call(this.#signedBytesFn, into('state', state), into('command', command), once))
      return is === 'some' ? bytesOf(made) : null
    }
  }

  /** Check whether `seen` contains the required words of `sentence` for its `PlaceKind`. */
  #checkVisible(sentence: Sentence, seen: readonly string[]): readonly string[] {
    const readSet = new Set(seen.map(norm).filter(Boolean))
    const nonIdFields = sentence.fields.filter(f => f.label !== 'ID').map(f => norm(f.value)).filter(Boolean)
    // For action buttons: title (or non-ID drag fields for multi-target drag gestures);
    // for inputs: title; for forms: submit/confirm label; for sheets: full sentence.
    const required = sentence.kind === 'action'
      ? (nonIdFields.length > 0 ? nonIdFields : [norm(sentence.title)].filter(Boolean))
      : sentence.kind === 'input'
        ? [norm(sentence.title)].filter(Boolean)
        : sentence.kind === 'form'
          ? [norm(sentence.confirm ?? sentence.title)].filter(Boolean)
          : sentenceTexts(sentence)
    return required.filter(w => !readSet.has(w))
  }

  /**
   * Gate a command emitted by a gesture at a sending place (`action`, `input`, `form`, or `sheet`).
   * Enforces: one-gesture-one-command, `means` allowance, state stability, and visible words.
   * If `sentence.kind === 'sheet'`, pauses in a Guard-rendered Top-Layer sheet instead of sending immediately.
   */
  check(params: {
    readonly tab: string
    readonly gestureId: number
    readonly current: Known
    readonly seenState: Known
    readonly kind: PlaceKind
    readonly command: Data
    readonly seenWords: readonly string[]
    readonly drawn: number
  }): GuardDecision {
    const gKey = `${params.tab}:${params.gestureId}`
    if (this.#usedGestures.has(gKey)) return { ok: false, reason: 'duplicate_gesture' }

    const nowSentence = this.means(params.current, params.command)
    if (!nowSentence) return { ok: false, reason: 'disallowed' }
    if (nowSentence.kind !== params.kind) return { ok: false, reason: 'wrong_kind' }

    if (!sameData(params.current, params.seenState)) {
      const thenSentence = this.means(params.seenState, params.command)
      if (!thenSentence || !sameData(nowSentence, thenSentence)) return { ok: false, reason: 'stale' }
    }

    if (nowSentence.kind === 'sheet') {
      const id = `sheet-${++this.#sheetSeq}`
      this.#sheets.set(id, { tab: params.tab, command: params.command, sentence: nowSentence, seenState: params.current.state, me: params.current.me })
      return { ok: false, reason: 'sheet_pending', sheet: { id, sentence: nowSentence, drawn: params.drawn } }
    }

    const unread = this.#checkVisible(nowSentence, params.seenWords)
    if (unread.length > 0) return { ok: false, reason: 'unread', unread }

    this.#usedGestures.add(gKey)
    if (this.#usedGestures.size > 512) {
      const first = this.#usedGestures.values().next().value
      if (first !== undefined) this.#usedGestures.delete(first)
    }
    return { ok: true, command: params.command, sentence: nowSentence, sign: this.#signer(params.current.state, params.command) }
  }

  /**
   * Tier-1 entry point: any external/custom UI proposes a command; the Guard renders its canonical
   * `means` in a Top-Layer confirmation sheet and never sends without explicit sheet confirmation.
   */
  proposeExternal(tab: string, current: Known, command: Data, drawn: number): PendingSheet | null {
    const sentence = this.means(current, command)
    if (!sentence) return null
    const sheetSentence: Sentence = { ...sentence, kind: 'sheet', confirm: sentence.confirm ?? sentence.title }
    const id = `sheet-${++this.#sheetSeq}`
    this.#sheets.set(id, { tab, command, sentence: sheetSentence, seenState: current.state, me: current.me })
    return { id, sentence: sheetSentence, drawn }
  }

  /** Confirm a Guard-rendered Top-Layer sheet after a fresh trusted hand gesture on the sheet's commit button. */
  confirmSheet(params: {
    readonly tab: string
    readonly sheetId: string
    readonly gestureId: number
    readonly current: Known
    readonly seenWords: readonly string[]
  }): GuardDecision {
    const gKey = `${params.tab}:sheet:${params.gestureId}`
    if (this.#usedGestures.has(gKey)) return { ok: false, reason: 'duplicate_gesture' }

    const pending = this.#sheets.get(params.sheetId)
    if (!pending || pending.tab !== params.tab) return { ok: false, reason: 'disallowed' }
    this.#sheets.delete(params.sheetId)

    const nowSentence = this.means(params.current, pending.command)
    if (!nowSentence) return { ok: false, reason: 'disallowed' }
    const expected: Sentence = { ...nowSentence, kind: 'sheet', confirm: nowSentence.confirm ?? nowSentence.title }
    if (!sameData(expected, pending.sentence)) return { ok: false, reason: 'stale' }

    const unread = this.#checkVisible(pending.sentence, params.seenWords)
    if (unread.length > 0) return { ok: false, reason: 'unread', unread }

    this.#usedGestures.add(gKey)
    return { ok: true, command: pending.command, sentence: nowSentence, sign: this.#signer(params.current.state, pending.command) }
  }

  cancelSheet(tab: string, sheetId: string): void {
    const pending = this.#sheets.get(sheetId)
    if (pending?.tab === tab) this.#sheets.delete(sheetId)
  }
}

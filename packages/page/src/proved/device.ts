/**
 * A proved page beside the device's key, in the page's Worker (formal/pages). What it computes with are the terms that a proof checker read (`translate`): the page, what is drawn
 * of it, what comes of a press, and the bytes that are signed. This file does what is asked of the device there (`Money.OnlyHanded`): it tells the page what the ledger says, and
 * the key signs what Lean handed it and nothing else.
 *
 * The tab draws and says what somebody did, with what they saw on the element. It can call nothing else here, so no code there can do more than press what the page shows.
 */
import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
import { equalBytes, IntentBody, prefixedHash, principalId, toHex, topic } from '@chronolog-ledger/core'
import { newOnce } from '@chronolog-ledger/kit'
import { LedgerSession } from '@chronolog-ledger/runtime/page'
import type { WorkerContext } from '../worker.js'
import type { Lean, Value } from '@chronolog-ledger/ui/translate'

/** What `translate` has to make of an export for a page of somebody's money. */
export const MONEY = {
  roots: ['Money.money', 'Page.Page.begins', 'Page.Page.Now.told', 'Page.Page.Now.doc', 'Money.Device.does'],
  types: ['Page.Doc', 'Page.Attr', 'Page.Listens', 'Page.Tag', 'Page.Art', 'Money.Person', 'Money.Currency', 'Money.Outcome', 'Money.Ledger', 'Money.Handed', 'Option', 'Prod'],
} as const

/** A picture is only looked at: any elements, in a box of their own. */
export type Picture = readonly (string | { readonly tag: string; readonly attrs: readonly (readonly [string, string])[]; readonly inside: Picture })[]
export type Drawn =
  | { readonly text: string }
  | { readonly picture: Picture; readonly width: number; readonly height: number }
  | { readonly tag: string; readonly cls: string; readonly value: string | null; readonly disabled: boolean; readonly listens: 'click' | 'input' | null
      /** What stands on it, or on the label that it is in. */
      readonly says: string; readonly inside: readonly Drawn[] }
/** What somebody did: at which element, by the places on the way to it, what they saw on it, and what an input holds now. */
export interface Did { readonly at: readonly number[]; readonly saw: string; readonly typed: string | null }

/** What the ledger says, and what became of the payment sent last. */
export interface Person { readonly key: Uint8Array; readonly name: string; readonly has: bigint; readonly final: bigint }
export interface Known { readonly me: Person; readonly others: readonly Person[]; readonly currency: { readonly name: string; readonly logId: Uint8Array; readonly domainId: string; readonly asset: Uint8Array } }
export type Outcome = { readonly is: 'waiting' | 'done' | 'final' } | { readonly is: 'refused' | 'unsure'; readonly why: string }

/** One page in one tab, somewhere in its course. */
export class ProvedPage {
  #at: Value
  #listens = new Map<string, { readonly saw: string; readonly effect: (typed: string | null) => Value }>()
  readonly #page: readonly [Value, Value]
  constructor(private readonly lean: Lean, page: string, known: Known) {
    this.#page = [lean.roots['Money.money'], lean.roots[page]]
    this.#at = lean.call(lean.roots['Page.Page.begins'], ...this.#page, this.#state(known, { is: 'waiting' }))
  }
  #state({ me, others, currency }: Known, outcome: Outcome): Value {
    const { make, list } = this.lean, person = (p: Person) => make('Money.Person', 'mk', toHex(p.key), p.key, p.name, p.has, p.final)
    return make('Money.Ledger', 'mk', person(me), list(others.map(person)), make('Money.Currency', 'mk', currency.name, currency.logId, currency.domainId, currency.asset),
      'why' in outcome ? make('Money.Outcome', outcome.is, outcome.why) : make('Money.Outcome', outcome.is))
  }
  told(known: Known, outcome: Outcome): void {
    this.#at = this.lean.call(this.lean.roots['Page.Page.Now.told'], ...this.#page, this.#at, this.#state(known, outcome))
  }
  /** The document as it is now. What is done with it afterwards is done with this one. */
  draw(): Drawn[] {
    const { lean } = this
    this.#listens = new Map()
    return this.#inside(lean.call(lean.roots['Page.Page.Now.doc'], ...this.#page, this.#at), [], '')
  }
  #inside(doc: Value, way: readonly number[], label: string): Drawn[] {
    const { read, now, items, call } = this.lean, out: Drawn[] = []
    const add = (d: Value): void => {
      const [is, ...f] = read('Page.Doc', d)
      if (is === 'both') { add(f[0]); add(f[1]) }
      if (is === 'text') out.push({ text: now(f[0]) })
      if (is === 'art') out.push({ width: Number(now(f[0])), height: Number(now(f[1])), picture: this.#picture(f[2]) })
      if (is !== 'el') return
      const at = [...way, out.length], [tag, attrs, listener, content] = f, own = this.#words(content), says = own || label
      let cls = '', value: string | null = null, disabled = false
      for (const a of items(attrs)) {
        const [name, x] = read('Page.Attr', a)
        if (name === 'class_') cls = now(x)
        if (name === 'value') value = now(x)
        if (name === 'disabled') disabled = true
      }
      const [kind, effect] = read('Page.Listens', listener), listens = kind === 'click' || kind === 'input' ? kind : null
      if (listens) this.#listens.set(at.join(), { saw: says, effect: typed => (listens === 'click') === (typed === null) ? (typed === null ? effect : call(effect, typed)) : null })
      out.push({ tag: read('Page.Tag', tag)[0], cls, value, disabled, listens, says, inside: this.#inside(content, at, says) })
    }
    add(doc)
    return out
  }
  #words(doc: Value): string {
    const [is, a, b, , inside] = this.lean.read('Page.Doc', doc)
    return is === 'both' ? this.#words(a) + this.#words(b) : is === 'text' ? this.lean.now(a) : is === 'el' ? this.#words(inside) : ''
  }
  #picture(art: Value): Picture {
    const { read, now, items } = this.lean, [is, a, b, c] = read('Page.Art', art)
    if (is === 'both') return [...this.#picture(a), ...this.#picture(b)]
    if (is === 'text') return [now(a)]
    return is === 'el' ? [{ tag: now(a), attrs: items(b).map(p => { const [, name, value] = read('Prod', p); return [now(name), now(value)] as const }), inside: this.#picture(c) }] : []
  }
  /**
   * Somebody did something at an element that `draw` gave last. If another one stands there by now, or it says something else, they didn't mean that: then nothing comes of it, and
   * this is null. Otherwise the page is where that leads, and the answer computes what the key is handed: bytes to sign, or null.
   */
  did({ at, saw, typed }: Did, once: Uint8Array): (() => Uint8Array | null) | null {
    const { lean } = this, there = this.#listens.get(at.join()), effect = there?.saw === saw ? there.effect(typed) : null
    if (effect === null) return null
    const [, next, handed] = lean.read('Prod', lean.call(lean.roots['Money.Device.does'], this.#page[1], this.#at, effect, once))
    this.#at = lean.now(next)
    return () => { const [is, it] = lean.read('Option', handed); return is === 'some' ? lean.now(lean.read('Money.Handed', it)[3]) : null }
  }
}

/** What the ledger doesn't know: which asset the page is about, and what the page calls people, by their principals. */
export interface About {
  readonly currency: { readonly name: string; readonly asset: Uint8Array }
  readonly people: readonly { readonly key: Uint8Array; readonly name: string }[]
}
/** What a tab is told. `answered`: the last of its calls that this comes after. `drawn` is null while there is no money here yet. */
export interface Shown { readonly page: string; readonly answered: number; readonly drawn: readonly Drawn[] | null }

/** What was sent last from a tab. */
interface Sent { readonly id: Uint8Array; readonly once: Uint8Array; factId: string | null; trouble: string | null; found: boolean }
interface Tab { readonly page: ProvedPage | null; answered: number; sent: Sent | null; shown: string }
const TABS = 32
const WORDS: Readonly<Record<string, string>> = { 'row:too_little': 'The account does not hold that much' }
const TX = 'chronolog-ledger/tx/v2'

/** The page that a Worker serves: `export default provedPage(…)` is a whole `worker-extensions.mjs`. `page`: its name in Lean. */
export function provedPage(lean: Lean, page: string, about: (app: LogApplicationSession) => Promise<About | null>) {
  return async ({ app, identity }: WorkerContext) => {
    const ledger = LedgerSession.on(app), me = principalId(identity.publicKey), tabs = new Map<string, Tab>(), hear = new Set<(shown: Shown) => void>()

    const look = async (): Promise<Known | null> => {
      const of = await ledger.refusal() === null ? await about(app) : null
      if (!of) return null
      const { asset, name } = of.currency, { logId, domainId } = await ledger.terms()
      const others = of.people.filter(p => !equalBytes(p.key, me)), keys = [me, ...others.map(p => p.key)], asked = keys.map(owner => ({ kind: 'balance' as const, owner, resourceId: asset }))
      const has = await ledger.read(...asked), final = await ledger.readFinal(...asked)
      const person = (i: number, called: string): Person => ({ key: keys[i]!, name: called, has: has[i]!, final: final.kind === 'final' ? final.answers[i]! : 0n })
      // Who shares a name with somebody is told apart here. Lean offers nobody a payment whose name says less than who it is
      const calls = (p: { key: Uint8Array; name: string }) => (others.some(q => q !== p && q.name === p.name) ? `${p.name} (${toHex(p.key).slice(0, 8)})` : p.name)
      return { currency: { name, logId, domainId, asset }, me: person(0, of.people.find(p => equalBytes(p.key, me))?.name ?? 'You'), others: others.map((p, i) => person(i + 1, calls(p))) }
    }
    const outcome = (sent: Sent | null): Outcome => {
      if (sent?.found) return { is: 'done' }
      if (sent?.trouble) return { is: 'unsure', why: sent.trouble }
      const code = sent?.factId ? ledger.outcome(sent.factId) : undefined
      if (!sent?.factId || code === undefined || code === 'pending') return { is: 'waiting' }
      return code === 'accepted' ? { is: ledger.status(sent.factId) === 'final' ? 'final' : 'done' } : { is: 'refused', why: WORDS[code] ?? `The ledger says ${code}` }
    }
    const show = (id: string, tab: Tab, always = false) => {
      const shown: Shown = { page: id, answered: tab.answered, drawn: tab.page?.draw() ?? null }, is = JSON.stringify(shown.drawn)
      if (is === tab.shown && !always) return
      tab.shown = is
      for (const tell of hear) tell(shown)
    }

    let looking: Promise<void> | null = null, changed = false
    const lookOnce = async () => {
      for (const { sent } of tabs.values()) if (sent?.trouble && !sent.found) {
        // Whether it was carried out after all is the ledger's to say
        const [{ mark }] = await ledger.read({ kind: 'mark', mark: { kind: 'once', onceId: sent.once }, topic: topic('account', me) })
        sent.found = !!mark && equalBytes(mark.txId, sent.id)
      }
      const known = await look()
      for (const [id, tab] of tabs) {
        const at: Tab = tab.page || !known ? tab : { ...tab, page: new ProvedPage(lean, page, known) }
        if (at !== tab) tabs.set(id, at)
        if (known) at.page!.told(known, outcome(at.sent))
        show(id, at)
      }
    }
    /** Tell every tab what the ledger says now. What changes meanwhile is looked at after that, once. */
    const refresh = (): Promise<void> => {
      changed = true
      return looking ??= (async () => { try { while (changed) { changed = false; await lookOnce() } } finally { looking = null } })()
    }
    const stop = app.onChange(() => { if (tabs.size > 0) refresh().catch(() => {}) })

    /** The key signs just these bytes: `submit` refuses an entry of which the agreed name is not the hash of what is in it. */
    const sign = async (bytes: Uint8Array, tab: Tab) => {
      const body = IntentBody.decode(bytes), sent: Sent = tab.sent = { id: prefixedHash(TX, bytes), once: body.once.id, factId: null, trouble: null, found: false }
      try { sent.factId = (await ledger.submit({ intent: { body, signatures: [null] } }, { commandId: toHex(sent.once), keys: [identity.publicKey], approved: sent.id })).factId } catch (error) {
        sent.trouble = error instanceof Error ? error.message : String(error)
      }
      await refresh()
    }
    const methods = {
      /** `id`: what the tab calls itself. */
      async open(id: string): Promise<void> {
        tabs.set(id, { page: null, answered: 0, sent: null, shown: '' })
        for (const old of [...tabs.keys()].slice(0, -TABS)) tabs.delete(old)
        await refresh()
      },
      async did(id: string, count: number, did: Did): Promise<void> {
        const tab = tabs.get(id)
        if (!tab?.page) throw Object.assign(new Error('This page is not open here'), { code: 'PAGE_NOT_OPEN' })
        const handed = tab.page.did(did, newOnce())
        tab.answered = count
        // What is seen changes at once; the bytes take a moment longer
        show(id, tab, true)
        const bytes = handed?.()
        if (bytes) await sign(bytes, tab)
      },
      async close(id: string): Promise<void> { tabs.delete(id) },
    }
    return {
      methods: { 'page.open': methods.open, 'page.did': methods.did, 'page.close': methods.close }, access: { 'page.open': 'read', 'page.did': 'write', 'page.close': 'read' } as const,
      subscribe(tell: (shown: unknown) => void) { hear.add(tell); return () => { hear.delete(tell) } },
      close() { stop(); tabs.clear() },
    }
  }
}

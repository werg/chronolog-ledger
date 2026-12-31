import { expect } from 'vitest'
import { BOOK_ROWS, Payload, toHex, type LedgerRules } from '@chronolog-ledger/core'
import { bookOfRules, boundOf, LedgerState, rulesOf, type Entered, type Outcome } from '@chronolog-ledger/ledger-program/world'
import { configOf, LEDGER, named, type Scenario, type Step } from './ledger-fixtures.js'
import { rust } from './rust-oracle.js'

/** A step as Chronolog's runner is given it. */
export interface Run { readonly step: Step; readonly rules: LedgerRules; readonly entry: Entered; readonly before: LedgerState; readonly came: Outcome }
/** Runs a scenario as a replica does. `checkable`: of a ledger whose steps others check. */
export function runs(s: Scenario, checkable = false): Run[] {
  let state = LedgerState.from(rulesOf(LEDGER, configOf(s.binding, checkable)), s.rows(checkable))
  return s.steps.map(step => {
    const { payload, content, shown, time: atMs, factId: id, author } = step, rules = rulesOf(LEDGER, configOf(step.binding, checkable))
    const entry: Entered = { payload, content, id, atMs, shown, ...author && { author } }, before = state, came = before.run(rules, entry, true)
    state = came.state
    return { step, rules, entry, before, came }
  })
}

/** `stage_name` of `crates/book/src/deal.rs`. What a contract says itself, or fails at, Chronolog's runner says. */
const STAGES: Readonly<Record<string, number>> = { syntax: 1, auth: 2, open: 3, asks: 4, run: 4, program: 4, deal: 5, done: 6 }
interface Plain { readonly code: string; readonly stage: number; readonly fuel: number; readonly lasts: boolean; readonly uses: readonly (readonly [name: string, how: string, turn: number])[]; readonly root: string; readonly bookRoot: string }
/** What differs between two states, as a device is told it, on top of what it had. */
function follow(rows: Map<string, string>, rules: LedgerRules, from: LedgerState | null, to: LedgerState): void {
  to.changes(rules, from, BOOK_ROWS, (topic, { emptied, rows: parts }) => {
    for (const table of emptied) for (const name of [...rows.keys()]) if (name.startsWith(`${topic} ${table} `)) rows.delete(name)
    for (const { table, key, value } of parts) { const name = `${topic} ${table} ${toHex(key)}`; if (value) rows.set(name, toHex(value)); else rows.delete(name) }
  })
}
/** The book's own topic as a read, of which the runner alone knows that every entry asks it (`own.book` writes it, and all three evaluators emit that). */
const isTheBook = ({ name, how }: { readonly name: string; readonly how: string }) => name === 'book' && how === 'read'
/**
 * The modules in the runner of a replica come to what the three layers make of plain rows, step by step: outcome, bound, topics and roots. The money book by itself comes to the same where the
 * rules say yes, and so does whoever is shown its step, accepted or not, from the evidence alone. And whoever follows by what differs has just the rows that somebody gets who begins with the last state.
 */
export function inRunner(s: Scenario): Run[] {
  const all = runs(s), plain = rust('run', s.request()) as Plain[], followed = new Map<string, string>(), whole = new Map<string, string>()
  const told = all.map(({ rules, step, came: { code, stage, state, lasts, at } }, i) => {
    const { fuel, uses } = boundOf(rules, step.payload)
    return { code, stage: STAGES[stage], fuel: Number(fuel), lasts: at === undefined ? lasts : plain[i]!.lasts, root: toHex(state.root), bookRoot: toHex(state.bookRoot),
      uses: uses.filter(u => !isTheBook(u)).map(({ name, how, turn = 0, fixed, spends }) => [name, fixed ? 'fixed' : spends ? 'spend' : how, turn]) }
  })
  expect(named(s, told)).toEqual(named(s, plain))
  for (const [i, { rules, entry: { payload, ...entry }, step, before, came }] of all.entries()) {
    const { code, stage, state, shows, at } = came, of = `${s.name}: ${step.name}`
    if (shows) {
      const { input, fuel } = Payload.decode(payload).book, asked = { ...entry, input, fuel }, book = bookOfRules(rules), alone = before.runBook(book, { ...asked, given: shows.given }), judged = before.judgeBook(book, asked, shows)
      // The rules said no to what the book would have taken
      const rulesRefuse = code !== 'accepted' && at === undefined
      const comes = (x: { readonly code: string; readonly root: Uint8Array }) => ({ code: x.code, root: toHex(x.root) }), itself = comes({ code: alone.code, root: alone.state.bookRoot })
      if (!rulesRefuse) expect(itself, of).toEqual(comes({ code, root: state.bookRoot }))
      expect(judged && comes(judged), of).toEqual(itself)
      if (judged && !rulesRefuse && code !== 'accepted') expect(STAGES[judged.stage], of).toBe(STAGES[stage])
    }
    if (i === 0) follow(followed, rules, null, before)
    follow(followed, rules, before, state)
  }
  const last = all.at(-1)
  if (last) follow(whole, last.rules, null, last.came.state)
  expect(new Map([...followed].sort()), s.name).toEqual(new Map([...whole].sort()))
  return all
}

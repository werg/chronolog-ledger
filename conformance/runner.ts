import { expect } from 'vitest'
import { ledgerConfig, toHex, type LedgerRules } from '@chronolog-ledger/core'
import { LEDGER_ROWS } from '../packages/runtime/src/tables.js'
import { boundOf, LedgerState, rulesOf, type Entered, type Outcome } from '@chronolog-ledger/ledger-program/world'
import { LEDGER, named, payloadOf, type Scenario, type Step } from './ledger-fixtures.js'
import { rust } from './rust-oracle.js'

/** A step as Chronolog's runner is given it. */
export interface Run { readonly step: Step; readonly rules: LedgerRules; readonly entry: Entered; readonly before: LedgerState; readonly came: Outcome }
/** Runs a scenario as a replica does. */
export function runs(s: Scenario): Run[] {
  let state = LedgerState.from(LEDGER.domainId, s.rows())
  return s.steps.map(step => {
    const { maxFuel, programs, admission = null } = step.binding, rules = rulesOf(LEDGER, ledgerConfig({ maxFuel, programs, admission, checkable: null }))
    const entry: Entered = { transaction: step.transaction, id: step.factId, atMs: step.time, shown: step.shown, ...step.author && { author: step.author } }
    const before = state, came = before.run(rules, entry, step.evidence, true)
    state = came.state
    return { step, rules, entry, before, came }
  })
}

/** `stage` of `crates/ledger/src/messages.rs`. */
const STAGES = ['bytes', 'syntax', 'signatures', 'reading', 'asking', 'deal', 'commit']
interface Plain { readonly code: string; readonly stage: number; readonly fuel: number; readonly lasts: boolean; readonly uses: readonly (readonly [name: string, how: string, turn: number])[]; readonly root: string }
/** What differs between two states, as a device is told it, on top of what it had. */
function follow(rows: Map<string, string>, rules: LedgerRules, from: LedgerState | null, to: LedgerState): void {
  to.changes(rules, from, LEDGER_ROWS, (topic, { emptied, rows: parts }) => {
    for (const table of emptied) for (const name of [...rows.keys()]) if (name.startsWith(`${topic} ${table} `)) rows.delete(name)
    for (const { table, key, value } of parts) { const name = `${topic} ${table} ${toHex(key)}`; if (value) rows.set(name, toHex(value)); else rows.delete(name) }
  })
}
/**
 * The module in the runner of a replica comes to what the rules make of plain rows, step by step: outcome, bound, topics and root. Whoever is shown a step, accepted or not, comes to the same
 * from its evidence alone. And whoever follows by what differs has just the rows that somebody gets who begins with the last state.
 */
export function inRunner(s: Scenario): Run[] {
  const all = runs(s), plain = rust('run', s.request()) as Plain[], followed = new Map<string, string>(), whole = new Map<string, string>()
  const told = all.map(({ rules, step, came: { code, stage, state, lasts } }) => {
    const { fuel, uses } = boundOf(rules, payloadOf(step))
    return { code, stage: STAGES.indexOf(stage), fuel: Number(fuel), lasts, uses: uses.map(({ name, how, turn = 0, fixed, spends }) => [name, fixed ? 'fixed' : spends ? 'spend' : how, turn]), root: toHex(state.root) }
  })
  expect(named(s, told)).toEqual(named(s, plain))
  for (const [i, { rules, entry, step, before, came }] of all.entries()) {
    const { code, stage, fuel, state } = came, judged = before.judge(rules, entry, step.evidence, came.shown!.witness)
    expect(judged && { ...judged, root: toHex(judged.root) }, `${s.name}: ${step.name}`).toEqual({ code, stage, fuel, root: toHex(state.root) })
    if (i === 0) follow(followed, rules, null, before)
    follow(followed, rules, before, state)
  }
  const last = all.at(-1)
  if (last) follow(whole, last.rules, null, last.came.state)
  expect(new Map([...followed].sort()), s.name).toEqual(new Map([...whole].sort()))
  return all
}

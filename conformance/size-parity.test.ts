import { expect, it } from 'vitest'
import { TransitionIntent } from '@chronolog-ledger/core'
import { fixed, oracle, rowsOf, transactionOf, type Scenario, type Step } from './ledger-fixtures.js'
import { vectors } from './ledger-scenarios.js'
import { rowVectors } from './row-scenarios.js'
import { native } from './rust-oracle.js'
import { turn } from './turn.js'

/**
 * How large a step is for somebody who has to be shown it (Spec 07 §7.2), in Lean and in Rust. Neither says the number, so it is found: a transaction that says it shows a byte more of other
 * logs counts a byte more. Each transaction of the shared scenarios is tried with just as much as still fits and with a byte more, and both have to say the same of the two.
 */
const MOST = 512 * 1024, LEAST = 1 << 16, FUEL = 4_000_000n
/** The same transaction, with a statement that nobody brings, so that it is refused right after its size was looked at and leaves nothing. */
const probe = (step: Step, shows: number): Step => {
  const intent = TransitionIntent.decode(step.intent)
  const body = { ...intent.body, rules: null, shows, statements: [fixed(0xee)] }
  return { ...step, transaction: transactionOf(TransitionIntent.encode({ ...intent, body }), []), evidence: [], shown: [], binding: { ...step.binding, maxFuel: FUEL } }
}
const readable = (step: Step) => { try { return TransitionIntent.decode(step.intent).body.shows <= MOST } catch { return false } }

interface Tried { readonly step: Step; fits: number; over: number }
const isOver = (code: string) => /^bounds:(not_checkable|exceeded)@1$/u.test(code)

it('is the same to a byte, whatever a transaction does', async () => {
  const scenarios = [...vectors(), ...rowVectors()]
  const tried = new Map(scenarios.flatMap(s => s.steps.filter(readable).map((step): [Step, Tried] => [step, { step, fits: LEAST, over: MOST + 1 }]))), all = tried.size
  /** Each history once, where others check it, and before each of its steps the same step with so much shown: what became of these. */
  const ask = (of: readonly Scenario[], shows: (t: Tried) => readonly number[], run: (lines: readonly Uint8Array[]) => readonly unknown[]) => {
    const steps = of.map(s => s.steps.flatMap(step => {
      const t = tried.get(step), maxFuel = step.binding.maxFuel < FUEL ? step.binding.maxFuel : FUEL
      return [...(t ? shows(t) : []).map(n => ({ t, step: probe(step, n) })), { t: undefined, step: { ...step, binding: { ...step.binding, maxFuel } } }]
    }))
    const came = new Map<Tried, string[]>()
    rowsOf(run(of.map((s, i) => s.request(steps[i]!.map(x => x.step), true)))).forEach((rows, i) => rows.forEach(({ code }, j) => {
      const { t } = steps[i]![j]!
      if (t) came.set(t, [...came.get(t) ?? [], code])
    }))
    return came
  }
  const rust = (lines: readonly Uint8Array[]) => native('run', lines).map(l => JSON.parse(l) as unknown)
  // Those that are refused for something else before, or are too large with the least, have no such place
  for (const [t, [code]] of ask(scenarios, () => [LEAST], rust)) if (/@[01]$/u.test(code!)) tried.delete(t.step)
  const mid = (t: Tried) => (t.fits + t.over) >> 1
  while ([...tried.values()].some(t => t.over - t.fits > 1)) {
    for (const [t, [code]] of ask(scenarios, t => [mid(t)], rust)) if (isOver(code!)) t.over = mid(t); else t.fits = mid(t)
    await turn()
  }
  for (let i = 0; i < scenarios.length; i += 16) {
    for (const [{ step }, came] of ask(scenarios.slice(i, i + 16), t => [t.fits, t.over], lines => oracle(['run'], lines))) expect([isOver(came[0]!), came[1]], step.name).toEqual([false, 'bounds:not_checkable@1'])
    await turn()
  }
  expect(tried.size).toBeGreaterThan(all / 2)
}, 240_000)

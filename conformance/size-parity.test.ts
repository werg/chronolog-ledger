import { expect, it } from 'vitest'
import { BookInput, ownHash, ownOf, ownPart, Payload } from '@chronolog-ledger/core'
import { fixed, oracle, rowsOf, type Scenario, type Step } from './ledger-fixtures.js'
import { vectors } from './ledger-scenarios.js'
import { giveVectors } from './give-scenarios.js'
import { rust } from './rust-oracle.js'
import { turn } from './turn.js'

/**
 * How large a step can be for somebody who has to be shown it (Spec 07 §7.2), in Lean and in Rust. Neither says the number, so it is found: a deal that says it shows a byte more of other
 * logs counts a byte more. Each deal of the shared scenarios is tried with just as much as still fits and with a byte more, and both have to say the same of the two.
 */
const MOST = 1 << 17
/** The same entry, with a statement that nobody brings, so that it is refused right after its size was looked at and leaves nothing. */
const probe = (step: Step, shows: number): Step => {
  const { own, book, signatures } = Payload.decode(step.payload), input = BookInput.decode(book.input), mine = { ...ownOf(own), rules: null }
  const deal = { ...input.deal, shows, statements: [fixed(0xee)] }
  return { ...step, shown: [], payload: Payload.encode({ own: ownPart(mine), signatures, book: { ...book, input: BookInput.encode({ ...input, own: ownPart(mine) && ownHash(mine), deal, statements: [] }) } }) }
}
const readable = (step: Step) => { try { probe(step, 0); return true } catch { return false } }

interface Tried { readonly step: Step; fits: number; over: number }
const OVER = 'bounds:exceeded@1'

it('is the same to a byte, whatever a deal does', async () => {
  const scenarios = [...vectors(), ...giveVectors()]
  const tried = new Map(scenarios.flatMap(s => s.steps.filter(readable).map((step): [Step, Tried] => [step, { step, fits: 0, over: MOST }]))), all = tried.size
  /** Each history once, where others check it, and before each of its steps the same step with so much shown: what became of these. */
  const ask = (of: readonly Scenario[], shows: (t: Tried) => readonly number[], run: (lines: readonly Uint8Array[]) => readonly unknown[]) => {
    const steps = of.map(s => s.steps.flatMap(step => { const t = tried.get(step); return [...(t ? shows(t) : []).map(n => ({ t, step: probe(step, n) })), { t: undefined, step }] }))
    const came = new Map<Tried, string[]>()
    rowsOf(run(of.map((s, i) => s.request(steps[i]!.map(x => x.step), true)))).forEach((rows, i) => rows.forEach(({ code }, j) => {
      const { t } = steps[i]![j]!
      if (t) came.set(t, [...came.get(t) ?? [], code])
    }))
    return came
  }
  const alone = (lines: readonly Uint8Array[]) => lines.map(l => rust('run', l))
  // Those that are refused for something else before, or are too large with nothing shown, have no such place
  for (const [t, codes] of ask(scenarios, () => [0, MOST], alone)) if (codes[0] === OVER || codes[1] !== OVER) tried.delete(t.step)
  const mid = (t: Tried) => (t.fits + t.over) >> 1
  while ([...tried.values()].some(t => t.over - t.fits > 1)) {
    for (const [t, [code]] of ask(scenarios, t => [mid(t)], alone)) if (code === OVER) t.over = mid(t); else t.fits = mid(t)
    await turn()
  }
  for (let i = 0; i < scenarios.length; i += 16) {
    for (const [{ step }, came] of ask(scenarios.slice(i, i + 16), t => [t.fits, t.over], lines => oracle('run', lines))) expect([came[0] === OVER, came[1]], step.name).toEqual([false, OVER])
    await turn()
  }
  expect(tried.size).toBeGreaterThan(all / 2)
}, 240_000)

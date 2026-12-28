import { expect, it } from 'vitest'
import { CHECKABLE_FUEL, Payload } from '@chronolog-ledger/core'
import { boundOf } from '@chronolog-ledger/ledger-program/world'
import { badTransactions } from './bad-transactions.js'
import { vectors } from './ledger-scenarios.js'
import { giveVectors } from './give-scenarios.js'
import { runs } from './runner.js'
import { turn } from './turn.js'

/**
 * What an entry takes in Chronolog's runner, of what the rules say from its bytes alone that it can take at most (Spec 03 §2.2, `crates/rules/src/work.rs`, `crates/book/src/work.rs`). The runner
 * stops one that takes more, on every replica alike, and then an entry fails that should not. So the dearest that anybody could make up have to leave this much of it over. Most of it is evidence, whose price
 * follows from what is touched and not from what stands there, so it needn't be more.
 */
const LEAVES = 1.3
/** The most that whoever checks a step of the book looks at (`MAX_STEP_BYTES` of `crates/book/src/work.rs`). */
const MAX_STEP_BYTES = 512 << 10
/** What a step of the book can need as evidence, by the topics it names and the fuel that the entry lets the book take (`EVIDENCE_PER_TOPIC` and `EVIDENCE_PER_FUEL` there, Spec 07 §7.2). */
const evidenceOf = (topics: number, fuel: number) => 9_300 * topics + 80 * fuel
interface Took { readonly name: string; readonly took: number; readonly of: number }
const say = (what: string, all: readonly Took[]) => {
  const worst = [...all].sort((a, b) => b.took / b.of - a.took / a.of).slice(0, 25)
  console.info([what, ...worst.map(x => `${(x.took / x.of).toFixed(2).padStart(5)} ${String(x.took).padStart(8)} ${String(x.of).padStart(8)}  ${x.name}`)].join('\n'))
}

it('takes no more than its bytes say, with room to spare, and needs no more evidence than follows from them', { timeout: 240_000 }, async () => {
  const all: Took[] = [], shown: Took[] = []
  for (const s of [...badTransactions(), ...vectors(), ...giveVectors()]) {
    // What fails or never ends takes all that it may, and that is what it is for
    for (const { step, rules, came: { code, fuel, shows } } of runs(s)) {
      const name = `${s.name}: ${step.name}`
      if (code !== 'program:work_limit') all.push({ name, took: Number(fuel), of: Number(boundOf(rules, step.payload).fuel) })
      if (shows) shown.push({ name, took: shows.witness.length + shows.above.witness.length, of: evidenceOf(shows.above.topics.length, Number(Payload.decode(step.payload).book.fuel)) })
    }
    await turn()
  }
  say('of its bound, took, bound', all)
  for (const x of all) expect(x.took * LEAVES, x.name).toBeLessThanOrEqual(x.of)
  say('of what follows, evidence, what follows', shown)
  // Among them are some that a checkable ledger refuses for this very sum
  expect(Math.max(...shown.map(x => x.took))).toBeGreaterThan(MAX_STEP_BYTES)
  for (const x of shown) expect(x.took, x.name).toBeLessThanOrEqual(x.of)
})

it('can be shown to a home whatever it is, if others check the ledger, and judged there for what a home may take', { timeout: 240_000 }, async () => {
  const bytes: Took[] = []
  for (const s of [...badTransactions(), ...vectors(), ...giveVectors()]) {
    for (const { step, came: { shows, code, fuel } } of runs(s, true)) if (shows && code !== 'bounds:exceeded') {
      const name = `${s.name}: ${step.name}`
      bytes.push({ name, took: shows.witness.length + shows.above.witness.length, of: MAX_STEP_BYTES })
      expect(fuel, name).toBeLessThanOrEqual(CHECKABLE_FUEL)
    }
    await turn()
  }
  say('of the most, bytes, most', bytes)
  expect(bytes.length).toBeGreaterThan(100)
  for (const x of bytes) expect(x.took, x.name).toBeLessThanOrEqual(x.of)
})

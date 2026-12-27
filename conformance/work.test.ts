import { expect, it } from 'vitest'
import { CHECKABLE_FUEL } from '@chronolog-ledger/core'
import { boundOf } from '@chronolog-ledger/ledger-program/world'
import { badTransactions } from './bad-transactions.js'
import { payloadOf } from './ledger-fixtures.js'
import { vectors } from './ledger-scenarios.js'
import { runs } from './runner.js'
import { shownToHome, smallSteps } from './shown-steps.js'
import { turn } from './turn.js'

/**
 * What a transition takes in Chronolog's runner, of what the rules say from its bytes alone that it can take at most (Spec 03 §2.2, `crates/ledger/src/work.rs`). The runner stops one that takes
 * more, on every replica alike, and then a transition fails that should not. So the dearest that anybody could make up have to leave this much of it over.
 */
const LEAVES = 2

it('takes no more than its bytes say, with room to spare', { timeout: 600_000 }, async () => {
  const bad = badTransactions(), homes = shownToHome(bad), all: { name: string; took: number; bound: number }[] = []
  // What a home pays for being shown a step or a refusal: the dearest there are, and the largest that fits
  expect(homes.length).toBeGreaterThan(bad.length / 2)
  for (const s of [...bad, ...homes, smallSteps(), ...vectors()]) {
    for (const { step, rules, came } of runs(s)) {
      // What another ledger's program may take to judge a step is taken whole, however little it needs
      const asked = came.fuel >= CHECKABLE_FUEL ? CHECKABLE_FUEL : 0n
      all.push({ name: s.steps.length > 1 ? s.name + ': ' + step.name : s.name, took: Number(came.fuel - asked), bound: Number(boundOf(rules, payloadOf(step)).fuel - asked) })
    }
    await turn()
  }
  const worst = all.sort((a, b) => b.took / b.bound - a.took / a.bound)
  console.info(['of its bound, took, bound', ...worst.slice(0, 40).map(x => `${(x.took / x.bound).toFixed(2).padStart(5)} ${String(x.took).padStart(8)} ${String(x.bound).padStart(8)}  ${x.name}`)].join('\n'))
  for (const x of all) expect(x.took * LEAVES, x.name).toBeLessThanOrEqual(x.bound)
})

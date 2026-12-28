import { equalBytes, rowId } from '@chronolog-ledger/core'
import { defineAsset } from './assets.js'
import { idOf, type IntentPlan } from './intent.js'
import { FOR_GOOD, sell } from './rows.js'
import { testSigner, type TestLedger } from './testing.js'

let offered = 0

/**
 * That what `payout` pays `to` of `resourceId` is no price of anything (Spec 28 §13). `to` puts something up for the least that can be asked, and somebody else adds
 * taking it to the plan without paying for it. Gives what comes of the payout alone, and of the payout with that: `accepted` for the second would mean that
 * their own money had paid them.
 */
export function asAPrice(l: TestLedger, payout: IntentPlan, to: ReturnType<typeof testSigner>, resourceId: Uint8Array): [string, string] {
  const eve = testSigner('eve')
  if (!l.signers.some(s => equalBytes(s.principalId, eve.principalId))) l.signers.push(eve)
  const thing = l.asset(to, `for sale ${++offered}`)
  l.apply(defineAsset(thing, to.principalId, [{ to: to.principalId, amount: 1n }]))
  const offer = l.sign(sell({ from: to.principalId, sum: { resourceId: thing.resourceId, amount: 1n }, price: { resourceId, amount: 1n }, until: FOR_GOOD }))
  l.submit(offer)
  const taking = { from: { rowId: rowId(idOf(offer), 0), resourceId: thing.resourceId, owner: to.principalId }, amount: 1n, to: eve.principalId, by: eve.principalId }
  return [l.outcome(payout), l.outcome({ ...payout, takes: [...payout.takes ?? [], taking] })]
}

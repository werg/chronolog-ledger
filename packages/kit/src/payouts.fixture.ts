import { equalBytes } from '@chronolog-ledger/core'
import { defineAsset } from './assets.js'
import type { IntentPlan } from './intent.js'
import { aside, asksFor, sale, setAside } from './terms.js'
import { program, testSigner, type TestLedger } from './testing.js'

let offered = 0

/**
 * That what `payout` pays `to` of `resourceId` is no price of anything (Spec 28 §13). `to` puts something up for the least that can be asked, and somebody else adds
 * taking it to the plan without paying for it. Gives what comes of the payout alone, and of the payout with that: `accepted` for the second would mean that
 * their own money had paid them.
 */
export function asAPrice(l: TestLedger, payout: IntentPlan, to: ReturnType<typeof testSigner>, resourceId: Uint8Array): [string, string] {
  const eve = testSigner('eve')
  if (!l.signers.some(s => equalBytes(s.principalId, eve.principalId))) l.signers.push(eve)
  const item = l.asset(to, `for sale ${++offered}`)
  l.apply(defineAsset(item, to.principalId, [{ to: to.principalId, amount: 1n }]))
  const offer = aside(program('terms').id, sale({ owner: to.principalId, sum: { resourceId: item.resourceId, amount: 1n }, price: { resourceId, amount: 1n } }))
  l.apply(setAside(offer, to.principalId))
  const taking = asksFor(offer, 1n, { taker: eve.principalId, to: eve.principalId, by: { signers: [eve.principalId] } })
  return [l.outcome(payout), l.outcome({ ...payout, asks: [...payout.asks ?? [], taking] })]
}

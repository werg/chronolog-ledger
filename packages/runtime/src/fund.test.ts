import { fromHex } from '@chronolog-ledger/core'
import { asset, dealWithFund, FundTerms, keySigner, newFund, pay, signTransition, withdrawFromFund, type IntentPlan } from '@chronolog-ledger/kit'
import { provedFund } from '@chronolog-ledger/kit/testing'
import { createLogIdentity } from '@chronolog/peer-session'
import { expect, it } from 'vitest'
import { loadLedgerProgram } from './content.js'
import { LEDGER_DOMAIN } from './ledger-session.js'
import { onceNo } from './ordered.fixture.js'
import { createLedgerLog, openLedger } from './replica.js'
import { beginning, enter, genesisOf, give } from './testing.js'

it('a strategy that is proved to keep the fund\'s law trades on a replica', async () => {
  const strategy = provedFund('strategy'), clock = { t: 100_000 }, now = () => clock.t, owner = createLogIdentity()
  const { genesis, entries } = createLedgerLog({ creator: owner, createdAtMs: clock.t, finality: { signers: { roles: ['owner'] }, quietMs: 1_000, intervalMs: 0 } })
  const alice = keySigner(owner), A = alice.principalId, ref = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN, maxFuel: 10_000_000n }
  const ku = asset(ref, A, { name: 'ku', supply: 'fixed' }), corn = asset(ref, A, { name: 'corn', supply: 'fixed' })
  const a = await openLedger({ genesis, identity: owner, now })
  await give(a, entries)
  await a.bind(await loadLedgerProgram(), genesisOf({ programs: [strategy.bytes], assets: [ku, corn], accounts: [ku, corn].map(x => ({ owner: A, resourceId: x.resourceId, amount: 1_000n })) }))
  let n = 0
  const run = async (plan: IntentPlan) => {
    const t = signTransition({ ...ref, author: a.author }, { ...plan, once: { id: onceNo(++n) } }, [alice])
    const { outcome } = await enter(a, t, { commandId: `step ${n}`, authorTimeMs: ++clock.t, keys: [alice.publicKey] })
    return { outcome, t }
  }
  const terms: FundTerms = { of: [ku.resourceId, corn.resourceId], owner: A }
  const begun = await run(newFund(strategy.id, null, terms, A)), at = beginning(begun.t)
  expect(begun.outcome).toBe('accepted')
  expect((await run(pay({ from: A, to: at.thing, resourceId: ku.resourceId, amount: 500n }))).outcome).toBe('accepted')
  // It buys for 10 and sells for 13; the law allows 10 at most, and 12 at least
  expect((await run(dealWithFund(at, null, terms, A, 1, 30n, 300n))).outcome).toBe('accepted')
  expect((await run(dealWithFund(at, null, terms, A, 1, 1n, 11n))).outcome).toBe('ask:no(4)')
  expect((await run(dealWithFund(at, null, terms, A, 1, 11n, 1n))).outcome).toBe('ask:no(3)')
  expect((await run(dealWithFund(at, null, terms, A, 0, 26n, 2n))).outcome).toBe('accepted')
  expect((await run(withdrawFromFund(at, null, terms, { signers: [A] }, 1, 28n, A))).outcome).toBe('accepted')
  expect((await run(withdrawFromFund(at, null, terms, { signers: [A] }, 1, 1n, A))).outcome).toBe('ask:no(6)')
}, 60_000)

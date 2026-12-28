import { compareBytes, toHex } from '@chronolog-ledger/core'
import { asset, keySigner, pay, type IntentPlan, type Signer } from '@chronolog-ledger/kit'
import { program } from '@chronolog-ledger/kit/testing'
import { LEDGER_DOMAIN, type LedgerSession } from '@chronolog-ledger/runtime'
import { BFT, ONE, onceNo, openLog, setup } from '@chronolog-ledger/runtime/fixture'
import { beginning, enter, genesisOf, signed } from '@chronolog-ledger/runtime/testing'
import { expect, it } from 'vitest'
import { dealWithFund, FundTerms, keepsLaw, letTrade, newFund, stopStrategy, withdrawFromFund, type FundLaw } from './fund.js'
import { provedStrategy } from './strategies.js'

const fund = program('fund'), strategy = provedStrategy('strategy'), other = provedStrategy('heap_terms'), S = strategy.module

it('under its law, a strategy trades once members have checked it, stops when they say that it breaks it, and its owner gets the money out', async () => {
  const { net, clock, a, all, alice, members, ref, start } = await openLog(BFT)
  const owner = keySigner(alice), A = owner.principalId, ku = asset(ref, A, { name: 'ku', supply: 'fixed' }), corn = asset(ref, A, { name: 'corn', supply: 'fixed' })
  // The members who order the log check strategies too. One of the four may lie
  const checkers = members.map(keySigner).sort((a, b) => compareBytes(a.principalId, b.principalId)), keys = [owner, ...checkers].map(c => c.publicKey)
  await start(genesisOf({ assets: [ku, corn], accounts: [ku, corn].map(x => ({ owner: A, resourceId: x.resourceId, amount: 1_000n })) }), undefined, {}, undefined, [fund.bytes])
  let n = 0
  /** Entered on one replica and final on each, with the same outcome. */
  const run = async (plan: IntentPlan) => {
    clock.t++
    const entry = await signed(a, { ...plan, once: { id: onceNo(++n) } }, [owner]), { factId } = await enter(a, entry, { commandId: `step ${n}`, keys })
    await net.settle()
    const [outcome, ...others] = all.map(r => r.outcome(factId))
    expect(all.map(r => r.status(factId))).toEqual(all.map(() => 'final'))
    expect(others).toEqual(others.map(() => outcome))
    return { outcome, entry }
  }
  const comesTo = async (plan: IntentPlan) => (await run(plan)).outcome
  const law: FundLaw = { law: strategy.law, liars: 1, checkers: checkers.map(c => c.principalId) }, terms: FundTerms = { of: [ku.resourceId, corn.resourceId], law, owner: A }, mine = { signers: [A] }
  const begun = await run(newFund(fund.id, terms, A)), at = beginning(begun.entry)
  expect(begun.outcome).toBe('accepted')
  expect(await comesTo(pay({ from: A, to: at.thing, resourceId: ku.resourceId, amount: 500n }))).toBe('accepted')
  // Each comes with the entry that has it trade, so nobody had it before
  for (const { bytes } of [strategy, other]) await a.putContent(bytes)
  const trades = (it: typeof strategy, who: readonly Signer[]) => letTrade(at, mine, it.module, { word: keepsLaw(ref, law.law, it, who) })
  expect(await comesTo(trades(strategy, checkers.slice(0, 1)))).toBe('no:7')
  expect(await comesTo(trades(strategy, checkers.slice(0, 2)))).toBe('accepted')
  // It buys for 10 and sells for 13; the law allows 10 at most, and 12 at least
  const deal = (side: 0 | 1, brings: bigint, least: bigint, by = S) => comesTo(dealWithFund(at, terms, by, A, side, brings, least))
  expect(await deal(1, 30n, 300n)).toBe('accepted')
  expect(await deal(1, 1n, 11n)).toBe('no:4')
  expect(await deal(1, 11n, 1n)).toBe('no:3')
  expect(await deal(0, 26n, 2n)).toBe('accepted')
  expect(await comesTo(trades(other, checkers.slice(1, 3)))).toBe('accepted')
  expect(await comesTo(stopStrategy(at, ref, law.law, other.module, checkers.slice(2), A))).toBe('accepted')
  expect(await deal(1, 1n, 1n, other.module)).toBe('no:3')
  expect(await comesTo(withdrawFromFund(at, terms, mine, 0, 200n, A))).toBe('accepted')
}, 120_000)

it('a member who may only write brings programs nobody has seen and starts a contract with them, which holds its own state and money', async () => {
  const { net, clock, b, all, coin, ref, bob, send } = await setup(ONE)
  const owner = keySigner(bob), B = owner.principalId, corn = asset(ref, B, { name: 'corn', supply: 'fixed' }), terms: FundTerms = { of: [coin.resourceId, corn.resourceId], law: null, owner: B }
  // The log's own programs are not for Bob to bind
  const { module, exportName, imports, builtins } = b.session.bindings()[0]!
  expect(await b.session.submitAuthority([{ relation: 'bind', topics: [`${LEDGER_DOMAIN}/game`], module, exportName, imports, builtins, initialState: null }])).toMatchObject({ ok: false, code: 'AUTHORITY_UNAUTHORIZED' })
  await send(b, 40n)
  await net.settle()
  let n = 100
  /** Entered by Bob and final everywhere, with the same outcome. */
  const run = async (plan: IntentPlan, on: LedgerSession = b) => {
    clock.t++
    const entry = await signed(on, { ...plan, once: { id: onceNo(++n) } }, [owner]), { factId } = await enter(on, entry, { commandId: `bob ${n}`, keys: [owner.publicKey] })
    await net.settle()
    expect(all.map(r => [r.status(factId), r.outcome(factId)])).toEqual(all.map(() => ['final', 'accepted']))
    return entry
  }
  for (const bytes of [fund.bytes, strategy.bytes]) await b.putContent(bytes)
  const at = beginning(await run(newFund(fund.id, terms, B))), mine = { signers: [B] }
  await run(pay({ from: B, to: at.thing, resourceId: coin.resourceId, amount: 30n }))
  await run(letTrade(at, mine, S))
  await run(withdrawFromFund(at, terms, mine, 0, 5n, B))
  for (const r of all) expect([(await r.balances(at.thing)).get(toHex(coin.resourceId)), (await r.balances(B)).get(toHex(coin.resourceId))]).toEqual([25n, 15n])
}, 60_000)

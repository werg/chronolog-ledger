import { compareBytes, fromHex, toHex } from '@chronolog-ledger/core'
import { admitLawModule, asset, checkAndPrepareLawClaim, convictLawModule, keySigner, lawsSpecHash, pay, signLawRefutation, signTransition, wayOut, type IntentPlan, type Signer } from '@chronolog-ledger/kit'
import { program } from '@chronolog-ledger/kit/testing'
import { createLedgerLog, LEDGER_DOMAIN, loadLedgerProgram, openLedger, type LedgerSession } from '@chronolog-ledger/runtime'
import { BFT, ONE, onceNo, openLog, setup } from '@chronolog-ledger/runtime/fixture'
import { beginning, enter, genesisOf, give } from '@chronolog-ledger/runtime/testing'
import { createLogIdentity } from '@chronolog/peer-session'
import { expect, it } from 'vitest'
import { changeStrategy, dealWithFund, FundTerms, newFund, withdrawFromFund } from './fund.js'
import { provedFund } from './strategies.js'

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

it('under its law, a strategy trades once members have checked it, stops when they convict it, and its owner gets the money out', async () => {
  const strategy = provedFund('strategy'), other = provedFund('heap_terms'), exit = program('fund_exit'), laws = lawsSpecHash(strategy.law)
  const { net, clock, a, m, all, alice, members, ref, start } = await openLog(BFT)
  const owner = keySigner(alice), A = owner.principalId, ku = asset(ref, A, { name: 'ku', supply: 'fixed' }), corn = asset(ref, A, { name: 'corn', supply: 'fixed' })
  // The members who order the log check strategies too. One of the four may lie
  const checkers = members.map((it, i) => ({ signer: keySigner(it), on: m[i]! })), sorted = checkers.map(c => c.signer.principalId).sort(compareBytes)
  await start(genesisOf({ programs: [strategy.bytes, exit.bytes], assets: [ku, corn], accounts: [ku, corn].map(x => ({ owner: A, resourceId: x.resourceId, amount: 1_000n })) }), undefined, { admission: { liars: 1, checkers: sorted } })
  let n = 0
  /** Entered on one replica and final on each, with the same outcome. */
  const run = async (on: LedgerSession, signer: Signer, plan: IntentPlan) => {
    const t = signTransition({ ...ref, author: on.author }, { ...plan, once: { id: onceNo(++n) } }, [signer])
    const { factId } = await enter(on, t, { commandId: `step ${n}`, authorTimeMs: ++clock.t, keys: [signer.publicKey] })
    await net.settle()
    const [outcome, ...others] = all.map(r => r.outcome(factId))
    expect(all.map(r => r.status(factId))).toEqual(all.map(() => 'final'))
    expect(others).toEqual(others.map(() => outcome))
    return { outcome, t }
  }
  const byAlice = async (plan: IntentPlan) => (await run(a, owner, plan)).outcome
  const admit = async ({ id: module, law, verdict }: typeof strategy) => {
    const bundle = { laws, module, proof: verdict.proof }, claims = []
    for (const { signer, on } of checkers.slice(0, 2)) {
      const checked = await checkAndPrepareLawClaim(ref, signer, law, bundle, () => verdict)
      if (checked.verdict !== 'passed') throw new Error(checked.reason)
      expect((await run(on, signer, checked.commitPlan)).outcome).toBe('accepted')
      claims.push(checked.claim)
    }
    expect(await byAlice(admitLawModule(bundle, claims.slice(0, 1)))).toBe('admit:too_few_claims')
    expect(await byAlice(admitLawModule(bundle, claims))).toBe('accepted')
  }
  const terms: FundTerms = { of: [ku.resourceId, corn.resourceId], owner: A }
  expect(await byAlice(newFund(strategy.id, laws, terms, A))).toBe('program:not_admitted')
  await admit(strategy)
  const begun = await run(a, owner, newFund(strategy.id, laws, terms, A)), at = beginning(begun.t)
  expect(begun.outcome).toBe('accepted')
  expect(await byAlice(pay({ from: A, to: at.thing, resourceId: ku.resourceId, amount: 500n }))).toBe('accepted')
  expect(await byAlice(dealWithFund(at, laws, terms, A, 1, 30n, 300n))).toBe('accepted')
  expect(await byAlice(dealWithFund(at, null, terms, A, 1, 1n, 10n))).toBe('ask:other_laws')
  // Another strategy, whose module the entry brings, gets in only once it was checked as well
  expect(await byAlice(changeStrategy(at, laws, { signers: [A] }, other))).toBe('program:not_admitted')
  await admit(other)
  expect(await byAlice(changeStrategy(at, laws, { signers: [A] }, other))).toBe('accepted')
  const now = { thing: at.thing, program: other.id }, out = wayOut(other.law, now)
  expect(await byAlice(withdrawFromFund(out, laws, terms, { signers: [A] }, 0, 1n, A))).toBe('program:not_convicted')
  const two = checkers.slice(1, 3).map(c => c.signer), refuted = { laws, module: other.id, proof: other.verdict.proof, reason: 'status 1' }
  expect(await byAlice(convictLawModule(refuted, signLawRefutation(ref, two, refuted)))).toBe('accepted')
  expect(await byAlice(withdrawFromFund(now, laws, terms, { signers: [A] }, 0, 1n, A))).toBe('program:convicted')
  expect(await byAlice(withdrawFromFund(out, laws, terms, { signers: [A] }, 0, 200n, A))).toBe('accepted')
}, 120_000)

it('a member who may only write brings a program nobody has seen and starts a contract with it, which holds its own state and money', async () => {
  const strategy = provedFund('strategy'), { net, clock, b, all, coin, ref, bob, send } = await setup(ONE)
  const owner = keySigner(bob), B = owner.principalId, corn = asset(ref, B, { name: 'corn', supply: 'fixed' }), terms: FundTerms = { of: [coin.resourceId, corn.resourceId], owner: B }
  // The log's own programs are not for Bob to bind
  const { module, exportName, imports, builtins } = b.session.bindings()[0]!
  expect(await b.session.submitAuthority([{ relation: 'bind', domain: LEDGER_DOMAIN, topics: ['game'], module, exportName, imports, builtins, initialState: null }])).toMatchObject({ ok: false, code: 'AUTHORITY_UNAUTHORIZED' })
  await send(b, 40n)
  await net.settle()
  let n = 100
  /** Entered by Bob and final everywhere, with the same outcome. */
  const run = async (plan: IntentPlan) => {
    const t = signTransition({ ...ref, author: b.author }, { ...plan, once: { id: onceNo(++n) } }, [owner])
    const { factId } = await enter(b, t, { commandId: `bob ${n}`, authorTimeMs: ++clock.t, keys: [owner.publicKey] })
    await net.settle()
    expect(all.map(r => [r.status(factId), r.outcome(factId)])).toEqual(all.map(() => ['final', b.outcome(factId)]))
    return { outcome: b.outcome(factId), t }
  }
  const start = newFund(strategy.id, null, terms, B)
  expect((await run(start)).outcome).toBe('ask:unknown_program')
  const begun = await run({ ...start, programs: [strategy.bytes] }), at = beginning(begun.t)
  expect(begun.outcome).toBe('accepted')
  expect((await run(pay({ from: B, to: at.thing, resourceId: coin.resourceId, amount: 30n }))).outcome).toBe('accepted')
  expect((await run(withdrawFromFund(at, null, terms, { signers: [B] }, 0, 5n, B))).outcome).toBe('accepted')
  for (const r of all) expect([(await r.balances(at.thing)).get(toHex(coin.resourceId)), (await r.balances(B)).get(toHex(coin.resourceId))]).toEqual([25n, 15n])
}, 60_000)

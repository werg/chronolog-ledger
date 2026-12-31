import { compareBytes, contentRef, sha256, toHex, utf8 } from '@chronolog-ledger/core'
import { asset, keySigner, pay, type IntentPlan, type Signer } from '@chronolog-ledger/kit'
import { program } from '@chronolog-ledger/kit/testing'
import { LEDGER_DOMAIN, signLawClaim, signLawRefutation, type LedgerSession } from '@chronolog-ledger/runtime'
import { BFT, ONE, onceNo, openLog, setup } from '@chronolog-ledger/runtime/fixture'
import { beginning, enter, genesisOf, signed } from '@chronolog-ledger/runtime/testing'
import { expect, it } from 'vitest'
import { authorityLaw, dealWithFund, FundTerms, keepsLaw, letTrade, letTradeUnder, newFund, putIntoFund, stopStrategy, withdrawFromFund, type FundLaw } from './fund.js'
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
  expect(await comesTo(putIntoFund(at, terms, A, 0, 500n))).toBe('accepted')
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
  await run(putIntoFund(at, terms, B, 0, 30n))
  await run(letTrade(at, mine, S))
  await run(withdrawFromFund(at, terms, mine, 0, 5n, B))
  for (const r of all) expect([(await r.balances(at.at)).get(toHex(coin.resourceId)), (await r.balances(B)).get(toHex(coin.resourceId))]).toEqual([25n, 15n])
}, 60_000)

/** Minimal Wasm tester module exporting `(memory 1)`, `alloc(n) -> 16`, `call(p, len) -> (0<<32)|1`: returns `[1]` on begin (`len < 40`, empty answer) and `[0]` on trade deals (`len >= 40`), rejecting unproved trade answers. */
function rejectTradeTesterWasm(): Uint8Array {
  const sec = (id: number, body: number[]) => [id, body.length, ...body]
  const body = (code: number[]) => [code.length, ...code]
  const str = (s: string) => [s.length, ...[...s].map(c => c.charCodeAt(0))]
  return Uint8Array.from([
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    ...sec(1, [2, 0x60, 1, 0x7f, 1, 0x7f, 0x60, 2, 0x7f, 0x7f, 1, 0x7e]),
    ...sec(3, [2, 0, 1]),
    ...sec(5, [1, 0x00, 1]),
    ...sec(7, [3, ...str('memory'), 2, 0, ...str('alloc'), 0, 0, ...str('call'), 0, 1]),
    ...sec(10, [
      2,
      // alloc: return 16
      ...body([0, 0x41, 16, 0x0b]),
      // call(p, len): mem[0] = (len < 40 ? 1 : 0); return (0<<32)|1 = 1i64
      ...body([0, 0x41, 0, 0x20, 1, 0x41, 40, 0x49, 0x3a, 0, 0, 0x42, 1, 0x0b]),
    ]),
  ])
}

it('enforces Chronolog C5 authority laws on child topics and skips runtime tested laws at 0 fuel once proved', async () => {
  const { net, clock, a, b, all, alice, bob, ref, start } = await openLog(ONE)
  const owner = keySigner(alice), A = owner.principalId
  const ku = asset(ref, A, { name: 'ku', supply: 'fixed' }), corn = asset(ref, A, { name: 'corn', supply: 'fixed' })
  await start(genesisOf({ assets: [ku, corn], accounts: [ku, corn].map(x => ({ owner: A, resourceId: x.resourceId, amount: 1_000n })) }), undefined, {}, undefined, [fund.bytes])
  // Enroll bob as the authority law checker (L = 0)
  await a.setLawPolicy({ checkers: [bob.publicKeyHex], liars: 0 })
  await net.settle()

  let n = 200
  const run = async (plan: IntentPlan) => {
    clock.t++
    const entry = await signed(a, { ...plan, once: { id: onceNo(++n) } }, [owner])
    const { factId } = await enter(a, entry, { commandId: `c5-${n}`, keys: [owner.publicKey] })
    await net.settle()
    const [outcome, ...others] = all.map(r => r.outcome(factId))
    expect(all.map(r => r.status(factId))).toEqual(all.map(() => 'final'))
    expect(others).toEqual(others.map(() => outcome))
    return { outcome, entry }
  }
  const comesTo = async (plan: IntentPlan) => (await run(plan)).outcome

  const LAW_ID = strategy.law
  const terms: FundTerms = { of: [ku.resourceId, corn.resourceId], law: authorityLaw(LAW_ID), owner: A }, mine = { signers: [A] }
  const begun = await run(newFund(fund.id, terms, A)), at = beginning(begun.entry)
  expect(begun.outcome).toBe('accepted')
  expect(await comesTo(putIntoFund(at, terms, A, 0, 500n))).toBe('accepted')

  const testerBytes = rejectTradeTesterWasm(), testerId = contentRef(testerBytes)
  for (const bytes of [strategy.bytes, other.bytes, testerBytes]) await a.putContent(bytes)

  // Part 2 (C5 proved laws): unshown strategy is refused by Chronolog's runner with program:unshown
  expect(await comesTo(letTradeUnder(at, mine, S, { laws: [LAW_ID] }))).toBe('program:unshown')

  // Authority checker commits and shows (S, LAW_ID)
  const proofHex = toHex(strategy.proof), marksHex = toHex(strategy.marks), lawHex = toHex(LAW_ID), sHex = toHex(S)
  await b.commitLawCheck({ program: sHex, law: lawHex, proof: proofHex, marks: marksHex })
  await net.settle()
  const claim = signLawClaim(b.session.logId, bob, { law: lawHex, program: sHex, proof: proofHex, marks: marksHex, output: null })
  await b.showLaw({ program: sHex, law: lawHex, by: 'claims', from: proofHex, marks: marksHex, claims: [claim] })
  await net.settle()

  // Now S enters under C5 laws and trades across all replicas
  expect(await comesTo(letTradeUnder(at, mine, S, { laws: [LAW_ID] }))).toBe('accepted')
  expect(await comesTo(dealWithFund(at, terms, S, A, 1, 30n, 300n))).toBe('accepted')

  // Convicting (S, LAW_ID) automatically blocks S on its next deal via Chronolog's runner (program:unshown)
  const refutation = signLawRefutation(b.session.logId, [bob], { law: lawHex, program: sHex, proof: proofHex, reason: 'counterexample' })
  await b.convictLaw({ program: sHex, law: lawHex, proof: proofHex, reason: 'counterexample', refuters: refutation.refuters, signatures: refutation.signatures })
  await net.settle()
  expect(await comesTo(dealWithFund(at, terms, S, A, 1, 10n, 100n))).toBe('program:unshown')

  // Part 3 (C5 runtime-tested 'answer' laws): unproved strategy runs rejectTradeTester -> program:law_failed
  expect(await comesTo(letTradeUnder(at, mine, other.module, { tested: [{ law: LAW_ID, module: testerId }] }))).toBe('accepted')
  expect(await comesTo(dealWithFund(at, terms, other.module, A, 1, 10n, 1n, { testers: [testerId] }))).toBe('program:law_failed')

  // Once (other.module, LAW_ID) is shown, Chronolog skips rejectTradeTester at 0 fuel -> deal succeeds!
  const oHex = toHex(other.module), oProof = toHex(other.proof), oMarks = toHex(other.marks)
  await b.commitLawCheck({ program: oHex, law: lawHex, proof: oProof, marks: oMarks })
  await net.settle()
  const oClaim = signLawClaim(b.session.logId, bob, { law: lawHex, program: oHex, proof: oProof, marks: oMarks, output: null })
  await b.showLaw({ program: oHex, law: lawHex, by: 'claims', from: oProof, marks: oMarks, claims: [oClaim] })
  await net.settle()
  expect(await comesTo(dealWithFund(at, terms, other.module, A, 1, 10n, 1n))).toBe('accepted')
}, 120_000)

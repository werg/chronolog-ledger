import { describe, expect, it } from 'vitest'
import { sha256, toHex, utf8 } from '@chronolog-ledger/core'
import {
  buyerKey, canSettle, claimOf, computeJobId, computeJobs, ComputeExecutor, ComputeJob, computeMarket, ComputeMarket, drawnAt, effectiveBondBps, executorKey, garbled, isJudged, JobCount, jobKey, jobStage, kemKeyOf,
  MARKET_KEY, marketTerms, meetsExecutorPolicy, newComputeMarket, newJudges, PeerAt, PeerCount, peerKey, PEERS_KEY, reputationBps, saidHash, undelivered, USUAL_MARKET, whoReads,
  type ComputeAsk, type Showing,
} from './compute.js'
import type { Contract, IntentPlan } from './intent.js'
import { asAPrice } from './payouts.fixture.js'
import { recordResult, resultAt } from './results.js'
import { bill, billable, bondAgainst, bondRequired, missSplit } from './sums.js'
import { program, TestLedger, testSigner } from './testing.js'

const digest = (label: string): Uint8Array => sha256(utf8('compute test: ' + label))
const buyer = testSigner('buyer'), executor = testSigner('executor'), other = testSigner('other')
const peers = ['one', 'two', 'three'].map(n => testSigner('peer ' + n)), judges = ['one', 'two', 'three'].map(n => testSigner('judge ' + n))
const everyone = [buyer, executor, other, ...peers, ...judges]
const B = buyer.principalId, X = executor.principalId, O = other.principalId, J = judges.map(j => j.principalId)
const UNIT = 1_000_000_000n, KEM = new Uint8Array(1_184).fill(9), OUTPUT = digest('output')
const right = claimOf(digest('right'), UNIT), wrong = claimOf(digest('wrong'), UNIT)
const shows = (claim: Uint8Array): Showing => ({ claim, nonce: digest('nonce') })
const ACCEPTED = 'accepted'

/** A market with an executor and so many who check. Its times and sums are those of `crates/contracts/compute/src/tests.rs`. */
function market(checking = 0, { bond = 10_000n, each = 1_000n, ...more }: Partial<ComputeMarket> & { readonly bond?: bigint; readonly each?: bigint } = {}) {
  const usd = new TestLedger(everyone).asset(buyer, 'usd')
  const l = new TestLedger([...everyone], { assets: [usd], accounts: everyone.map(s => ({ owner: s.principalId, resourceId: usd.resourceId, amount: 100_000n })) })
  const [account] = l.apply({ asks: [newJudges(program('account').id, J)] }), checkers: Contract = { at: account!, program: program('account').id }
  const terms = marketTerms({
    asset: usd.resourceId, checkers: checkers.at, judgeFee: 200n, takeMs: 10n, tossMs: 15n, openMs: 20n, showMs: 30n, windowMs: 40n, verdictMs: 50n, maxSlashes: 2n, ...more,
  })
  const [made] = l.apply(newComputeMarket(program('compute').id, terms)), at: Contract = { at: made!, program: program('compute').id }, m = computeMarket(at, terms)
  const offer = (who: Uint8Array, deposit: bigint, checks: boolean) => m.offer(who, { kemKey: KEM, deposit, longestMs: 1_000n, leastPrice: 1n, checks })
  l.apply(offer(X, bond, false))
  for (const p of peers.slice(0, checking)) l.apply(offer(p.principalId, each, true))

  const said = (key: Uint8Array) => l.state.said(at.at, key)
  const exec = (who = X) => ComputeExecutor.decode(said(executorKey(who))!)
  const job = (id: Uint8Array) => { const row = said(jobKey(id)); return row && ComputeJob.decode(row) }
  const coin = (id: Uint8Array) => sha256(id)
  const asking = (o: Partial<ComputeAsk> = {}): { readonly id: Uint8Array; readonly plan: IntentPlan } => {
    const count = said(buyerKey(B)), number = count ? JobCount.decode(count) : 0n, id = computeJobId(at.at, B, number)
    return { id, plan: m.ask({
      buyer: B, number, request: digest('request'), work: digest('work'), executor: X, maxUnits: UNIT, price: 100n, deadlineMs: l.now + 1_000n, lateMs: 500n, lateBps: 1_000n, chanceBps: 10_000n, coin: coin(id),
      sealed: true, peers: 0n, ...o,
    } as ComputeAsk) }
  }
  const ask = (o: Partial<ComputeAsk> = {}) => { const { id, plan } = asking(o); l.apply(plan); return id }
  const claim = (id: Uint8Array, c = right) => l.apply(m.claim(id, X, shows(c), OUTPUT))
  const show = (id: Uint8Array, c = right) => l.apply(m.show(id, X, shows(c), { output: OUTPUT }))
  /** Claimed, drawn, opened, reported and shown by all. `delivered`: what the peers say of the output. */
  const heard = (c: Uint8Array, says: readonly Uint8Array[], delivered = true) => {
    const id = ask({ peers: BigInt(says.length) })
    claim(id, c)
    l.apply(m.toss(id, coin(id)))
    l.apply(m.open(id, X, digest('opening')))
    const who = job(id)!.drawn.map(p => p.who)
    expect(who).toHaveLength(says.length)
    for (const [i, p] of who.entries()) l.apply(m.report(id, p, shows(says[i]!)))
    show(id, c)
    for (const [i, p] of who.entries()) l.apply(m.show(id, p, shows(says[i]!), { delivered }))
    return { id, who }
  }
  const shown = (c = right) => { const id = ask(); claim(id, c); show(id, c); return id }
  const note = (id: Uint8Array, what: Uint8Array) => l.apply(recordResult(checkers, { signers: [J[0]!, J[1]!] }, id, what))
  const settle = (id: Uint8Array) => m.settle(id, job(id)!)
  /** What a plan pays to whom, by name. */
  const names = new Map([['buyer', B], ['executor', X], ['other', O], ['judges', checkers.at], ...peers.map((p, i) => [`peer ${i}`, p.principalId] as const)])
  const paid = (plan: IntentPlan): Record<string, bigint> => {
    const before = [...names].map(([name, who]) => [name, l.balance(who, usd)] as const)
    l.apply(plan)
    return Object.fromEntries(before.map(([name, had]) => [name, l.balance(names.get(name)!, usd) - had] as const).filter(([, n]) => n !== 0n))
  }
  const nameOf = (who: Uint8Array) => [...names].find(([, x]) => toHex(x) === toHex(who))![0]
  const noted = (id: Uint8Array) => { const p = resultAt(checkers, id); return l.state.said(p.at, p.key) !== null }
  /** The kit says when a job can be settled just where the contract takes it. */
  const agreed = (id: Uint8Array) => {
    const can = canSettle(job(id)!, terms, l.now, noted(id)), code = l.outcome(settle(id))
    expect([can, code]).toEqual(can ? [true, ACCEPTED] : [false, 'no:8'])
    return can
  }
  return { l, usd, at, m, terms, checkers, offer, said, exec, job, coin, asking, ask, claim, show, heard, shown, note, settle, paid, nameOf, agreed }
}

describe('a market for computation', () => {
  it('keeps what executors offer, and who of them checks in a list without gaps', () => {
    const { l, usd, at, m, terms, said, exec, offer, paid } = market(3)
    expect(ComputeMarket.decode(said(MARKET_KEY)!)).toEqual(terms)
    expect(exec()).toEqual({ bond: 10_000n, locked: 0n, slot: null, drawn: 0n, longestMs: 1_000n, leastPrice: 1n, sinceMs: 1_000n, completed: 0n, checked: 0n, late: 0n, missed: 0n, slashes: 0n })
    expect(said(kemKeyOf(X))).toEqual(KEM)
    const list = () => Array.from({ length: Number(PeerCount.decode(said(PEERS_KEY)!)) }, (_, i) => toHex(PeerAt.decode(said(peerKey(BigInt(i)))!)))
    const P = peers.map(p => p.principalId)
    expect(list()).toEqual(P.map(toHex))
    l.apply(offer(P[0]!, 0n, false))
    expect(list()).toEqual([P[2]!, P[1]!].map(toHex))
    expect(l.outcome(m.withdraw(X, 10_001n))).toBe('no:6')
    expect(paid(m.withdraw(X, 4_000n))).toEqual({ executor: 4_000n })
    expect([exec().bond, l.balance(at.at, usd)]).toEqual([6_000n, 9_000n])
    // A judge publishes a key, and takes no jobs
    l.apply(m.offer(J[0]!, { kemKey: KEM, deposit: 0n, longestMs: 0n, leastPrice: 0n, checks: false }))
    expect(l.signersOf(m.offer(J[0]!, { kemKey: KEM, deposit: 0n, longestMs: 0n, leastPrice: 0n, checks: false }))).toContain(toHex(J[0]!))
  })

  it('takes an ask with its money, and no sealed one that leaves open who may read it', () => {
    const { l, usd, at, asking, ask, job, exec, m, paid, terms } = market(2, { bond: 1_000n })
    const before = l.balance(at.at, usd), id = ask({ peers: 2n })
    // The escrow, and two checks at what the job can cost at most
    expect(l.balance(at.at, usd) - before).toBe(300n)
    expect(job(id)).toMatchObject({ buyer: B, executor: X, phase: 'open', escrow: 100n, checkPay: 100n, locked: 800n, sealed: true, opened: false, wait: 0, deadlineMs: 2_000n })
    expect([...computeJobs(new Map([[toHex(jobKey(id)), ComputeJob.encode(job(id)!)]])).keys()]).toEqual([toHex(id)])
    expect([exec().locked, m.bondFor(100n, exec()), m.checkPay(UNIT, 100n), m.stakeFor(job(id)!)]).toEqual([800n, 800n, 100n, 300n])
    expect(() => asking({ sealed: true, peers: undefined } as unknown as Partial<ComputeAsk>)).toThrow('say how many more may read')
    expect(() => asking({ escrow: 99n })).toThrow('less than what the job can cost')
    expect(l.outcome(asking().plan)).toBe('no:6')
    expect(l.outcome(asking({ deadlineMs: l.now + 1_001n }).plan)).toBe('no:11')
    expect(l.outcome(asking({ number: 7n }).plan)).toBe('no:12')
    // Refused in time, all goes back
    expect(paid(m.refuse(id, job(id)!, X, 'busy'))).toEqual({ buyer: 300n })
    expect([job(id), exec().locked]).toEqual([null, 0n])
    const late = ask()
    l.now += terms.takeMs
    expect(l.outcome(m.refuse(late, job(late)!, X, 'busy'))).toBe('no:9')
  })

  it('pays for a claim that nobody objects to, and less for a late one', () => {
    const { l, usd, shown, agreed, settle, paid, ask, claim, show, exec, terms } = market()
    const id = shown()
    l.now += terms.windowMs - 1n
    expect(agreed(id)).toBe(false)
    l.now += 1n
    expect(agreed(id)).toBe(true)
    // What the executor earns is a price of nothing else
    expect(asAPrice(l, settle(id), executor, usd.resourceId)).toEqual([ACCEPTED, 'deal:underpaid'])
    expect(paid(settle(id))).toEqual({ executor: 100n })
    expect(exec()).toMatchObject({ completed: 1n, checked: 0n, late: 0n, locked: 0n })
    const late = ask()
    l.now += 501n
    claim(late)
    show(late)
    l.now += terms.windowMs
    expect(paid(settle(late))).toEqual({ executor: 90n, buyer: 10n })
    expect(reputationBps(exec())).toBe(5_000n)
  })

  it('draws as the kit says, and a coin that is kept back costs the pay for the check', () => {
    const { l, m, ask, claim, job, coin, show, settle, paid, terms, agreed } = market(3, { each: 10_000n })
    for (let i = 0; i < 6; i++) {
      const id = ask({ peers: 1n, chanceBps: 5_000n })
      claim(id)
      const place = drawnAt(id, coin(id), job(id)!.said!, 5_000n, 3n)
      expect(l.outcome(m.toss(id, digest('another coin')))).toBe('no:2')
      l.apply(m.toss(id, coin(id)))
      expect(job(id)!.drawn.map(p => toHex(p.who))).toEqual(place === null ? [] : [toHex(peers[Number(place)]!.principalId)])
    }
    const id = ask({ peers: 1n })
    claim(id)
    expect(l.outcome(m.show(id, X, shows(right), { output: OUTPUT }))).toBe('no:8')
    l.now += terms.tossMs
    expect([jobStage(job(id)!, terms, l.now).phase, l.outcome(m.toss(id, coin(id)))]).toEqual(['ready', 'no:9'])
    show(id)
    l.now += terms.windowMs
    expect(agreed(id)).toBe(true)
    expect(paid(settle(id))).toEqual({ executor: 200n })
  })

  it('settles at once where all who were drawn found the same', () => {
    const { heard, agreed, settle, paid, exec, nameOf } = market(2), { id, who } = heard(right, [right, right])
    expect(agreed(id)).toBe(true)
    expect(paid(settle(id))).toEqual({ executor: 100n, [nameOf(who[0]!)]: 100n, [nameOf(who[1]!)]: 100n })
    expect(exec()).toMatchObject({ completed: 1n, checked: 1n })
    expect(who.map(p => exec(p).locked)).toEqual([0n, 0n])
  })

  it('takes the bond of who made something up, and pays judges and finder from it', () => {
    const { l, usd, heard, job, terms, agreed, settle, paid, note, exec, nameOf, ask, m, asking } = market(2), { id, who } = heard(wrong, [right, wrong])
    expect([isJudged(job(id)!, terms, l.now), agreed(id)]).toEqual([true, false])
    note(id, right)
    expect(agreed(id)).toBe(true)
    // Nobody can leave the judges' word out
    const plan = settle(id)
    expect(l.outcome({ ...plan, asks: plan.asks!.map(a => ({ ...a, reads: [] })) })).toBe('no:1')
    expect(paid(plan)).toEqual({ judges: 400n, [nameOf(who[0]!)]: 250n, buyer: 750n })
    expect(exec()).toMatchObject({ bond: 9_200n, locked: 0n, slashes: 1n, completed: 0n })
    expect(exec(who[1]!).bond).toBe(700n)
    expect([reputationBps(exec()), effectiveBondBps(terms.bondBps, exec())]).toEqual([2_500n, 85_000n])
    expect([meetsExecutorPolicy(exec(), l.now, { maxSlashes: 1n }), meetsExecutorPolicy(exec(), l.now, { maxSlashes: 0n })]).toEqual([true, false])
    // The next bond is larger, and after the second one nobody gives them a job
    const next = ask()
    expect(job(next)!.locked).toBe(850n)
    l.apply(m.claim(next, X, shows(wrong), OUTPUT))
    l.now += terms.showMs
    expect(paid(settle(next))).toEqual({ buyer: 950n })
    expect(l.outcome(asking().plan)).toBe('no:5')
    expect(l.balance(B, usd) > 100_000n).toBe(true)
  })

  it('pays an honest executor from the stake of a peer who lied', () => {
    const { heard, note, settle, paid, exec } = market(1), { id } = heard(right, [wrong])
    note(id, right)
    expect(paid(settle(id))).toEqual({ judges: 200n, executor: 200n, buyer: 100n })
    expect(exec(peers[0]!.principalId).bond).toBe(700n)
  })

  it('takes a right claim without its output for a wrong one, and a bad opening for nobody\'s word', () => {
    const a = market(1), gone = a.heard(right, [right], false)
    a.note(gone.id, undelivered())
    expect(a.paid(a.settle(gone.id))).toEqual({ judges: 200n, 'peer 0': 250n, buyer: 550n })
    const b = market(1), shut = b.heard(right, [garbled()], false)
    b.note(shut.id, right)
    expect(b.paid(b.settle(shut.id))).toEqual({ judges: 100n, executor: 100n })
    expect(b.exec(peers[0]!.principalId)).toMatchObject({ bond: 1_000n, locked: 0n })
    // Nobody may claim either
    const id = b.ask()
    b.claim(id, undelivered())
    expect(b.l.outcome(b.m.show(id, X, shows(undelivered()), { output: OUTPUT }))).toBe('no:2')
  })

  it('pays nobody from the escrow where the judges say nothing', () => {
    const { l, heard, agreed, terms, settle, paid, exec } = market(1), { id } = heard(right, [wrong])
    l.now += terms.verdictMs - 1n
    expect(agreed(id)).toBe(false)
    l.now += 1n
    expect(paid(settle(id))).toEqual({ buyer: 100n, 'peer 0': 100n })
    expect(exec()).toMatchObject({ bond: 10_000n, locked: 0n, slashes: 0n })
  })

  it('lets others challenge a claim, for a bond', () => {
    const { l, m, shown, job, note, settle, paid, terms } = market()
    const found = shown(wrong)
    expect(l.outcome(m.challenge(found, job(found)!, X))).toBe('no:3')
    expect(paid(m.challenge(found, job(found)!, O))).toEqual({ other: -200n })
    note(found, right)
    expect(paid(settle(found))).toEqual({ judges: 200n, other: 350n, buyer: 550n })
    const fine = shown()
    l.apply(m.challenge(fine, job(fine)!, O))
    note(fine, right)
    expect(paid(settle(fine))).toEqual({ judges: 200n, executor: 100n })
    // A buyer gains nothing by a challenge that nobody answers
    const silent = shown()
    l.apply(m.challenge(silent, job(silent)!, B))
    l.now += terms.verdictMs
    expect(paid(settle(silent))).toEqual({ buyer: 100n, executor: 200n })
  })

  it('lets a buyer ask once more for an output, and waits for judges where they want them', () => {
    const { l, m, shown, show, job, terms, settle, paid, exec, ask, claim, note, agreed } = market()
    const answered = shown()
    l.apply(m.missing(answered, B))
    show(answered)
    expect([job(answered)!.phase, l.outcome(m.missing(answered, B))]).toEqual(['shown', 'no:7'])
    l.now += terms.windowMs
    expect(paid(settle(answered))).toEqual({ executor: 100n })
    const judged = ask({ judged: true })
    claim(judged)
    show(judged)
    expect([isJudged(job(judged)!, terms, l.now), agreed(judged)]).toEqual([true, false])
    note(judged, right)
    expect(paid(settle(judged))).toEqual({ executor: 100n })
    const gone = shown()
    l.apply(m.missing(gone, B))
    l.now += terms.showMs
    expect(paid(settle(gone))).toEqual({ buyer: 900n })
    expect(exec().slashes).toBe(1n)
  })

  it('gives a buyer whose executor never came the escrow and a part of the bond', () => {
    const { l, ask, settle, paid, exec, terms } = market(1), id = ask({ peers: 1n }), { buyer: back, freed } = missSplit(800n, 100n, terms.missBps)
    l.now += 1_000n
    // And the pay for a check that nobody was drawn for
    expect(paid(settle(id))).toEqual({ buyer: back + 100n })
    expect(exec()).toMatchObject({ bond: 10_000n - 800n + freed, missed: 1n, locked: 0n })
  })
})

describe('what people are told', () => {
  it('says who reads a job, before it is sealed', () => {
    expect(whoReads({ peers: 2n, chanceBps: 1_000n, listed: 41n, apart: 1n, judges: 3 }))
      .toBe("The executor reads this. With chance 10 %, 2 more out of 40, whom you don't choose, read it too. In a dispute the 3 judges do.")
    expect(whoReads({ peers: 3n, chanceBps: 250n, listed: 1n, judges: 1 }))
      .toBe("The executor reads this. With chance 2.5 %, 1 more out of 1, whom you don't choose, reads it too. In a dispute the judge does.")
    expect(whoReads({ peers: 1n, chanceBps: 5n, listed: 9n, judges: 3 })).toContain('With chance 0.05 %,')
    for (const none of [{ peers: 0n, chanceBps: 1_000n, listed: 9n }, { peers: 2n, chanceBps: 0n, listed: 9n }, { peers: 2n, chanceBps: 1_000n, listed: 1n, apart: 1n }]) {
      expect(whoReads({ ...none, judges: 3 })).toBe('The executor reads this. Nobody is drawn to check it. In a dispute the 3 judges do.')
    }
  })
  it('reckons as the contract does', () => {
    expect([bill(UNIT + 1n, 100n, 200n), bill(0n, 500n, 1_000n), bill(1n, 1n, 10n)]).toEqual([{ pay: 101n, rest: 99n }, { pay: 0n, rest: 1_000n }, { pay: 1n, rest: 9n }])
    expect([billable(UNIT, UNIT, 500n, 499n), billable(UNIT + 1n, UNIT, 10n, 100n), billable(UNIT, UNIT, 500n, 500n)]).toEqual([false, false, true])
    expect([missSplit(800n, 100n, 1_000n), missSplit(800n, 100n, 99_999n)]).toEqual([{ buyer: 180n, freed: 720n }, { buyer: 900n, freed: 0n }])
    // A wrong answer worth 5,000 that is found out in 7.2 of 100 cases
    expect(bondAgainst(5_000n, 720n)).toBe(69_445n)
    expect(bondRequired(100n, USUAL_MARKET.bondBps)).toBe(800n)
  })
  it('makes the hashes of both sides different for an executor and a peer', () => {
    const id = digest('a job')
    expect(toHex(saidHash(id, X, right, OUTPUT, digest('n')))).not.toBe(toHex(saidHash(id, X, right, null, digest('n'))))
  })
})

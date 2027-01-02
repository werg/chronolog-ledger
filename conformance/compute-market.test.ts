import { describe, expect, it } from 'vitest'
import { decodeBalance, equalBytes, sha256, toHex, utf8, type Bytes32 } from '@chronolog-ledger/core'
import {
  billable, bill, canSettle, claimOf, computeJobId, ComputeExecutor, ComputeJob, computeMarket, ComputeMarket, drawnAt, effectiveBondBps, executorKey, garbled, group, isJudged, jobKey, jobStage, marketTerms, missSplit, newAccount, newContract,
  PeerAt, PeerCount, peerKey, PEERS_KEY, recordResult, resultAt, rules, undelivered,
  type Contract, type IntentPlan, type Showing,
} from '@chronolog-ledger/kit'
import { program } from '@chronolog-ledger/kit/testing'
import { balanceKey } from '@chronolog-ledger/ledger-program/world'
import { alice, bob, carol, coin, dave, has, leanRows, named, random, Scenario, times, type Random } from './ledger-fixtures.js'
import { inRunner } from './runner.js'
import { turn } from './turn.js'

/**
 * Random jobs in a market for computation (Spec 23): the contract in the runner of a replica, in the rules built for this machine and, for all but its own part, in Lean. Beside them
 * stand the functions of the kit, which apps reckon with: where a job is, when it can be settled, who is drawn and what it costs. They say beforehand what the contract then does.
 */
const [A, X, C, D] = [alice, bob, carol, dave].map(s => s.principalId) as [Uint8Array, Uint8Array, Uint8Array, Uint8Array]
const digest = (label: string): Uint8Array => sha256(utf8('compute market: ' + label))
const UNIT = 1_000_000_000n, KEM = new Uint8Array(1_184).fill(7), OUTPUT = digest('output'), OPENING = digest('opening')
const ACCEPTED = 'accepted', no = (n: number) => `no:${n}@4`

class Market {
  readonly s: Scenario
  readonly terms: ComputeMarket
  readonly at: Contract
  readonly checkers: Contract
  readonly m: ReturnType<typeof computeMarket>
  readonly #usd = coin(alice, 'usd')
  /** What came of the jobs, so that a suite sees that it met all ends. */
  readonly ends = new Set<string>()
  #number = 0n

  constructor(readonly name: string, readonly r: Random) {
    const s = this.s = new Scenario(name, { assets: [this.#usd], accounts: [alice, bob, carol, dave].map(p => has(p, this.#usd, 1_000_000n)) })
    const judges = newAccount(program('account').id, rules(group(1, D)), { salt: digest(name + ' judges') })
    s.run('judges', { asks: [judges] })
    this.checkers = { at: judges.at, program: judges.program }
    this.terms = marketTerms({
      asset: this.#usd.resourceId, checkers: judges.at, judgeFee: BigInt(r.pick([0, 7, 200])), takeMs: 10n, tossMs: 15n, openMs: 20n, showMs: 30n, windowMs: 40n, verdictMs: 50n, maxSlashes: 4n,
      bondBps: r.pick([15_000n, 80_000n]), missBps: r.pick([0n, 1_000n, 3_333n, 10_000n]), finderBps: r.pick([0n, 2_500n, 10_000n]), checkPayBps: r.pick([5_000n, 10_000n, 12_345n]),
    })
    const made = newContract(program('compute').id, ComputeMarket.encode(this.terms), digest(name + ' market'))
    s.run('market', { asks: [made] })
    this.at = { at: made.at, program: made.program }
    this.m = computeMarket(this.at, this.terms)
    for (const [who, deposit, checks] of [[X, 40_000n, r.chance(0.5)], [C, 4_000n, true], [D, 1_500n, true]] as const) {
      s.run('offer', this.m.offer(who, { kemKey: KEM, deposit, longestMs: 1_000n, leastPrice: 1n, checks }))
    }
  }
  said(key: Uint8Array) { return this.s.said(this.at.at, key) }
  exec(who: Uint8Array) { return ComputeExecutor.decode(this.said(executorKey(who))!) }
  job(id: Uint8Array) { const row = this.said(jobKey(id)); return row && ComputeJob.decode(row) }
  has(who: Uint8Array): bigint { const row = this.s.row(balanceKey(who, this.#usd.resourceId)); return row ? decodeBalance(row) : 0n }
  noted(id: Uint8Array) { const { at, key } = resultAt(this.checkers, id); return this.s.said(at, key) !== null }
  /** Runs a plan and gives what came of it. What lies in the market is what it owes: the bonds, and what was put in for the jobs that are open. */
  try(name: string, plan: IntentPlan, open: readonly Uint8Array[]): string {
    this.s.run(name, plan, null)
    const bonds = [X, C, D].reduce((sum, who) => sum + this.exec(who).bond, 0n)
    const jobs = open.reduce((sum, id) => { const j = this.job(id); return sum + (j ? j.escrow + j.checkPay * j.peers + (j.challenge?.bond ?? 0n) : 0n) }, 0n)
    expect(this.has(this.at.at), `${this.name}: ${name}`).toBe(bonds + jobs)
    return this.s.last!.code
  }

  /** Who is drawn by the kit's `drawnAt`: from that place on everybody who can be, and has enough free. */
  #drawn(id: Uint8Array, job: ComputeJob): Uint8Array[] {
    const listed = PeerCount.decode(this.said(PEERS_KEY) ?? PeerCount.encode(0n)), place = drawnAt(id, this.coin(id), job.said!, job.chanceBps, listed)
    if (place === null) return []
    return times(Number(listed), i => PeerAt.decode(this.said(peerKey((place + BigInt(i)) % listed))!)).filter(who => {
      const { bond, locked, slashes } = this.exec(who)
      return !equalBytes(who, job.buyer) && !equalBytes(who, job.executor) && bond - locked >= this.m.stakeFor(job) && slashes < this.terms.maxSlashes
    }).slice(0, Number(job.peers))
  }
  coin(id: Uint8Array): Bytes32 { return sha256(id) }

  /** One job from its ask to its end, with whatever people do and leave. */
  play(i: number): void {
    const { r, s, m, terms } = this, price = BigInt(1 + r.below(300)), maxUnits = UNIT * BigInt(1 + r.below(3)) + BigInt(r.below(1_000)), most = bill(maxUnits, price, 0n).pay
    const escrow = most + BigInt(r.pick([0, 0, 17])), peers = BigInt(r.below(3)), id = computeJobId(this.at.at, A, this.#number), known = this.exec(X), asked = s.now, sealed = r.chance(0.5)
    const had = this.has(A), lateBps = r.pick([0n, 1_000n])
    const code = this.try(`ask ${i}`, m.ask({
      buyer: A, number: this.#number, request: digest('request ' + i), work: digest('work ' + i), executor: X, maxUnits, price, escrow, deadlineMs: s.now + 100n, lateMs: 5n, lateBps, chanceBps: r.pick([0n, 5_000n, 10_000n, 10_000n]),
      coin: this.coin(id), judged: r.chance(0.15), sealed, peers,
    }), [id])
    const need = m.bondFor(escrow, known)
    expect(code).toBe(known.slashes >= terms.maxSlashes ? no(5) : need > known.bond - known.locked ? no(6) : ACCEPTED)
    if (code !== ACCEPTED) { this.ends.add(code); return }
    this.#number++
    const put = this.job(id)!
    expect([put.locked, put.checkPay, had - this.has(A), put.opened]).toEqual([need, m.checkPay(maxUnits, price), escrow + put.checkPay * peers, !sealed])
    expect(effectiveBondBps(terms.bondBps, known)).toBe(terms.bondBps + known.slashes * 5_000n)

    const right = claimOf(digest('result ' + i), maxUnits - BigInt(r.below(500))), wrong = claimOf(digest('made up ' + i), UNIT)
    const says = r.pick([right, right, wrong]), nonce = digest('nonce ' + i), mine: Showing = { claim: says, nonce }
    const theirs = new Map([C, D].map(who => [toHex(who), { claim: r.pick([right, right, right, wrong, garbled()]), nonce }]))
    // At one stage perhaps nobody does anything any more, and time alone ends it
    const left = r.pick([null, null, null, 'open', 'drawn', 'ready', 'seen', 'heard'])
    for (let steps = 0; ; steps++) {
      if (steps > 60) throw new Error('a job without an end')
      const job = this.job(id)!, { phase, sinceMs } = jobStage(job, terms, s.now), noted = this.noted(id)
      expect(sinceMs <= s.now).toBe(true)
      // What the kit says of its end, and what the contract does
      const can = canSettle(job, terms, s.now, noted), judged = isJudged(job, terms, s.now), before = [A, X, C, D, this.checkers.at].map(who => this.has(who)), at = this.exec(X)
      const came = this.try('settle', m.settle(id, job), [id])
      expect([phase, came]).toEqual([phase, can ? ACCEPTED : no(8)])
      if (can) { this.#ended(job, { phase, judged, noted, asked, before, at }); return }
      if (phase === left || r.chance(0.05)) { s.now += BigInt(r.pick([1, 12, 35])); continue }
      switch (phase) {
        case 'open':
          if (r.chance(0.1)) {
            const inTime = s.now < job.askedMs + terms.takeMs
            expect(this.try('refuse', m.refuse(id, job, X, 'busy'), [id])).toBe(inTime ? ACCEPTED : no(9))
            if (inTime) { this.ends.add('refused'); expect([this.has(A), this.exec(X).locked]).toEqual([had, known.locked]); return }
          }
          expect(this.try('claim', m.claim(id, X, mine, OUTPUT), [id])).toBe(ACCEPTED)
          break
        case 'claimed': {
          const who = this.#drawn(id, job)
          expect(this.try('toss', m.toss(id, this.coin(id)), [id])).toBe(ACCEPTED)
          expect(this.job(id)!.drawn.map(p => toHex(p.who))).toEqual(who.map(toHex))
          break
        }
        case 'drawn': {
          if (!job.opened) { expect(this.try('open', m.open(id, X, OPENING), [id])).toBe(ACCEPTED); break }
          const next = job.drawn.find(p => !p.said)!
          expect(this.try('report', m.report(id, next.who, theirs.get(toHex(next.who))!), [id])).toBe(ACCEPTED)
          break
        }
        case 'ready': case 'asked':
          expect(billable(maxUnits, maxUnits, price, escrow)).toBe(true)
          expect(this.try('show', m.show(id, X, mine, { output: OUTPUT }), [id])).toBe(ACCEPTED)
          break
        case 'seen': {
          const next = job.drawn.find(p => p.said && !p.shown)!, showing = theirs.get(toHex(next.who))!
          expect(this.try('tell', m.show(id, next.who, showing, { delivered: !equalBytes(showing.claim, garbled()) && r.chance(0.85) }), [id])).toBe(ACCEPTED)
          break
        }
        case 'shown':
          if (r.chance(0.25)) expect(this.try('challenge', m.challenge(id, job, r.pick([A, C])), [id])).toBe(ACCEPTED)
          else if (r.chance(0.3)) expect(this.try('missing', m.missing(id, A), [id])).toBe(job.missing ? no(7) : ACCEPTED)
          else s.now += 40n
          break
        case 'heard':
          if (r.chance(0.2)) s.now += terms.verdictMs
          else s.run('judges record', recordResult(this.checkers, { signers: [D] }, id, r.pick([right, right, undelivered()])))
          break
        default: throw new Error(`nothing ends a job that is ${phase}`)
      }
      if (r.chance(0.2)) s.now += BigInt(r.below(12))
    }
  }

  /** What the kit can say of an end by itself: who has the escrow and the bond where no judge spoke, and what it counts for the executor. */
  #ended(job: ComputeJob, { phase, judged, noted, asked, before, at }: { readonly phase: string; readonly judged: boolean; readonly noted: boolean; readonly asked: bigint; readonly before: readonly bigint[]; readonly at: ComputeExecutor }): void {
    const after = [A, X, C, D, this.checkers.at].map(who => this.has(who)), got = after.map((n, i) => n - before[i]!), now = this.exec(X), checks = job.checkPay * job.peers, { terms } = this
    const lost = at.bond - now.bond, counted = { completed: now.completed - at.completed, missed: now.missed - at.missed, slashes: now.slashes - at.slashes, late: now.late - at.late }
    const none = { completed: 0n, missed: 0n, slashes: 0n, late: 0n }, paidOut = got.reduce((sum, n) => sum + n, 0n)
    expect(now.locked).toBe(at.locked - job.locked)
    // Nobody who was drawn is bound any longer, and what was paid out is what lay there for the job and what bonds were lost
    for (const { who } of job.drawn) expect([this.exec(who).drawn, this.exec(who).locked]).toEqual([0n, equalBytes(who, X) ? now.locked : 0n])
    expect(paidOut >= job.escrow + checks + (job.challenge?.bond ?? 0n) + lost).toBe(true)
    this.ends.add(judged ? noted ? counted.slashes ? 'refuted' : 'upheld' : 'silent' : phase)
    if (phase === 'late') {
      const { buyer, freed } = missSplit(job.locked, job.escrow, terms.missBps)
      expect([got[0], lost, counted]).toEqual([buyer + checks, job.locked - freed, { ...none, missed: 1n }])
      return
    }
    if (phase === 'closed' || phase === 'unshown') {
      expect([got[1], lost, counted]).toEqual([0n, job.locked, { ...none, slashes: 1n }])
      return
    }
    if (judged && !noted) {
      expect([got[1], lost, counted]).toEqual([job.challenge?.bond ?? 0n, 0n, none])
      return
    }
    if (judged) { expect(lost).toBe(counted.slashes ? job.locked : 0n); return }
    // It stands: the executor has its bill, less where it was late, and the pay for checks that the buyer never tossed for
    const units = new DataView(job.shown!.buffer, job.shown!.byteOffset).getBigUint64(32), { pay } = bill(units, job.price, job.escrow), late = job.claimedMs - asked > job.lateMs
    const kept = job.peers > 0n && !job.tossed ? checks : 0n
    expect([got[1], lost, counted]).toEqual([pay - (late ? pay * job.lateBps / 10_000n : 0n) + kept, 0n, { ...none, completed: 1n, late: late ? 1n : 0n }])
  }
}

const ENDS = new Set<string>(), JOBS = 9
describe('a market for computation (in the runner of a replica, natively and in Lean)', () => {
  it.each(times(8, i => i + 1))('does with random jobs what the kit says, %i', async seed => {
    const market = new Market('compute market ' + seed, random(seed))
    for (let i = 0; i < JOBS; i++) { market.play(i); await turn() }
    for (const end of market.ends) ENDS.add(end)
    const { s } = market, [lean] = leanRows([s])
    await turn()
    // The steps have no expected outcome of their own: the first two engines have to agree
    const ran = inRunner(s)
    expect(named(s, lean!.map(({ code }) => ({ code: code.split('@')[0] })))).toEqual(named(s, ran.map(({ came }) => ({ code: came.code }))))
  })
  it('met every end that a job can have', () => {
    expect([...ENDS].sort()).toEqual(expect.arrayContaining(['heard', 'late', 'refuted', 'silent', 'stood', 'unshown', 'upheld']))
  })
})

import { beforeAll, describe, expect, it } from 'vitest'
import { preloadStateTree } from '@chronolog/peer-session'
import { Tree } from '@chronolog/peer-session/testing'
import { actHash, due, leafOf, noAct } from '@chronolog/derivations/standing'
import { codec, concatBytes, decodeBalance, equalBytes, prefixedHash, sha256, toHex, utf8, type Of } from '@chronolog-ledger/core'
import { group, newAccount, newContract, recordResult, resultAt, rules, type Asking, type Contract, type IntentPlan } from '@chronolog-ledger/kit'
import { program } from '@chronolog-ledger/kit/testing'
import { balanceKey } from '@chronolog-ledger/ledger-program/world'
import { alice, bob, carol, coin, dave, has, leanRows, named, random, Scenario, times, type Random } from './ledger-fixtures.js'
import { inRunner } from './runner.js'
import { turn } from './turn.js'

/**
 * Random standing tasks (Spec 32): the contract `tasks` in the runner of a replica, in the rules built for this machine and, for all but its own part, in Lean. The leaves, acts and times are made by
 * Chronolog's own package, and the beats by its state tree, so that the contract reads just what an executor writes. What everybody gets is worked out here once more.
 */
const { amount, choice, id, list, nullable, raw, record, u64 } = codec
const Terms = record({
  asset: id, checkers: id, beatMs: u64, keep: u64, billMs: u64, windowMs: u64, answerMs: u64, verdictMs: u64, bondBps: u64, finderBps: u64, challengeBondBps: u64, judgeFee: amount, questionFee: amount, maxSlashes: u64,
})
type Terms = Of<typeof Terms>
const Opening = record({ salt: id, fresh: id, result: id, units: u64, output: id, act: id })
type Opening = Of<typeof Opening>
const Wish = choice({
  offer: { executor: id, kemKey: raw, deposit: amount, leastPrice: amount, leastEach: amount },
  begin: {
    owner: id, task: id, seats: list(id), price: amount, perSlot: amount, maxUnits: u64, firstMs: u64, everyMs: u64, untilMs: u64, graceMs: u64, escrow: amount, aside: amount,
    mayPay: nullable(record({ to: list(id), total: amount, each: amount, periodMs: u64, lateMs: u64, waitMs: u64 })),
  },
  take: { dealId: id, executor: id },
  finish: { dealId: id },
  beat: { executor: id, period: u64, count: u64, root: id, fileHash: id },
  bill: { executor: id, lines: list(record({ dealId: id, first: u64, after: u64, units: u64 })) },
  pay: { executor: id, dealId: id, slot: u64, payee: id, amount, opening: Opening },
  question: { itemId: id, asker: id, slot: u64 },
  answer: { itemId: id, asker: id, opening: Opening, index: u64, proof: raw },
  challenge: { itemId: id, asker: id },
  settle: { itemId: id },
})
type Wish = Of<typeof Wish>

const [A, X, S, D] = [alice, bob, carol, dave].map(s => s.principalId) as [Uint8Array, Uint8Array, Uint8Array, Uint8Array]
const digest = (label: string): Uint8Array => sha256(utf8('tasks contract: ' + label))
const UNIT = 1_000_000_000n, KEM = new Uint8Array(1_184).fill(7), TASK = digest('task'), FILE = digest('file'), SHOP = digest('shop')
const BEAT = 1_000, FIRST = 5_000, SLOTS = 8, GRACE = 2_000, UNTIL = FIRST + (SLOTS - 1) * BEAT
const terms: Terms = {
  asset: new Uint8Array(32), checkers: new Uint8Array(32), beatMs: BigInt(BEAT), keep: 64n, billMs: 30_000n, windowMs: 2_000n, answerMs: 1_000n, verdictMs: 3_000n, bondBps: 20_000n, finderBps: 2_500n,
  challengeBondBps: 10_000n, judgeFee: 20n, questionFee: 5n, maxSlashes: 9n,
}
/** A slot costs 7 for its units and 3 beside. */
const PRICE = 7n, EACH = 3n, ESCROW = 1_000n, ASIDE = 200n, ACT = 40n
const more = (a: bigint, b: bigint) => a > b ? a : b
const up = (a: bigint, b: bigint) => (a + b - 1n) / b

const saidOf = (o: Opening): Uint8Array => { const units = new Uint8Array(8); new DataView(units.buffer).setBigUint64(0, o.units); return concatBytes(o.result, units) }
const leafAt = (n: number, o: Opening) => leafOf({ salt: o.salt, task: toHex(TASK), n, fresh: o.fresh, said: saidOf(o), output: o.output, act: o.act })
const run = (n: number, right: boolean, act: Uint8Array = noAct()): Opening =>
  ({ salt: digest('salt ' + n), fresh: digest('fresh ' + n), result: digest((right ? 'result ' : 'made up ') + n), units: UNIT, output: digest('output ' + n), act })
const u64be = (n: number) => { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, BigInt(n)); return b }

interface Written { readonly tree: Tree; readonly leaves: readonly Uint8Array[] }
interface Ran { readonly who: Uint8Array; readonly seat: number; readonly n: number; readonly right: boolean; readonly shown: Opening; readonly period: number }

class Tasks {
  readonly s: Scenario
  readonly at: Contract
  readonly checkers: Contract
  readonly terms: Terms
  readonly deal: Uint8Array
  readonly ends = new Set<string>()
  readonly #usd = coin(alice, 'usd')
  readonly #beats = new Map<string, Written>()

  constructor(readonly name: string, readonly r: Random) {
    const s = this.s = new Scenario(name, { assets: [this.#usd], accounts: [alice, bob, carol, dave].map(p => has(p, this.#usd, 1_000_000n)) })
    const judges = newAccount(program('account').id, rules(group(1, D)), { salt: digest(name + ' judges') })
    s.run('judges', { asks: [judges] })
    this.checkers = { at: judges.at, program: judges.program }
    this.terms = { ...terms, asset: this.#usd.resourceId, checkers: judges.at, judgeFee: BigInt(r.pick([0, 7, 20])), finderBps: r.pick([0n, 2_500n, 10_000n]) }
    const made = newContract(program('tasks').id, Terms.encode(this.terms), digest(name + ' contract'))
    s.run('contract', { asks: [made] })
    this.at = { at: made.at, program: made.program }
    for (const who of [X, S]) s.run('offer', this.#puts(who, { kind: 'offer', executor: who, kemKey: KEM, deposit: 5_000n, leastPrice: 1n, leastEach: 1n }, 5_000n))
    this.deal = prefixedHash('chronolog-ledger/tasks/deal/v1\0', concatBytes(made.at, A, TASK))
    s.run('begin', this.#puts(A, {
      kind: 'begin', owner: A, task: TASK, seats: [X, S], price: PRICE, perSlot: EACH, maxUnits: UNIT, firstMs: BigInt(FIRST), everyMs: BigInt(BEAT), untilMs: BigInt(UNTIL), graceMs: BigInt(GRACE), escrow: ESCROW, aside: ASIDE,
      mayPay: { to: [SHOP], total: ACT, each: ACT, periodMs: 60_000n, lateMs: 900n, waitMs: 0n },
    }, ESCROW + ASIDE))
    for (const who of [X, S]) s.run('take', this.#asks({ kind: 'take', dealId: this.deal, executor: who }, { signers: [who] }))
  }
  #asks(wish: Wish, rest: Partial<Asking> = {}): IntentPlan { return { asks: [{ ...this.at, input: Wish.encode(wish), ...rest }] } }
  #puts(who: Uint8Array, wish: Wish, sum: bigint): IntentPlan { return { ...this.#asks(wish), gives: [{ from: { owner: who, resourceId: this.#usd.resourceId }, amount: sum, to: this.at.at }] } }
  #pays(...to: readonly Uint8Array[]): Partial<Asking> {
    return { from: [{ owner: this.at.at, resourceId: this.#usd.resourceId }], pays: to.filter((a, i) => to.findIndex(b => equalBytes(a, b)) === i).map(who => ({ of: this.#usd.resourceId, to: who })) }
  }
  has(who: Uint8Array): bigint { const row = this.s.row(balanceKey(who, this.#usd.resourceId)); return row ? decodeBalance(row) : 0n }
  #held() { return [A, X, S, this.terms.checkers, SHOP].map(who => this.has(who)) }
  until(ms: number) { if (this.s.now < BigInt(ms)) this.s.now = BigInt(ms) }

  /** Everybody runs what is theirs of the first `slots`, or not, and writes their beats in time. */
  runs(slots: number): { readonly ran: readonly Ran[]; readonly acted: { readonly item: Uint8Array; readonly o: Opening; readonly there: boolean } } {
    const { r, s } = this, all: Ran[] = []
    const opening = run(0, true, actHash(toHex(TASK), 0, { kind: 'pay', to: toHex(SHOP), amount: String(ACT) }))
    for (let n = 0; n < slots; n++) {
      const at = due({ first: FIRST, every: BEAT }, UNTIL, n)!, seat = n > 0 && r.chance(0.3) ? 1 : 0, right = n === 0 || r.chance(0.6)
      if (n > 0 && r.chance(0.1)) continue
      all.push({ who: seat ? S : X, seat, n, right, shown: n === 0 ? opening : run(n, right), period: Math.floor((at + seat * GRACE) / BEAT) })
    }
    // The act of slot 0 comes before its beat, which has its run or doesn't
    this.until(FIRST)
    const pay = (): IntentPlan => this.#asks({ kind: 'pay', executor: X, dealId: this.deal, slot: 0n, payee: SHOP, amount: ACT, opening }, { signers: [X], ...this.#pays(SHOP) })
    s.run('act', pay())
    expect(this.has(SHOP)).toBe(ACT)
    s.run('act again', pay(), 'no:7@4')
    const there = r.chance(0.5)
    for (const period of [...new Set(all.map(x => x.period))].sort((a, b) => a - b)) for (const who of [X, S]) {
      const here = all.filter(x => x.period === period && equalBytes(x.who, who))
      if (here.length === 0) continue
      const own = here.map(x => leafAt(x.n, x.n === 0 && !there ? run(0, true) : x.shown))
      // Some of other tasks stand there as well
      const leaves = [...own, ...times(r.below(6), i => digest(`other ${period} ${i}`))].map(toHex).sort().map(hex => Uint8Array.from(Buffer.from(hex, 'hex')))
      const tree = Tree.of(leaves)
      this.#beats.set(toHex(who) + period, { tree, leaves })
      this.until((period + 1) * BEAT)
      const beat = (file: Uint8Array): IntentPlan => this.#asks({ kind: 'beat', executor: who, period: BigInt(period), count: BigInt(leaves.length), root: tree.root, fileHash: FILE }, { signers: [who], content: [file] })
      if (r.chance(0.2)) s.run('beat without its file', beat(digest('another')), 'no:2@4')
      s.run('beat', beat(FILE))
    }
    return { ran: all.map(x => x.n === 0 && !there ? { ...x, shown: run(0, true) } : x), acted: { item: prefixedHash('chronolog-ledger/tasks/act/v1\0', concatBytes(this.deal, u64be(0))), o: opening, there } }
  }

  /** One bill or act, from the first question to its end. `worth`: what it was about; `pay`: what of that is still to be paid, and to whom. */
  play(item: Uint8Array, who: Uint8Array, slots: readonly Ran[], worth: bigint, pay: bigint, showable: boolean): void {
    const { r, s, terms } = this, before = this.#held(), locked = more(up(worth * terms.bondBps, 10_000n), terms.judgeFee), bond = more(worth, terms.judgeFee)
    const other = equalBytes(who, X) ? S : X, askers = [A, other].filter(() => r.chance(0.6)), said: { readonly who: Uint8Array; readonly end: 'open' | 'answered' | { readonly noted: ReturnType<typeof resultAt>; readonly right: boolean } }[] = []
    const reads: ReturnType<typeof resultAt>[] = []
    for (const asker of askers) {
      const of = r.pick(slots), ask = { itemId: item, asker }
      s.run('question', this.#puts(asker, { kind: 'question', ...ask, slot: BigInt(of.n) }, terms.questionFee))
      const written = this.#beats.get(toHex(who) + of.period)!, leaf = leafAt(of.n, of.shown), index = written.leaves.findIndex(l => equalBytes(l, leaf))
      const answer = (o: Opening): IntentPlan => this.#asks({ kind: 'answer', ...ask, opening: o, index: BigInt(Math.max(index, 0)), proof: written.tree.prove([Math.max(index, 0)]) })
      if (r.chance(0.3)) s.run('a run that is not there', answer(run(of.n, !of.right, of.shown.act)), 'no:2@4')
      if (!showable || r.chance(0.3)) { said.push({ who: asker, end: 'open' }); if (!showable) s.run('no such run', answer(of.shown), 'no:2@4'); continue }
      s.run('answer', answer(of.shown))
      if (!r.chance(0.6)) { said.push({ who: asker, end: 'answered' }); continue }
      s.run('challenge', this.#puts(asker, { kind: 'challenge', ...ask }, bond))
      const noted = resultAt(this.checkers, leaf)
      reads.push(noted)
      if (s.said(noted.at, noted.key) === null && r.chance(0.7)) s.run('judges record', recordResult(this.checkers, { signers: [D] }, leaf, saidOf(run(of.n, true))))
      said.push({ who: asker, end: { noted, right: of.right } })
    }
    const came = said.map(({ who, end }) => ({ who, end: typeof end === 'string' ? end : s.said(end.noted.at, end.noted.key) === null ? 'silent' as const : end.right ? 'same' as const : 'other' as const }))
    const settle = (): IntentPlan => this.#asks({ kind: 'settle', itemId: item }, { ...this.#pays(A, X, S, terms.checkers), reads: reads.filter((a, i) => reads.findIndex(b => equalBytes(a.key, b.key)) === i) })
    const wrong = came.find(c => c.end === 'other')
    // Lost at once where the judges have spoken. Else not before all times are over
    if (!wrong) s.run('settle too soon', settle(), 'no:8@4')
    this.until(Number(s.now) + 20_000)
    s.run('settle', settle())
    s.run('settle again', settle(), 'no:4@4')

    const lost = came.find(c => c.end === 'open' || c.end === 'other'), silent = came.some(c => c.end === 'silent')
    this.ends.add(lost ? lost.end : silent ? 'silent' : came.some(c => c.end === 'same') ? 'same' : 'stood')
    const gets = new Map<string, bigint>(), to = (whom: Uint8Array, n: bigint) => gets.set(toHex(whom), (gets.get(toHex(whom)) ?? 0n) + n)
    if (lost) {
      const judges = lost.end === 'other' ? terms.judgeFee : 0n, rest = locked - judges, finder = rest * terms.finderBps / 10_000n
      to(A, pay + rest - finder); to(lost.who, finder); to(terms.checkers, judges)
    } else to(silent ? A : who, pay)
    for (const c of came) {
      to(c.who, -terms.questionFee)
      to(c.end === 'open' ? c.who : who, terms.questionFee)
      if (c.end === 'same') { to(c.who, -bond); to(terms.checkers, terms.judgeFee); to(who, bond - terms.judgeFee) }
      if (c.end === 'silent' && !lost) { to(c.who, -bond); to(who, bond) }
    }
    expect(this.#held().map((n, i) => n - before[i]!), `${this.name}: ${came.map(c => c.end).join()}`).toEqual([A, X, S, terms.checkers, SHOP].map(w => gets.get(toHex(w)) ?? 0n))
  }

  /** The slots of one seat that lie next to each other, as lines. */
  bills(ran: readonly Ran[]): void {
    const { s } = this
    for (const [seat, who] of [X, S].entries()) {
      const own = ran.filter(x => x.seat === seat), lines: Ran[][] = []
      for (const x of own) { const last = lines.at(-1); if (last && last.at(-1)!.n + 1 === x.n) last.push(x); else lines.push([x]) }
      if (lines.length === 0) continue
      const bill = (of: readonly (readonly [first: number, after: number])[]): IntentPlan =>
        this.#asks({ kind: 'bill', executor: who, lines: of.map(([first, after]) => ({ dealId: this.deal, first: BigInt(first), after: BigInt(after), units: UNIT })) }, { signers: [who] })
      // What another seat ran, or nobody, is not theirs
      const missing = times(SLOTS, n => n).find(n => !own.some(x => x.n === n))
      if (missing !== undefined) s.run('a slot of somebody else', bill([[missing, missing + 1]]), 'no:12@4')
      s.run('a slot that never comes', bill([[SLOTS, SLOTS + 1]]), 'no:12@4')
      s.run('bill', bill(lines.map(l => [l[0]!.n, l.at(-1)!.n + 1])))
      s.run('bill again', bill([[lines[0]![0]!.n, lines[0]![0]!.n + 1]]), 'no:7@4')
      // All are asked about in the same time, so the others wait for theirs
      const open = lines.map(l => ({ l, item: prefixedHash('chronolog-ledger/tasks/line/v1\0', concatBytes(this.deal, u64be(seat), u64be(l[0]!.n))) }))
      const first = this.r.pick(open)
      this.play(first.item, who, first.l, BigInt(first.l.length) * (PRICE + EACH), BigInt(first.l.length) * (PRICE + EACH), true)
      for (const o of open) if (o !== first) s.run('settle', this.#asks({ kind: 'settle', itemId: o.item }, this.#pays(who)))
    }
  }
}

const ENDS = new Set<string>()
beforeAll(async () => { await preloadStateTree() })
describe('paid standing tasks (in the runner of a replica, natively and in Lean)', () => {
  it.each(times(10, i => i + 1))('pays what was run and can be shown, %i', async seed => {
    const t = new Tasks('tasks contract ' + seed, random(seed)), { s } = t, { ran, acted } = t.runs(SLOTS)
    await turn()
    t.until(UNTIL + GRACE + 3 * BEAT)
    t.bills(ran)
    await turn()
    // The act's time to ask is over by now, so it stands whatever its beat had
    s.run('settle the act', { asks: [{ ...t.at, input: Wish.encode({ kind: 'settle', itemId: acted.item }) }] })
    t.until(UNTIL + Number(terms.billMs))
    const held = t.has(t.at.at), a = t.has(A)
    s.run('finish', { asks: [{ ...t.at, input: Wish.encode({ kind: 'finish', dealId: t.deal }), from: [{ owner: t.at.at, resourceId: t.terms.asset }], pays: [{ of: t.terms.asset, to: A }] }] })
    // Just the two bonds are left, and nobody can take out more
    expect(t.has(A) - a).toBe(held - t.has(t.at.at))
    for (const end of t.ends) ENDS.add(end)
    const [lean] = leanRows([s])
    await turn()
    const all = inRunner(s)
    expect(named(s, lean!.map(({ code }) => ({ code: code.split('@')[0] })))).toEqual(named(s, all.map(({ came }) => ({ code: came.code }))))
  })
  it.each(times(6, i => i + 1))('holds whoever acts to the run that said so, %i', async seed => {
    const t = new Tasks('tasks contract act ' + seed, random(100 + seed)), { s } = t, { ran, acted } = t.runs(1)
    await turn()
    t.play(acted.item, X, ran, ACT, 0n, acted.there)
    for (const end of t.ends) ENDS.add(end)
    const [lean] = leanRows([s])
    await turn()
    const all = inRunner(s)
    expect(named(s, lean!.map(({ code }) => ({ code: code.split('@')[0] })))).toEqual(named(s, all.map(({ came }) => ({ code: came.code }))))
  })
  it('met every end that a bill can have', () => {
    expect([...ENDS].sort()).toEqual(expect.arrayContaining(['open', 'other', 'same', 'silent', 'stood']))
  })
})

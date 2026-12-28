import { describe, expect, it } from 'vitest'
import { balanceKey, Carried, carriedHash, stateKey, toHex } from '@chronolog-ledger/core'
import { closeVault, deposit, leaveClaims, payExit, returnDeposit, showState, takeClaim } from './bridge.js'
import { askAbout, carried, closeQuestion, leastWait, postKey, request, withdraw, type Asks } from './watch.js'
import { acting, change, group, newAccount, rules, RULES_KEY } from './account.js'
import { pay } from './accounts.js'
import type { Asking, IntentPlan } from './intent.js'
import * as terms from './terms.js'
import { program, TestLedger } from './testing.js'
import { A, account, B, bob, BOND, C, carol, DAY, everybody, FEE, name, P, World } from './watch.fixture.js'
import { asAPrice } from './payouts.fixture.js'

const LATE = 'no:10', EARLY = 'no:11', NOT_FOUND = 'no:12', BAD = 'no:9', NOT_THERE = 'no:4', NOT_KNOWN = 'no:3', NOT_YOURS = 'no:7'

describe('a ledger that is checked', () => {
  it('takes no stake that somebody can freeze, who could then keep others from asking', () => {
    const { resourceId: asset } = new TestLedger(everybody).asset(carol, 'usd', { freezer: C })
    expect(() => new World({ asset })).toThrow('no:13')
  })
  it('has its state stand once nobody asked for long enough, and a vault pays from it and not before', () => {
    const w = new World()
    w.home.apply(w.post(1))
    expect(w.has(P)).toBe(1_000n - 2n * BOND)
    const at = w.away.state, through = w.away.now, exit = w.shows([w.exitKey(1)], at, through)
    w.wait(3n * DAY - 1n)
    expect(w.code(w.stand(1))).toBe(EARLY)
    expect(w.code(payExit(w.vault, w.v, name(1), B, exit))).toBe(NOT_KNOWN)
    w.wait(1n)
    expect(w.code(w.ask(1, 1, { kind: 'data' }))).toBe(LATE)
    w.home.apply(w.stand(1))
    expect([w.has(P), w.stands.throughMs]).toEqual([1_000n, through])
    expect(asAPrice(w.home, payExit(w.vault, w.v, name(1), B, exit), bob, w.usd.resourceId)).toEqual(['accepted', 'deal:underpaid'])
    w.home.apply(payExit(w.vault, w.v, name(1), B, exit))
    expect([w.has(B), w.has(w.vault.at), w.has(w.watch.at)]).toEqual([1_100n, 200n, 0n])
    expect(w.code(payExit(w.vault, w.v, name(1), B, exit))).toBe('no:2')
  })
  it('answers for any step, and gets half of what whoever asked put up', () => {
    const w = new World()
    w.home.apply(w.post(1))
    const count = w.posted(1).claim.count
    for (let i = 0n; i < count; i++) w.home.apply(w.ask(1, Number(i) + 1, { kind: 'step', index: i }))
    expect(w.code(w.ask(1, 50, { kind: 'step', index: count }))).toBe('no:2')
    w.wait(DAY - 1n)
    expect(w.code(w.strike(1, 1))).toBe(EARLY)
    expect(w.code(w.answer(1, 1, w.step(1, 1n)))).toBe(NOT_FOUND)
    expect(w.code(w.answer(1, 1, null))).toBe(NOT_FOUND)
    for (let i = 0n; i < count; i++) w.home.apply(w.answer(1, Number(i) + 1, w.step(1, i)))
    expect([w.has(P), w.has(A), w.posted(1).open]).toEqual([900n + count * FEE, 700n - 2n * count * FEE, 0n])
    w.wait(2n * DAY + 1n)
    w.home.apply(w.stand(1))
    expect(w.has(w.watch.at)).toBe(0n)
  })
  it('can be shown steps that begin what was not there: an account, something set aside, a contract', () => {
    const w = new World(), some = (amount: bigint) => ({ resourceId: w.claim.resourceId, amount }), nobody = name(77)
    w.away.apply(pay({ from: B, to: nobody, ...some(1n) }))
    w.away.apply(terms.setAside(terms.aside(program('terms').id, terms.sale({ owner: B, sum: some(2n), price: some(3n), until: terms.untilMs(200n * DAY) })), B))
    const [at] = w.away.apply(pay({ from: B, to: newAccount(account.id, rules(group(1, A, B))), ...some(4n) }))
    w.away.apply(pay({ from: acting({ at: at!, program: account.id }, { signers: [A] }), to: nobody, ...some(1n) }))
    w.home.apply(w.post(1))
    const { count } = w.posted(1).claim
    for (let i = count - 4n; i < count; i++) {
      w.home.apply(w.ask(1, Number(i) + 1, { kind: 'step', index: i }))
      w.home.apply(w.answer(1, Number(i) + 1, w.step(1, i)))
    }
    expect(w.posted(1).open).toBe(0n)
  })
  it('loses what it put up for a false state, by the step nobody can show', () => {
    const w = new World(), { claim, steps, state } = w.lie(), last = claim.count - 1n
    w.home.apply(w.post(1, claim))
    w.home.apply(w.ask(1, 1, { kind: 'step', index: last }))
    const right = w.history.showStep(w.claimed(), Number(last))
    if (right.kind !== 'step') throw new Error()
    // Neither the true step, nor one that says it leads to the false state
    expect(w.code(w.answer(1, 1, right))).toBe(NOT_FOUND)
    expect(w.code(w.answer(1, 1, { ...right, after: state.bookRoot }))).toBe(NOT_FOUND)
    // Showing all steps shows what they say, not that they are right: everybody has another round to ask
    w.home.apply(w.ask(1, 2, { kind: 'data' }))
    w.wait(DAY - 1n)
    w.home.apply(w.answer(1, 2, { kind: 'data', steps }))
    w.wait(1n)
    expect(w.code(w.answer(1, 1, null))).toBe(NOT_FOUND)
    w.wait(9n * DAY)
    expect(w.code(w.stand(1))).toBe(EARLY)
    const before = [A, P].map(who => w.has(who)), all = w.home.state.supply.values().next().value!.circulating
    w.home.apply(w.strike(1, 1))
    expect([A, P].map((who, i) => w.has(who) - before[i]!)).toEqual([BOND + 2n * FEE, 0n])
    expect([w.has(w.watch.at), all - w.home.state.supply.values().next().value!.circulating]).toEqual([0n, BOND])
    expect(w.home.state.said(w.watch.at, postKey(name(1)))).toBe(null)
    expect(w.code(payExit(w.vault, w.v, name(1), B, w.shows([w.exitKey(1)], state, claim.throughMs)))).toBe(NOT_KNOWN)
  })
  it('gives everybody another whole round once its steps had to be shown', () => {
    const w = new World()
    w.home.apply(w.post(1))
    w.wait(3n * DAY - 1n)
    w.home.apply(w.ask(1, 1, { kind: 'data' }))
    w.home.apply(w.ask(1, 2, { kind: 'data' }, B))
    w.wait(DAY - 1n)
    expect(w.code(w.stand(1))).toBe(EARLY)
    w.home.apply(w.answer(1, 1, w.history.showData(w.posted(1).claim)))
    w.home.apply(w.answer(1, 2, null))
    expect(w.code(w.ask(1, 3, { kind: 'data' }))).toBe('no:2')
    w.wait(3n * DAY - 1n)
    w.home.apply(w.ask(1, 3, { kind: 'step', index: 0n }))
    w.home.apply(w.answer(1, 3, w.step(1, 0n)))
    w.wait(1n)
    w.home.apply(w.stand(1))
  })
  it('is struck when it keeps its steps back, and other questions get theirs again', () => {
    const w = new World()
    w.home.apply(w.post(1))
    w.home.apply(w.ask(1, 1, { kind: 'data' }))
    w.home.apply(w.ask(1, 2, { kind: 'step', index: 0n }, B))
    const lost = closeQuestion(w.watch, w.w, name(2), w.asked(2)), shown = w.step(1, 0n), answers = w.answer(1, 2, shown)
    expect(w.code({ ...lost, signers: [B] })).toBe(EARLY)
    // Another post's name doesn't make it over
    expect(w.code({ ...closeQuestion(w.watch, w.w, name(2), { ...w.asked(2), name: name(9) }), signers: [B] })).toBe('no:8')
    w.wait(DAY)
    expect(w.code(answers)).toBe(LATE)
    w.home.apply(w.strike(1, 1))
    expect(w.code(answers)).toBe(NOT_THERE)
    // Nor does a new post under the old name bring it back
    w.home.apply(w.post(1))
    expect(w.code(w.answer(1, 2, w.step(1, 0n)))).toBe(NOT_THERE)
    expect(w.code(w.strike(1, 2))).toBe(NOT_THERE)
    w.home.apply({ ...lost, signers: [B] })
    expect(w.has(B)).toBe(1_000n)
  })
  it('has to say what became of what was asked for here', () => {
    const w = new World(), wish = w.away.sign(leaveClaims(w.claims, w.b, { name: name(2), from: B, to: B, amount: 50n })), what = carried(wish), wants: Asks = { kind: 'omitted', input: carriedHash(what) }
    // Home's log needs the keys of all who signed it, so that whoever has to can show why it was refused
    expect(w.home.signersOf({ ...request(w.watch, what), signers: [C] })).toEqual([...new Set([C, ...wish.deal.signers].map(toHex))].sort())
    w.home.apply({ ...request(w.watch, what), signers: [B] })
    expect(w.code({ ...request(w.watch, what), signers: [B] })).toBe('no:2')
    w.home.apply(w.post(1))
    expect(w.code(w.ask(1, 1, wants))).toBe('no:2') // not due yet
    expect(w.code(w.ask(1, 1, { kind: 'omitted', input: name(9) }))).toBe('no:2')
    w.wait(DAY)
    // Left out: its state would still take it
    w.home.apply(w.post(2))
    w.home.apply(w.ask(2, 2, wants))
    const refused = (n: number, by = what) => w.history.showRefused(w.posted(n).claim, by, wish.content)
    expect([refused(2), w.code(w.answer(2, 2, null))]).toEqual([null, NOT_FOUND])
    // Its money book refuses it with other signatures, which nobody asked for
    const forged = refused(2, Carried.encode({ ...Carried.decode(what), signatures: wish.signatures.map(() => new Uint8Array(3309)) }))!
    expect(w.code(w.answer(2, 2, forged))).toBe(NOT_FOUND)
    // Carried out: it wouldn't
    w.away.submit(wish)
    w.home.apply(w.post(3))
    w.home.apply(w.ask(3, 3, wants))
    expect(w.code(w.answer(2, 2, refused(3)))).toBe(NOT_FOUND)
    w.home.apply(w.answer(3, 3, refused(3)))
    w.wait(DAY)
    w.home.apply(w.strike(2, 2))
  })
  it('is asked for nothing that an honest ledger could not carry out, or not at any time', () => {
    const w = new World(), leaves = leaveClaims(w.claims, w.b, { name: name(2), from: B, to: B, amount: 50n }), code = (plan: IntentPlan) => w.code({ ...request(w.watch, carried(w.away.sign(plan))), signers: [B] })
    expect(code(leaves)).toBe('accepted')
    // It ends, or it needs something of the ledger's rules, whom home doesn't know
    for (const more of [{ validUntilMs: w.away.now + DAY }, { validFromMs: w.away.now }, { rules: name(1) }]) expect(code({ ...leaves, ...more })).toBe(NOT_FOUND)
  })
  it('lets posts rest on posts, and what rests on a fallen one never stands', () => {
    const w = new World()
    w.home.apply(w.post(1))
    const middle = w.history.steps.length
    w.leaves(2, 10n)
    const claim = w.claimed(middle)
    expect(w.code(w.post(2, claim))).toBe(BAD)
    w.home.apply(w.post(2, claim, { after: 1 }))
    w.home.apply(w.ask(1, 1, { kind: 'step', index: 0n }))
    w.wait(3n * DAY)
    expect(w.code(w.stand(2))).toBe(NOT_KNOWN)
    w.home.apply(w.strike(1, 1))
    expect(w.code(w.stand(2))).toBe(NOT_KNOWN)
    expect(w.code(withdraw(w.watch, w.w, name(2), w.posted(2), { signers: [A] }))).toBe('no:7')
    w.home.apply(withdraw(w.watch, w.w, name(2), w.posted(2), { signers: [P] }))
    expect([w.has(P), w.has(w.watch.at)]).toEqual([1_000n - 2n * BOND, 0n])
    // With both sound, one after the other
    w.home.apply(w.post(3, { ...w.history.claim(0, middle, w.away.now) }))
    w.home.apply(w.post(4, w.claimed(middle), { after: 3 }))
    w.wait(3n * DAY)
    w.home.apply(w.stand(3))
    w.home.apply(w.stand(4))
  })
  it('takes no post but one its source vouched for, by its rules, from where it stands, and not of long ago', () => {
    const w = new World(), claim = w.claimed()
    for (const bad of [{ book: name(1) }, { from: name(1) }, { fromMs: claim.fromMs - 1n }, { throughMs: claim.throughMs - DAY }, { throughMs: claim.throughMs + 1n }, { count: 0n }])
      expect(w.code(w.post(1, { ...claim, ...bad }))).toBe(BAD)
    expect(w.code(w.post(1, claim, { shown: w.vouched(claim.to, claim.throughMs, 'other') }))).toBe(NOT_FOUND)
    expect(w.code(w.post(1, claim, { shown: w.vouched(name(1), claim.throughMs) }))).toBe(NOT_FOUND)
    expect(w.code(w.post(1, claim, { shown: null }))).toBe(NOT_FOUND)
    expect(w.code({ ...w.post(1, claim), gives: [] })).toBe('deal:underpaid')
    w.home.apply(w.post(1, claim))
    expect(w.code(w.post(1, claim))).toBe('no:2')
    expect(w.code({ ...w.ask(1, 1, { kind: 'data' }), gives: [] })).toBe('deal:underpaid')
    // It can't be taken back while somebody asks
    w.home.apply(w.ask(1, 1, { kind: 'data' }))
    expect(w.code(withdraw(w.watch, w.w, name(1), w.posted(1), { signers: [P] }))).toBe(EARLY)
  })
  it('is asked only by those its members let, where they say so', () => {
    const w = new World({ gate: C })
    w.home.apply(w.post(1))
    expect(w.code(w.ask(1, 1, { kind: 'data' }))).toBe('no:7')
    w.home.apply(askAbout(w.watch, w.w, { name: name(1), question: name(1), wants: { kind: 'data' }, by: A, gate: { signers: [C] } }))
  })
  it('pays everybody out by the last state that stood, once nobody posts any more', () => {
    const w = new World()
    w.home.apply(deposit(w.vault, w.v, { name: name(2), from: A, to: C, amount: 50n }))
    w.home.apply(w.post(1))
    w.wait(3n * DAY)
    w.home.apply(w.stand(1))
    w.home.apply(closeVault(w.vault, w.v))
    w.home.apply(showState(w.vault, w.v, w.shows([])))
    w.wait(leastWait(w.w.terms))
    const d = { to: C, back: A, amount: 50n }
    w.home.apply(takeClaim(w.vault, w.v, B, B, { signers: [B] }, w.shows([balanceKey(B, w.claim.resourceId)])))
    w.home.apply(payExit(w.vault, w.v, name(1), B, w.shows([w.exitKey(1)])))
    w.home.apply(returnDeposit(w.vault, w.v, name(2), d, w.shows([w.enteredKey(2)])))
    expect([w.has(A), w.has(B), w.has(w.vault.at)]).toEqual([700n, 1_300n, 0n])
  })
  it('pays what lies in an account on the word of whoever speaks for it in that state', () => {
    const w = new World(), accounts = account.id, claims = (to: Uint8Array | Asking, amount: bigint) => pay({ from: B, to, resourceId: w.claim.resourceId, amount })
    // Bob keeps claims in an account of his, which Alice has taken over since, and in one that never began
    const moved = newAccount(accounts, rules(group(1, B)), { salt: name(9) }), never = newAccount(accounts, rules(group(1, B)), { salt: name(10) })
    w.away.apply(claims(moved, 100n))
    w.away.apply(change({ at: moved.at, program: accounts }, { signers: [B] }, rules(group(1, A))))
    w.away.apply(claims(never.at, 40n))
    w.home.apply(w.post(1))
    w.wait(3n * DAY)
    w.home.apply(w.stand(1))
    w.home.apply(closeVault(w.vault, w.v))
    w.home.apply(showState(w.vault, w.v, w.shows([])))
    w.wait(leastWait(w.w.terms))
    const takes = (of: typeof moved, by: Uint8Array) => takeClaim(w.vault, w.v, of, by, { signers: [by] }, w.shows([balanceKey(of.at, w.claim.resourceId), stateKey(of.at, RULES_KEY)]))
    expect(w.code(takes(moved, B))).toBe(NOT_YOURS)
    expect(w.code(takes(never, A))).toBe(NOT_YOURS)
    // Its id is what it began with, so nobody can name other words for it
    expect(w.code(takeClaim(w.vault, w.v, { ...moved, first: never.first }, A, { signers: [A] }, w.shows([balanceKey(moved.at, w.claim.resourceId)])))).toBe(NOT_YOURS)
    w.home.apply(takes(moved, A))
    w.home.apply(takes(never, B))
    expect([w.has(A), w.has(B)]).toEqual([700n + 100n, 1_000n + 40n])
  })
})

import { describe, expect, it } from 'vitest'
import {
  balanceKey, BookInput, bookOfDigest, Carried, carriedHash, encodeBalance, equalBytes, fromHex, Payload, RulesToBook, sha256, stateKey, StepInput, stepInputHash, stepPath, stepsRoot, toHex, toPathSteps, utf8,
  type Claim, type Evidence, type ShownPart,
} from '@chronolog-ledger/core'
import { firstFalseStep, stepLeaf } from '@chronolog-ledger/ledger-program/world'
import { answerFor, closeVault, deposit, Exit, inKey, leaveClaims, newVault, outKey, payExit, peerOf, returnDeposit, showState, sourceBy, takeClaim, VAULT_KEY, VaultBook } from './bridge.js'
import { askAbout, carried, closeQuestion, leastWait, postKey, request, withdraw, type Asks } from './watch.js'
import { acting, change, group, newAccount, rules, RULES_KEY } from './account.js'
import { pay } from './accounts.js'
import { contentOf, type Asking, type IntentPlan } from './intent.js'
import * as terms from './terms.js'
import { program, TestLedger } from './testing.js'
import { A, account, B, bob, BOND, C, carol, DAY, everybody, FEE, name, P, vault, World } from './watch.fixture.js'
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
    const refused = (n: number, by = what) => w.history.showRefused(w.posted(n).claim, by)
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
  it('takes no request that an honest ledger could neither carry out nor show to be refused', () => {
    const at = (n: number, amount = 50n) => (w: World): IntentPlan => leaveClaims(w.claims, w.b, { name: name(n), from: B, to: B, amount })
    const plain = (more: Partial<IntentPlan>) => (w: World): IntentPlan => ({ ...pay({ from: B, to: A, resourceId: w.claim.resourceId, amount: 1n }), ...more })
    const own = terms.sale({ owner: B, sum: { resourceId: name(8), amount: 1n }, price: { resourceId: name(8), amount: 1n }, until: terms.untilMs(1_000n * DAY) })
    const odd: Record<string, (w: World) => IntentPlan> = {
      'an exit': at(2), 'more than he has': at(3, 5_000n), 'a name that is used, which the contract refuses': at(1), 'an amount of nothing': w => ({ ...at(4)(w), gives: [] }),
      'a payment': plain({}), 'of an asset that nobody has': () => pay({ from: B, to: A, resourceId: name(8), amount: 1n }), 'to nobody yet': plain({ gives: [] }),
      'of a contract that isn\'t there': () => ({ asks: [{ at: name(7), program: program('claims').id, input: new Uint8Array([0xa0]) }], signers: [B] }),
      'of another program than the one there': w => ({ asks: [{ at: w.claims.at, program: vault.id, input: new Uint8Array([0xa0]) }], signers: [B] }),
      'what a contract can\'t read': w => ({ asks: [{ ...w.claims, input: new Uint8Array([0xa0]) }], signers: [B] }),
      'an account that begins with it': () => ({ ...pay({ from: B, to: newAccount(account.id, rules(group(1, B))), resourceId: name(8), amount: 1n }) }),
      'a contract that begins with words it can\'t read': () => ({ asks: [terms.aside(program('terms').id, own)], signers: [B] }),
    }
    type Input = ReturnType<typeof BookInput.decode>
    /** What nobody's kit makes, but somebody can write by hand. */
    const byHand: Record<string, (x: Input) => Partial<Input>> = {
      'more fuel than any step may take': x => ({ deal: { ...x.deal, asks: x.deal.asks.map(a => ({ ...a, fuel: 4_000_000_000 })) } }),
      'no fuel': x => ({ deal: { ...x.deal, asks: x.deal.asks.map(a => ({ ...a, fuel: 0 })) } }),
      'needs for more asks than there are': x => ({ needs: [...x.needs, { uses: [], signers: [] }] }), 'no needs': () => ({ needs: [] }),
      'needs that leave out its own topic': x => ({ needs: x.needs.map(n => ({ ...n, uses: [{ name: 'other', how: 'write', turn: 0 }] })) }),
      'needs that name no use there is': x => ({ needs: x.needs.map(n => ({ ...n, uses: [{ name: '', how: 'eat', turn: 0 }] })) }),
      'a topic with a name too long': x => ({ needs: x.needs.map(n => ({ ...n, uses: [{ name: 'x'.repeat(2_000), how: 'write' }] })) }),
      'a turn beyond all': x => ({ needs: x.needs.map(n => ({ ...n, uses: [{ name: '', how: 'write', turn: 2 ** 40 }] })) }),
      'very many uses': x => ({ needs: x.needs.map(n => ({ ...n, uses: Array.from({ length: 600 }, (_, i) => ({ name: `t${i}`, how: 'read' })) })) }),
      'very many signers': x => ({ needs: x.needs.map(n => ({ ...n, signers: Array.from({ length: 70 }, (_, i) => name(i)) })) }),
      'a use without a name to it': x => ({ needs: x.needs.map(n => ({ ...n, uses: [{ name: '//', how: 'write' }] })) }),
      'a use of all topics there are': x => ({ needs: x.needs.map(n => ({ ...n, uses: [{ name: '*', how: 'add' }, { name: '..', how: 'write' }, { name: 'ä\u0000', how: 'write' }] })) }),
      'one contract asked twice': x => ({ deal: { ...x.deal, asks: [...x.deal.asks, ...x.deal.asks] }, needs: [...x.needs, ...x.needs] }),
      'a deal of another ledger': x => ({ deal: { ...x.deal, logId: name(9) } }), 'a deal that nobody signs': x => ({ deal: { ...x.deal, signers: [] } }),
      'one signer twice': x => ({ deal: { ...x.deal, signers: [...x.deal.signers, ...x.deal.signers] } }), 'something brought for nobody': () => ({ brings: [new Uint8Array(9)] }),
      'a statement that isn\'t there': x => ({ deal: { ...x.deal, statements: [name(3)] } }), 'a give from nowhere': x => ({ deal: { ...x.deal, gives: x.deal.gives.map(g => ({ ...g, from: 9 })) } }),
      'the word of rules': () => ({ own: name(4) }), 'a program exchanged': () => ({ changes: [name(4)] }), 'a freeze looked at': () => ({ freezeAssets: [name(4)] }), 'rows of others': x => ({ deal: { ...x.deal, shows: 9 } }),
    }
    const became: Record<string, string> = {}, all = { ...odd, ...Object.fromEntries(Object.keys(byHand).map(what => [what, at(2)])) }
    for (const [what, plan] of Object.entries(all)) {
      const w = new World()
      const entry = w.away.sign(plan(w)), plain = Carried.decode(carried(entry)), asked = BookInput.decode(plain.input)
      const it = Carried.encode({ ...plain, input: BookInput.encode({ ...asked, ...byHand[what]?.(asked) }) })
      // The kit writes none that it can't read, so this is one for the plain exit with the other in its place
      const [asks] = request(w.watch, carried(entry)).asks!, [was, is] = [carriedHash(carried(entry)), carriedHash(it)].map(toHex) as [string, string]
      const byThem: IntentPlan = { asks: [{ ...asks!, input: fromHex(toHex(asks!.input as Uint8Array).replace(was, is)), brings: it }], signers: [B] }, taken = w.code(byThem)
      if (taken !== 'accepted') { became[what] = `not taken: ${taken}`; continue }
      w.home.apply(byThem)
      w.wait(DAY)
      const does = byHand[what] ? { code: 'by hand' } : w.away.run(w.away.entry(entry), true)
      w.home.apply(w.post(1))
      w.home.apply(w.ask(1, 1, { kind: 'omitted', input: carriedHash(it) }))
      const shown = w.history.showRefused(w.posted(1).claim, it)
      became[what] = `${does.code}, ${shown && w.code(w.answer(1, 1, shown))}`
    }
    // What home can't run, or what only the rules over there could decide about, it takes no request for. Of all else somebody can say what became of it
    const notTaken = Object.entries(became).filter(([, x]) => x.startsWith('not taken'))
    expect(notTaken.map(([what, x]) => [what, x]).sort()).toEqual([
      'a freeze looked at', 'a program exchanged', 'a topic with a name too long', 'a turn beyond all', 'a use without a name to it', 'needs that name no use there is', 'rows of others', 'the word of rules', 'very many signers',
    ].map(what => [what, `not taken: ${NOT_FOUND}`]))
    expect(Object.entries(became).filter(([, x]) => !x.startsWith('not taken') && !x.endsWith(', accepted'))).toEqual([])
    expect([became['an exit'], became['a name that is used, which the contract refuses']]).toEqual(['accepted, accepted', 'no:2, accepted'])
  })
  it('hears no refusal that only came about because a program was left out', () => {
    const w = new World(), wish = w.away.sign(leaveClaims(w.claims, w.b, { name: name(2), from: B, to: B, amount: 50n })), what = carried(wish)
    w.home.apply({ ...request(w.watch, what), signers: [B] })
    w.wait(DAY)
    w.home.apply(w.post(1))
    w.home.apply(w.ask(1, 1, { kind: 'omitted', input: carriedHash(what) }))
    expect(w.history.showRefused(w.posted(1).claim, what)).toBe(null)
    for (const content of [[], [account.id]]) {
      const lie = w.history.showRefused(w.posted(1).claim, Carried.encode({ ...Carried.decode(what), content }))
      expect(lie).not.toBe(null)
      expect(w.code(w.answer(1, 1, lie))).toBe(NOT_FOUND)
    }
  })
  it('takes no request that names a program this log does not have, for then nobody could answer, and whoever asked would get each honest post\'s bond', () => {
    const w = new World(), what = Carried.decode(carried(w.away.sign(leaveClaims(w.claims, w.b, { name: name(2), from: B, to: B, amount: 50n }))))
    const takes = (content: readonly Uint8Array[], declared = content) => w.code({ ...request(w.watch, Carried.encode({ ...what, content: [...content] })), signers: [B], ...(declared === content ? {} : { asks: [{ ...request(w.watch, Carried.encode({ ...what, content: [...content] })).asks![0]!, content: declared }] }) })
    expect(what.content.length).toBe(1)
    expect([takes(what.content), takes([...what.content, account.id]), takes([])]).toEqual(['accepted', 'accepted', 'accepted'])
    // One that isn't there, beside one that is too, and one that the entry keeps quiet about. Each costs a verdict, so many are too much for the entry
    expect([takes([name(7)]), takes([...what.content, name(7)]), takes(what.content, []), takes(Array.from({ length: 9 }, () => account.id))]).toEqual([NOT_FOUND, NOT_FOUND, NOT_FOUND, 'bounds:exceeded'])
  })
  it('takes no request to give what somebody could freeze over there, and no vault that goes by it has such claims', () => {
    const w = new World(), note = w.away.asset(carol, 'note', { freezer: C })
    expect(w.code({ ...request(w.watch, carried(w.away.sign(pay({ from: B, to: A, resourceId: note.resourceId, amount: 1n })))), signers: [B] })).toBe('no:13')
    const open = (by: Parameters<typeof peerOf>[1]) => {
      const [at] = w.home.apply({ asks: [newVault(vault.id, { peer: peerOf(w.away.ref, by), asset: w.usd.resourceId, limit: 900n, waitMs: leastWait(w.w.terms), founder: C, accounts: account.id, })], signers: [C] }), on = { at: at!, program: vault.id }
      return w.code(answerFor(on, VaultBook.decode(w.home.state.said(at!, VAULT_KEY)!), { asset: note.resourceId, at: name(5) }, { signers: [C] }))
    }
    // Where a vault takes its signers' word anyway, whether they can freeze is theirs to say
    expect([open({ kind: 'account', account: w.watch.at }), open(sourceBy('away'))]).toEqual(['no:13', 'accepted'])
  })
  it.each([[-1n, NOT_FOUND], [1n, 'accepted']])('takes no step that is dated before the state it goes on from was complete: %s', (late, code) => {
    const w = new World()
    w.home.apply(w.post(1))
    w.wait(3n * DAY)
    w.home.apply(w.stand(1))
    w.from = w.history.steps.length
    // Nothing happened, says the next one, which stands too
    w.home.apply(w.post(2))
    w.wait(3n * DAY)
    w.home.apply(w.stand(2))
    const now = w.away.now
    w.away.now = w.stands.throughMs + late
    w.leaves(7, 1n)
    w.away.now = now
    w.home.apply(w.post(3))
    w.home.apply(w.ask(3, 3, { kind: 'step', index: 0n }))
    expect(w.code(w.answer(3, 3, w.step(3, 0n)))).toBe(code)
  })
  it('lets posts rest on posts, and what rests on a fallen one never stands', () => {
    const w = new World()
    w.home.apply(w.post(1))
    const middle = w.history.steps.length
    w.leaves(2, 10n)
    const after = (n: number) => ({ fromMs: w.posted(n).claim.throughMs }), claim = w.claimed(middle, after(1))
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
    w.home.apply(w.post(3, w.history.claim(0, middle, w.w.tip.throughMs, w.away.now)))
    w.home.apply(w.post(4, w.claimed(middle, after(3)), { after: 3 }))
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

describe('members who vote the vault to themselves', () => {
  /** A step as the signers over there would post it: their rules hand the book `given`, and the state after it is what they would like it to be. */
  function posted(w: World, given: Partial<RulesToBook>, book = w.history.book, atMs = w.away.now) {
    const plan = pay({ from: B, to: P, resourceId: w.claim.resourceId, amount: 199n }), entry = w.away.sign(plan), { fuel, input: asked } = Payload.decode(entry.payload).book, { state } = w.history
    const content = contentOf(w.away.ref, entry).filter(x => !equalBytes(x, book.program)), told = RulesToBook.encode({ changes: [], signatures: [...entry.signatures], checkFreezes: [], ...given })
    const input = StepInput.encode({ atMs, fuel, given: told, input: asked, shown: [], content }), did = state.runBook(w.history.book, { input: asked, given: told, fuel, id: stepInputHash(input), atMs, content }, true)
    const stolen = state.with([...balanceKey(B, w.claim.resourceId), encodeBalance(1n)], [...balanceKey(P, w.claim.resourceId), encodeBalance(199n)])
    const step = { input, after: stolen.bookRoot, clockMs: atMs, keysHash: null }, leaves = [stepLeaf(step)]
    const claim: Claim = { book: bookOfDigest(book), from: state.bookRoot, fromMs: w.w.tip.throughMs, to: step.after, throughMs: atMs, count: 1n, steps: stepsRoot(leaves) }
    const evidence: Evidence = { kind: 'step', bookOf: book, input, after: step.after, clockMs: atMs, path: stepPath(leaves, 0), before: null, above: did.shows!.above, witness: did.shows!.witness, editKeys: null, committed: null }
    return { code: did.code, claim, evidence }
  }
  /** Nobody posts anything true any more. What was Bob's in the last state is paid to him here. */
  function leaves(w: World) {
    w.home.apply(closeVault(w.vault, w.v))
    w.home.apply(showState(w.vault, w.v, w.shows([])))
    w.wait(leastWait(w.w.terms))
    w.home.apply(takeClaim(w.vault, w.v, B, B, { signers: [B] }, w.shows([balanceKey(B, w.claim.resourceId)])))
    w.home.apply(payExit(w.vault, w.v, name(1), B, w.shows([w.exitKey(1)])))
    expect([w.has(B), w.has(w.vault.at)]).toEqual([1_300n, 0n])
  }
  const stood = () => { const w = new World(); w.home.apply(w.post(1)); w.wait(3n * DAY); w.home.apply(w.stand(1)); return w }

  it('get nothing by rules of their own', () => {
    const nobodys = new Uint8Array(3309), change = (w: World) => ({ kind: 'next', topic: `state/${toHex(w.claims.at)}`, fromMs: 0n, program: account.id, config: null, notice: 0n, stops: null }) as const
    const says: Record<string, (w: World) => Partial<RulesToBook>> = {
      'that Bob signed': () => ({ signatures: [nobodys] }), 'that Bob wrote the entry': () => ({ signatures: [null] }), 'that nobody has to': () => ({ signatures: [] }),
      // He did sign here, but not that the claims get another program
      'that a program is exchanged': w => ({ changes: [change(w)] }),
    }
    for (const [what, given] of Object.entries(says)) {
      const w = stood(), { code, claim, evidence } = posted(w, given(w))
      expect(code, what).not.toBe('accepted')
      w.home.apply(w.post(2, claim))
      w.home.apply(w.ask(2, 2, { kind: 'step', index: 0n }))
      expect(w.code(w.answer(2, 2, evidence)), what).toBe(NOT_FOUND)
      w.wait(DAY)
      w.home.apply(w.strike(2, 2))
      leaves(w)
    }
  })
  it('get nothing by another money book, which a watch does not follow', () => {
    const w = stood(), theirs = { ...w.history.book, program: account.id }, { claim, evidence } = posted(w, {}, theirs)
    expect(w.code(w.post(2, claim))).toBe(BAD)
    // Nor if the claim names the old one and the step is shown under theirs
    w.home.apply(w.post(2, { ...claim, book: bookOfDigest(w.history.book) }))
    w.home.apply(w.ask(2, 2, { kind: 'step', index: 0n }))
    expect(w.code(w.answer(2, 2, evidence))).toBe(NOT_FOUND)
    w.wait(DAY)
    w.home.apply(w.strike(2, 2))
    leaves(w)
  })
})

describe('what a step was shown of other ledgers', () => {
  /** One step that the signers over there put through the money book without asking their rules, which refuse it, as they would post it. */
  function unruled(w: World, plan: IntentPlan): { readonly claim: Claim; readonly evidence: Evidence; readonly falseStep: number | null } {
    const { book, state } = w.history, entry = w.away.sign(plan), { fuel, input: asked } = Payload.decode(entry.payload).book
    const given = RulesToBook.encode({ changes: [], signatures: [...entry.signatures], checkFreezes: [] }), content = contentOf(w.away.ref, entry).filter(x => !equalBytes(x, book.program))
    const atMs = w.away.now, input = StepInput.encode({ atMs, fuel, given, input: asked, shown: [...entry.shown], content })
    const did = state.runBook(book, { input: asked, given, fuel, id: stepInputHash(input), atMs, shown: entry.shown, content }, true)
    // The book itself takes it: only who looks at what was shown can tell
    expect(did.code).toBe('accepted')
    const step = { input, after: did.state.bookRoot, clockMs: atMs, keysHash: null }, leaves = [stepLeaf(step)]
    const claim: Claim = { book: bookOfDigest(book), from: state.bookRoot, fromMs: w.w.tip.throughMs, to: step.after, throughMs: atMs, count: 1n, steps: stepsRoot(leaves) }
    const { above, witness } = did.shows!
    return {
      claim, falseStep: firstFalseStep(w.away.rules, state, claim, [step], w.home.state),
      evidence: { kind: 'step', bookOf: book, input, after: step.after, clockMs: atMs, path: stepPath(leaves, 0), before: null, above, witness, editKeys: null, committed: null },
    }
  }
  /** What the watch says to that step, in a post that goes on from the true history. */
  function judged(w: World, plan: IntentPlan): string {
    const { claim, evidence, falseStep } = unruled(w, plan)
    w.home.apply(w.post(1))
    w.home.apply(w.post(2, claim, { after: 1 }))
    w.home.apply(w.ask(2, 1, { kind: 'step', index: 0n }))
    const code = w.code(w.answer(2, 1, evidence))
    // Whoever watches finds the same as the watch
    expect(falseStep).toBe(code === 'accepted' ? null : 0)
    return code
  }

  it('lets no row that a third ledger never had move money', () => {
    const w = new World(), THIRD = { logId: sha256(utf8('third')), domainId: 'l3' }, third = new TestLedger(everybody, {}, THIRD), far = name(42), asset = w.claim.resourceId
    // A vault over there that goes by the signers of the third ledger, with 150 of Bob's in it
    const [at] = w.away.apply({ asks: [newVault(vault.id, { peer: peerOf(THIRD, sourceBy('third')), asset, limit: 900n, waitMs: DAY, founder: C, accounts: account.id })], signers: [C] })
    const on = { at: at!, program: vault.id }, v = () => VaultBook.decode(w.away.state.said(at!, VAULT_KEY)!)
    w.away.apply(answerFor(on, v(), { asset, at: far }, { signers: [C] }))
    w.away.apply(deposit(on, v(), { name: name(8), from: B, to: B, amount: 150n }))
    const key = stateKey(far, outKey(name(9))), state = third.state.with([...key, Exit.encode({ to: P, amount: 150n })])
    const takes = payExit(on, v(), name(9), P, third.show([key], { as: 'third', state, throughMs: w.away.now }))
    expect(w.away.outcome(takes)).toBe('import:not_checkable')
    expect(judged(w, takes)).toBe(NOT_FOUND)
  })
  it('counts only if it is a row of home that home finds', () => {
    const cases = (w: World): Record<string, readonly ShownPart[]> => {
      const so = w.home.show([stateKey(w.vault.at, inKey(name(1)))], { as: 'home' }), byName = w.home.show([stateKey(w.vault.at, inKey(name(1)))]), other = { ...so, of: { kind: 'source', name: 'third' } } as const
      const zk = {
        verifier: 'any', shape: 'message', anchorPath: [], depth: 1n, listRoot: name(1), mark: name(2), scope: name(3), cohortsMask: 0n, validAtMinute: 0n, secretBeforeMinute: 0n, memberSinceMaxMinute: 0n, least: 0n, msgKind: 0n, to: 0n, purpose: name(4), taken: null,
      }
      return {
        'nothing': [], 'a row of home': [so], 'the same by its log': [byName], 'a row of home shown twice': [so, byName],
        'another source': [other], 'another source beside home': [so, other], 'another source and no row': [{ ...other, rows: [] }],
        'another log': [{ ...so, of: { kind: 'log', logId: name(1), domainId: w.home.ref.domainId } }],
        'nobody\'s word': [{ ...so, of: { kind: 'none' }, throughMs: null }], 'nobody\'s word and no row': [{ ...so, of: { kind: 'none' }, throughMs: null, rows: [] }],
        // `self` is the log over there, though its domain may be called as home's
        'a domain of its own log that is called as home\'s': [{ ...so, of: { kind: 'self', domainId: w.home.ref.domainId } }],
        'home and no row': [{ ...so, rows: [] }], 'a proof said to be of home': [{ ...so, zk }],
        'who took the row': [{ ...so, rows: so.rows.map(row => ({ ...row, taken: toPathSteps(['taker']) })) }],
      }
    }
    const good = ['nothing', 'a row of home', 'the same by its log', 'a row of home shown twice']
    for (const which of Object.keys(cases(new World()))) {
      const w = new World(), plan = { ...pay({ from: B, to: A, resourceId: w.claim.resourceId, amount: 1n }), shown: cases(w)[which]! }
      expect([w.away.outcome(plan), judged(w, plan)], which).toEqual(good.includes(which) ? ['accepted', 'accepted'] : ['import:not_checkable', NOT_FOUND])
    }
  })
})

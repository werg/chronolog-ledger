import { dealPlan, DealPlan, onceId, Own, sha256, toHex, utf8 } from '@chronolog-ledger/core'
import { expect, it } from 'vitest'
import { AccountRules, acting, approve, byRight, change, decide, endRight, escrow, ESCROW_RIGHTS, finish, goesIn, group, join, newAccount, noteKey, OpenBody, openPlan, openPlans, passOn, propose, right, rightKey, RULES_KEY, rules, say, stop, unsay, votesOf, wordKey } from './account.js'
import { pay, payAll } from './accounts.js'
import { defineAsset, issue } from './assets.js'
import type { IntentPlan, Party, Contract } from './intent.js'
import { BOOK_KEY, leavePool, newPool, openPool, PoolBook, trade } from './market.js'
import * as terms from './terms.js'
import { program, TestLedger, testSigner } from './testing.js'
import { asAPrice } from './payouts.fixture.js'
import { DECIDES, fresh, tell } from '../../../conformance/ledger-fixtures.js'

const [alice, bob, carol, dan] = ['alice', 'bob', 'carol', 'dan'].map(testSigner) as [ReturnType<typeof testSigner>, ...ReturnType<typeof testSigner>[]] as [ReturnType<typeof testSigner>, ReturnType<typeof testSigner>, ReturnType<typeof testSigner>, ReturnType<typeof testSigner>]
const A = alice.principalId, B = bob.principalId, C = carol.principalId, D = dan.principalId, name = (s: string) => sha256(utf8(s)), DAY = 86_400_000n
const account = program('account'), market = program('market'), under = program('terms')
function start() {
  const l = new TestLedger([alice, bob, carol, dan]), usd = l.asset(alice, 'usd'), art = l.asset(alice, 'art')
  const accounts = [A, B].flatMap(owner => [usd, art].map(({ resourceId }) => ({ owner, resourceId, amount: 1_000n })))
  return { l: new TestLedger([alice, bob, carol, dan], { assets: [usd, art], accounts }), usd, art, dollars: (amount: bigint) => ({ resourceId: usd.resourceId, amount }) }
}
/** An account with 500 dollars. */
function shared(own: AccountRules, more: Parameters<typeof newAccount>[2] = {}) {
  const s = start(), [id] = s.l.apply(pay({ from: A, to: newAccount(account.id, own, more), ...s.dollars(500n) }))
  return { ...s, joint: { at: id!, program: account.id } satisfies Contract }
}
/** What lies in an account for something set aside, as it stands now. */
const lot = (l: TestLedger, a: terms.Aside): terms.Lot => terms.lot(a.program, a.at, l.state.said(a.at, terms.TERMS_KEY)!)
const NOT_DECIDED = 'no:3', NOT_YET = 'no:4', TOO_MUCH = 'no:5', NO_RIGHT = 'no:6', NOT_ITS_OWN = 'ask:malformed'

/** A right that B has in A's account: to C alone, 100 in all, and it may be reserved for them for a week. */
const toCarol = (more: Partial<Parameters<typeof right>[3]> = {}) => right(name('r'), start().usd.resourceId, B, { to: C, total: 100n, holds: { ms: 7n * DAY, program: under.id }, ...more })
const held = (at: Uint8Array, sum: { resourceId: Uint8Array; amount: bigint }, payee: Uint8Array = C, more: Partial<terms.Terms> = {}, programId = under.id) =>
  terms.aside(programId, { ...terms.hold({ owner: at, sum, to: payee, until: terms.forDays(3) }), ...more })

it('gives an allowance from an empty account, which pays once something is there', () => {
  const s = start(), [at] = s.l.apply({ asks: [newAccount(account.id, rules(group(1, A)), { rights: [toCarol()] })] })
  const joint = { at: at!, program: account.id }, pays = (amount: bigint) => pay({ from: byRight(joint, { signers: [B] }, s.usd.resourceId, name('r')), to: C, ...s.dollars(amount) })
  expect(s.l.outcome(pays(10n))).not.toBe('accepted')
  s.l.apply(pay({ from: A, to: joint.at, ...s.dollars(50n) }))
  s.l.apply(pays(10n))
  expect([s.l.balance(joint.at, s.usd), s.l.balance(carol, s.usd)]).toEqual([40n, 10n])
})

it('lets an agent reserve for whom its right names, and nothing that could keep it from them', () => {
  const { l, dollars, usd, joint } = shared(rules(group(1, A)), { rights: [toCarol()] })
  const agent = byRight(joint, { signers: [B] }, usd.resourceId, name('r'))
  const reserve = (a: terms.Aside) => terms.setAside(a, agent)
  const other = (more: Partial<terms.Terms>, programId?: Uint8Array) => l.outcome(reserve(held(joint.at, dollars(10n), C, more, programId)))
  // Somebody else's, somewhere else, for more than one, for a price, in portions, later or for longer than the right says: it isn't reserved for them
  for (const wrong of [{ owner: B }, { takers: [B] }, { takers: [B, C] }, { takers: null }, { to: D }, { to: null }, { price: { of: usd.resourceId, least: 1n, per: null, as: null } },
    { period: { ms: DAY, amount: 1n } }, { fromMs: l.now + DAY }, { until: null }, { until: terms.forDays(8) }, { until: terms.untilMs(l.now + 8n * DAY) }]) expect(other(wrong), JSON.stringify(wrong, (_, v) => typeof v === 'bigint' ? String(v) : v)).not.toBe('accepted')
  // Two into one account: only one of them could ever be had
  const once = held(joint.at, dollars(10n))
  expect(l.outcome({ asks: [once], gives: [0, 1].map(() => ({ from: { owner: agent, resourceId: usd.resourceId }, amount: 10n, to: once, owed: false })) })).toBe(NO_RIGHT)
  l.apply(reserve(once))
  expect([l.balance(once.at, usd), l.balance(joint.at, usd)]).toEqual([10n, 490n])
  // What stands already is no reservation: money sent after it would lie there for good
  expect(l.outcome({ asks: [], gives: [{ from: { owner: agent, resourceId: usd.resourceId }, amount: 10n, to: once.at }] })).toBe(NO_RIGHT)
  // It is Carol's to take, and Alice can't have it back before its time
  expect(l.outcome(terms.takeAside(once, 1n, { taker: joint.at, by: terms.speaking(acting(joint, { signers: [A] })) }))).not.toBe('accepted')
  l.apply(terms.takeAside(once, 4n, { taker: C, by: { signers: [C] } }))
  // It counted when it was laid, and what comes back gives nothing back
  l.apply(terms.handBack(once, 6n, C, { signers: [C] }))
  l.apply(reserve(held(joint.at, dollars(90n), C, { reference: name('order') })))
  expect(l.outcome(reserve(held(joint.at, dollars(1n), C, { reference: name('another') })))).toBe(TOO_MUCH)
})

it('reserves only as far as every right of the line says', () => {
  const R = name('r'), P = name('passed'), Q = name('not-reserving')
  const { l, dollars, usd, joint } = shared(rules(group(1, A)), { rights: [toCarol({ depth: 1 }), right(Q, start().usd.resourceId, B, { total: 100n, depth: 1, buys: true, to: C })] })
  const down = right(P, usd.resourceId, D, { to: C, total: 100n, holds: { ms: 30n * DAY, program: under.id } })
  l.apply(passOn(joint, { signers: [B] }, R, down))
  const by = byRight(joint, { signers: [D] }, usd.resourceId, P), lay = (until: terms.Until) => terms.setAside(held(joint.at, dollars(10n), C, { until }), by)
  expect(l.outcome(lay(terms.forDays(8)))).toBe(NO_RIGHT)
  l.apply(lay(terms.forDays(7)))
  // Passed on from a right that reserves nothing, it reserves nothing
  l.apply(passOn(joint, { signers: [B] }, Q, right(name('n'), usd.resourceId, D, { to: C, total: 100n, holds: { ms: DAY, program: under.id } })))
  expect(l.outcome(terms.setAside(held(joint.at, dollars(10n), C, { until: terms.forDays(1) }), byRight(joint, { signers: [D] }, usd.resourceId, name('n'))))).toBe(NO_RIGHT)
})

it('asks a script that holds a right, which can say no and never more', () => {
  const R = name('r'), script = fresh()
  const { l, dollars, usd, joint } = shared(rules(group(1, A)), { rights: [right(R, start().usd.resourceId, script.at, { total: 100n })] })
  l.apply({ asks: [script] })
  const by = (answer: Parameters<typeof tell>[1]) => byRight(joint, { accounts: [tell(script.at, answer)] }, usd.resourceId, R)
  const pays = (amount: bigint, answer: Parameters<typeof tell>[1] = { agrees: { kind: 'to', accounts: [joint.at] } }) => l.outcome(pay({ from: by(answer), to: D, ...dollars(amount) }))
  expect(pays(1n, {})).not.toBe('accepted')
  expect(pays(101n)).toBe(TOO_MUCH)
  expect(pays(101n, DECIDES)).toBe(TOO_MUCH)
  l.apply(pay({ from: by({ agrees: { kind: 'to', accounts: [joint.at] } }), to: D, ...dollars(60n) }))
  expect(pays(41n)).toBe(TOO_MUCH)
  expect(l.balance(joint.at, usd)).toBe(440n)
})

it('pays, sells and trades on the word of as many as it takes', () => {
  const { l, usd, art, dollars, joint } = shared(rules(group(2, A, B, C)))
  const board = (...signers: Uint8Array[]) => acting(joint, { signers })
  expect(l.outcome(pay({ from: board(A), to: D, ...dollars(10n) }))).toBe(NOT_DECIDED)
  l.apply(pay({ from: board(B, C), to: D, ...dollars(10n) }))
  expect([l.balance(joint.at, usd), l.balance(dan, usd)]).toEqual([490n, 10n])
  // The same words as for a key: an offer that whoever pays may have
  const offer = terms.aside(under.id, terms.sale({ owner: joint.at, sum: dollars(100n), price: { resourceId: art.resourceId, amount: 7n }, until: terms.untilMs(9n * DAY) }))
  l.apply(terms.setAside(offer, board(A, B)))
  expect(lot(l, offer)).toMatchObject({ has: 100n, aside: { terms: { owner: joint.at } } })
  l.apply(terms.takeAside(offer, 100n, { taker: B, by: { signers: [B] } }))
  expect([l.balance(joint.at, art), l.balance(bob, usd)]).toEqual([7n, 1_100n])
  // And in the other place: the account buys
  const bobs = terms.aside(under.id, terms.sale({ owner: B, sum: { resourceId: art.resourceId, amount: 3n }, price: dollars(30n), until: terms.untilMs(9n * DAY) })), buyer = board(A, C)
  l.apply(terms.setAside(bobs, B))
  l.apply(terms.takeAside(bobs, 3n, { taker: joint.at, by: terms.speaking(buyer), payer: buyer }))
  expect([l.balance(joint.at, art), l.balance(joint.at, usd)]).toEqual([10n, 360n])
})

it('holds the word of whoever is away for just one plan', () => {
  const { l, dollars, joint } = shared(rules(group(2, A, B)))
  const plan = (amount: bigint): IntentPlan => ({ ...pay({ from: acting(joint, { signers: [A] }), to: D, ...dollars(amount) }), once: { id: onceId(null, name('one').slice(4)) } })
  const said = approve(l.ref, l.draw(plan(5n)), bob)
  expect(l.outcome({ ...plan(6n), statements: [said] })).toBe(NOT_DECIDED)
  l.apply({ ...plan(5n), statements: [said] })
  expect(l.outcome({ ...plan(5n), statements: [said] })).not.toBe('accepted')
})

it('goes on as cheaply as ever, however many of its members\' words wait in it', () => {
  const { l, dollars, joint } = shared(rules(group(2, A, B)))
  const cost = (n: number) => { const r = l.run(l.sign({ ...pay({ from: acting(joint, { signers: [A, B] }), to: D, ...dollars(1n) }), once: { id: onceId(100, name('pays').slice(4)) } })); expect(r.code, `${n} words`).toBe('accepted'); return r.fuel }
  const few = cost(0)
  for (let i = 0; i < 60; i++) {
    const word = name('waits ' + i), plan = l.draw({ ...pay({ from: acting(joint, {}, { word }), to: D, ...dollars(1n) }), once: { id: onceId(100, name('later ' + i).slice(4)) } })
    l.apply(say(joint, { signers: [A] }, openPlan(word, plan)))
  }
  // Each word is a row of its own: what a payment looks up is a few steps further down in a larger tree, and nothing more
  expect(cost(60)).toBeLessThan(few + few / 4n)
})

it('gathers their words one after the other, each for just one plan', () => {
  const THERE = 'no:7', { l, usd, art, dollars, joint } = shared(rules(group(3, A, B, C))), word = name('word'), until = 60_000n * 100n
  const paying = (amount: bigint, more: { readonly word?: Uint8Array } = { word }) => openPlan(word, l.draw({ ...pay({ from: acting(joint, {}, more), to: D, ...dollars(amount) }), once: { id: onceId(100, name('rent').slice(4)) } }))
  const open = paying(20n), by = (...signers: Uint8Array[]) => ({ signers })
  const left = () => openPlans(new Map(['word', 'other', 'third'].flatMap(w => { const key = wordKey(name(w)), row = l.state.said(joint.at, key); return row ? [[toHex(key), row] as const] : [] })))
  expect(l.outcome(say(joint, by(D), open))).toBe(NOT_DECIDED)
  l.apply(say(joint, by(A), open))
  // The others find the plan in the account, and what they agree to is what they read there
  expect(left()).toEqual([{ ...open, said: [A] }])
  expect(votesOf(group(3, A, B, C), [A, B, D])).toBe(2n)
  expect([l.outcome(say(joint, by(A), open)), l.outcome(say(joint, by(B), paying(21n))), l.enters(goesIn(open, B))]).toEqual([NOT_DECIDED, THERE, NOT_DECIDED])
  l.apply(say(joint, by(B), left()[0]!))
  // Two of three: the third enters it. Nobody else can, and no other plan goes by their words
  expect([l.enters(goesIn(open, D)), l.enters(goesIn(paying(21n), C)), l.enters(goesIn(paying(20n, {}), C))]).toEqual([NOT_DECIDED, NOT_DECIDED, NOT_DECIDED])
  // Whoever doesn't agree any more says so, and may think again
  l.apply(unsay(joint, by(B), word))
  expect([left()[0]!.said, l.enters(goesIn(open, C)), l.outcome(unsay(joint, by(B), word)), l.outcome(unsay(joint, by(D), word))]).toEqual([[A], NOT_DECIDED, NOT_DECIDED, NOT_DECIDED])
  l.apply(say(joint, by(B), open))
  expect(l.enters(goesIn(open, C), true)).toBe('accepted')
  expect([l.balance(dan, usd), left(), l.enters(goesIn(open, C))]).toEqual([20n, [], 'once:done'])

  // Anything that an account does can wait so: here a sale. Changing rules drops every open word so old words never count under new rules
  const other = name('other'), third = name('third'), end = { id: onceId(100, name('sale').slice(4)) }
  const offered = terms.aside(under.id, terms.sale({ owner: joint.at, sum: dollars(100n), price: { resourceId: art.resourceId, amount: 7n }, until: terms.untilMs(9n * DAY) }))
  const sale = openPlan(other, l.draw({ ...terms.setAside(offered, acting(joint, {}, { word: other })), once: end }))
  l.apply(say(joint, by(A, B), sale))
  l.apply(change(joint, by(A, B, C), rules(group(2, A, C))))
  expect([left(), l.enters(goesIn(sale, B)), l.enters(goesIn(sale, C))]).toEqual([[], NOT_DECIDED, NOT_DECIDED])
  // Under the new rules, members agree anew
  l.apply(say(joint, by(A), sale))
  expect([l.enters(goesIn(sale, C), true), l.balance(joint.at, usd)]).toEqual(['accepted', 380n])
  // One that nobody needs is cleared away by any member after its time, and by nobody before
  const late = openPlan(third, l.draw({ ...pay({ from: acting(joint, {}, { word: third }), to: D, ...dollars(1n) }), once: { id: onceId(100, name('late').slice(4)) } }))
  l.apply(say(joint, by(A), late))
  expect(l.outcome(unsay(joint, by(C), third))).toBe(NOT_DECIDED)
  l.now = until
  expect(l.outcome(say(joint, by(C), late))).toBe('no:2')
  l.apply(unsay(joint, by(C), third))
  expect(left()).toEqual([])
})

it('changes rules via openPlan (say/goesIn) and drops every open word on any rules change', () => {
  const R = name('old-right'), wPay = name('w-pay'), wChange = name('w-change'), wBad = name('w-bad'), by = (...signers: Uint8Array[]) => ({ signers })
  const { l, usd, dollars, joint } = shared(rules(group(3, A, B, C)), { rights: [right(R, start().usd.resourceId, D, { total: 50n })] })
  const openPay = openPlan(wPay, l.draw({ ...pay({ from: acting(joint, {}, { word: wPay }), to: D, ...dollars(20n) }), once: { id: onceId(100, name('pay-old').slice(4)) } }))
  const next = rules(group(2, A, B, D))
  const rotate = openPlan(wChange, l.draw({ ...change(joint, {}, next, { revokes: [R], word: wChange }), once: { id: onceId(100, name('rotate').slice(4)) } }))
  const altered = openPlan(wChange, l.draw({ ...change(joint, {}, rules(group(2, A, B)), { word: wChange }), once: { id: onceId(100, name('rotate').slice(4)) } }))
  const noWord = openPlan(wChange, l.draw({ ...change(joint, {}, next, { revokes: [R] }), once: { id: onceId(100, name('rotate').slice(4)) } }))
  const left = () => openPlans(new Map([wPay, wChange, wBad].flatMap(w => { const key = wordKey(w), row = l.state.said(joint.at, key); return row ? [[toHex(key), row] as const] : [] })))

  // Open payment agreed by A and B (both stay after rotation)
  l.apply(say(joint, by(A, B), openPay))
  // Refusals first on Change with word: stranger say, partial voices, mismatched untilMs/body on same word (no:7), wrong plan, missing word, retracted word, failed revoke
  expect(l.outcome(say(joint, by(D), rotate))).toBe(NOT_DECIDED)
  l.apply(say(joint, by(A), rotate))
  expect([l.enters(goesIn(rotate, B)), l.outcome(say(joint, by(B), { ...rotate, untilMs: rotate.untilMs + 1n })), l.outcome(say(joint, by(B), altered))]).toEqual([NOT_DECIDED, 'no:7', 'no:7'])
  l.apply(say(joint, by(B), rotate))
  expect([l.enters(goesIn(rotate, D)), l.enters(goesIn(altered, C)), l.enters(goesIn(noWord, C))]).toEqual([NOT_DECIDED, NOT_DECIDED, NOT_DECIDED])
  l.apply(unsay(joint, by(B), wChange))
  expect(l.enters(goesIn(rotate, C))).toBe(NOT_DECIDED)
  l.apply(say(joint, by(B), rotate))
  // Failed Change (revoking a non-existent right) must leave every open word intact
  const badRevoke = openPlan(wBad, l.draw({ ...change(joint, {}, next, { revokes: [name('missing')], word: wBad }), once: { id: onceId(100, name('bad-rev').slice(4)) } }))
  l.apply(say(joint, by(A, B), badRevoke))
  expect(l.enters(goesIn(badRevoke, C))).toBe(NO_RIGHT)
  expect(left()).toHaveLength(3)

  // Executing the agreed Change installs new rules, revokes R, and drops EVERY open word
  expect(l.enters(goesIn(rotate, C), true)).toBe('accepted')
  expect([AccountRules.decode(l.state.said(joint.at, RULES_KEY)!), l.state.said(joint.at, rightKey(R)), left()]).toEqual([next, null, []])
  // Old payment agreed by staying members A and B can no longer go in; replay of rotate is once:done
  expect([l.enters(goesIn(openPay, D)), l.enters(goesIn(openPay, B)), l.enters(goesIn(rotate, C))]).toEqual([NOT_DECIDED, NOT_DECIDED, 'once:done'])
  // New rules hold: C is out, A + D decide
  expect(l.outcome(pay({ from: acting(joint, by(A, C)), to: D, ...dollars(5n) }))).toBe(NOT_DECIDED)
  l.apply(pay({ from: acting(joint, by(A, D)), to: D, ...dollars(5n) }))
  expect(l.balance(dan, usd)).toBe(5n)

  // Timelocked account (`waitMs > 0`): Change via word enforces helpers, and Finish also drops open words
  const guardedRules = (...own: Uint8Array[]) => rules(group(2, ...own), { waitMs: 3n * DAY, helpers: group(1, C) })
  const [gId] = l.apply(pay({ from: A, to: newAccount(account.id, guardedRules(A, B)), ...dollars(100n) }))
  const guarded = { at: gId!, program: account.id }, wGPay = name('g-pay'), wGCh = name('g-ch'), wGPay2 = name('g-pay2')
  const gPay = openPlan(wGPay, l.draw({ ...pay({ from: acting(guarded, {}, { word: wGPay }), to: D, ...dollars(10n) }), once: { id: onceId(10_000, name('g-p1').slice(4)) } }))
  const gCh = openPlan(wGCh, l.draw({ ...change(guarded, {}, guardedRules(A, D), { word: wGCh }), once: { id: onceId(10_000, name('g-c1').slice(4)) } }))
  l.apply(say(guarded, by(A), gPay))
  l.apply(say(guarded, by(A), gCh))
  expect([l.enters(goesIn(gCh, B)), l.enters(goesIn(gCh, C))]).toEqual([NOT_DECIDED, NOT_DECIDED])
  l.apply(say(guarded, by(C), gCh))
  expect(l.enters(goesIn(gCh, B), true)).toBe('accepted')
  expect([l.state.said(guarded.at, wordKey(wGPay)), l.state.said(guarded.at, wordKey(wGCh))]).toEqual([null, null])
  // Propose + Finish drops waiting words too (even for a staying member)
  const gPay2 = openPlan(wGPay2, l.draw({ ...pay({ from: acting(guarded, {}, { word: wGPay2 }), to: D, ...dollars(10n) }), once: { id: onceId(10_000, name('g-p2').slice(4)) } }))
  l.apply(say(guarded, by(A), gPay2))
  l.apply(propose(guarded, by(C), guardedRules(A, B)))
  l.now += 3n * DAY
  l.apply(finish(guarded, D))
  expect([l.state.said(guarded.at, wordKey(wGPay2)), l.enters(goesIn(gPay2, B))]).toEqual([null, NOT_DECIDED])
})

it('fits 16-give payouts, 32 two-key operators notes, and 2,000-character notes in open plans, and refuses over MAX_PLAN', () => {
  const { l, usd, dollars, joint } = shared(rules(group(2, A, B))), by = (...signers: Uint8Array[]) => ({ signers })
  const bodyLen = (p: ReturnType<typeof openPlan>) => OpenBody.encode({ own: Own.encode(p.what.own), plan: DealPlan.encode(dealPlan(p.what.deal)) }).length
  const notePlan = (word: Uint8Array, noteName: string, bytes: Uint8Array) =>
    openPlan(word, l.draw({ ...decide(joint, {}, { notes: { [noteName]: bytes }, word }), once: { id: onceId(100, word.slice(4)) } }))

  // Refusal first: OpenBody of 16,001 bytes is refused by Wish::Say with no:2; exact 16,000 bytes is accepted
  const wMax = name('at-max'), wOver = name('over-max')
  const probe = bodyLen(notePlan(wOver, 'big', new Uint8Array(10_000)))
  const exactLen = 10_000 + (16_000 - probe)
  const atMax = notePlan(wMax, 'big', new Uint8Array(exactLen))
  const overMax = notePlan(wOver, 'big', new Uint8Array(exactLen + 1))
  expect([bodyLen(atMax), bodyLen(overMax)]).toEqual([16_000, 16_001])
  expect(l.outcome(say(joint, by(A), overMax))).toBe('no:2')
  // Full-size OpenWord can also be unsaid (rewriting ~16 KiB with remaining voices) under default fuel
  l.apply(say(joint, by(A, B), atMax))
  l.apply(unsay(joint, by(B), wMax))
  expect(l.enters(goesIn(atMax, B), true)).toBe('accepted')
  expect(l.state.said(joint.at, noteKey('big'))?.length).toBe(exactLen)

  // 1. 16-give payout (payAll to 16 distinct winners)
  const wPay = name('pay16'), winners = Array.from({ length: 16 }, (_, i) => name('winner ' + i))
  const pay16 = openPlan(wPay, l.draw({ ...payAll(acting(joint, {}, { word: wPay }), winners.map((to, i) => ({ to, ...dollars(BigInt(i + 1)) }))), once: { id: onceId(100, wPay.slice(4)) } }))
  expect(bodyLen(pay16)).toBeGreaterThan(1_536)
  l.apply(say(joint, by(A), pay16))
  expect(l.enters(goesIn(pay16, B), true)).toBe('accepted')
  for (const [i, w] of winners.entries()) expect(l.balance(w, usd)).toBe(BigInt(i + 1))

  // 2. Operators note of 32 members with two keys each (including 64-byte credIds + P-256 COSE keys)
  const wOps = name('ops32'), cred = 'A'.repeat(86), cose = 'B'.repeat(103)
  const opsBytes = utf8(JSON.stringify(['operators', 'https://namlu.org', 1_000_000, Array.from({ length: 32 }, (_, i) =>
    [`00000000-0000-4000-8000-${String(i).padStart(12, '0')}`, `operator-${String(i).padStart(2, '0')}-example-handle-name-padded`, [[cred, cose], [cred, cose]]])]))
  const opsPlan = notePlan(wOps, 'operators', opsBytes)
  expect(bodyLen(opsPlan)).toBeGreaterThan(12_000)
  expect(bodyLen(opsPlan)).toBeLessThanOrEqual(16_000)
  l.apply(say(joint, by(A), opsPlan))
  expect(l.enters(goesIn(opsPlan, B), true)).toBe('accepted')
  expect(l.state.said(joint.at, noteKey('operators'))).toEqual(opsBytes)

  // 3. 2,000-character note (4-byte UTF-8 = 8,000 bytes)
  const wAccept = name('accept2k'), acceptBytes = utf8(JSON.stringify(['accept', 0, '🌍'.repeat(2_000)]))
  const acceptPlan = notePlan(wAccept, 'accept', acceptBytes)
  expect(bodyLen(acceptPlan)).toBeGreaterThan(8_000)
  expect(bodyLen(acceptPlan)).toBeLessThanOrEqual(16_000)
  l.apply(say(joint, by(A), acceptPlan))
  expect(l.enters(goesIn(acceptPlan, B), true)).toBe('accepted')
  expect(l.state.said(joint.at, noteKey('accept'))).toEqual(acceptBytes)
})

it('lets only those who decide use up an id in its name', () => {
  const anybodys = name('anybodys'), { l, usd, dollars, joint } = shared(rules(group(1, A)))
  l.apply(decide(joint, { signers: [A] }, { rights: [right(anybodys, usd.resourceId, null, { total: 100n })] }))
  // The bill's number, which anybody can guess
  const bill = { id: onceId(null, name('bill 7').slice(4)), at: joint.at }
  const trifle: IntentPlan = pay({ from: byRight(joint, { signers: [D] }, usd.resourceId, anybodys), to: D, ...dollars(1n) })
  expect(l.outcome({ ...trifle, once: bill })).toBe('once:not_by_its_account')
  l.apply({ ...trifle, once: { id: bill.id } })
  const pays: IntentPlan = { ...pay({ from: acting(joint, { signers: [A] }), to: C, ...dollars(20n) }), once: { id: bill.id } }
  l.apply(pays)
  expect(l.outcome(pays)).toBe('once:done')
  // Nor is anything defined in its name on the word of who holds a right: being asked is not agreeing
  const forged = l.asset(joint.at, 'its coin').definition, small = pay({ from: byRight(joint, { signers: [D] }, usd.resourceId, anybodys), to: D, ...dollars(1n) })
  expect(l.outcome({ ...small, definitions: [forged] })).toBe('resource:issuer_unsigned')
  expect(l.outcome({ ...pay({ from: acting(joint, { signers: [A] }), to: C, ...dollars(1n) }), definitions: [forged] })).toBe('accepted')
})

it('has accounts and keys for members', () => {
  const { l, art, dollars, joint } = shared(rules(group(1, A)))
  const [firm] = l.apply(pay({ from: A, to: newAccount(account.id, rules(group(1, joint.at, art.resourceId))), ...dollars(50n) })), f = { at: firm!, program: account.id }
  const out = (by: Parameters<typeof acting>[1]) => l.outcome(pay({ from: acting(f, by), to: D, ...dollars(1n) }))
  expect(out({ signers: [A] })).toBe(NOT_DECIDED)
  expect(out({ accounts: [acting(joint, { signers: [A] })] })).toBe('accepted')
  expect(out({ accounts: [acting(joint, { signers: [D] })] })).toBe(NOT_DECIDED)
  expect(out({ keys: [{ holder: B, resourceId: art.resourceId, amount: 1n }] })).toBe('accepted')
  expect(out({ keys: [{ holder: D, resourceId: art.resourceId, amount: 1n }] })).not.toBe('accepted')
})

it('gives rights within limits, which can be passed on and ended', () => {
  const spend = name('spend'), part = name('part'), { l, usd, dollars, joint } = shared(rules(group(1, A)))
  l.apply(decide(joint, { signers: [A] }, { rights: [right(spend, usd.resourceId, B, { total: 100n, period: { ms: DAY, amount: 60n }, depth: 1 })] }))
  const spending = (by: Uint8Array, id: Uint8Array, amount: bigint) => pay({ from: byRight(joint, { signers: [by] }, usd.resourceId, id), to: by, ...dollars(amount) })
  expect(l.outcome(spending(C, spend, 1n))).toBe(NOT_DECIDED)
  expect(l.outcome(spending(B, spend, 61n))).toBe(TOO_MUCH)
  l.apply(passOn(joint, { signers: [B] }, spend, right(part, usd.resourceId, C, { total: 50n })))
  l.apply(spending(C, part, 50n))
  expect(l.outcome(spending(B, spend, 11n))).toBe(TOO_MUCH)
  l.now += DAY
  expect(l.outcome(spending(C, part, 1n))).toBe(TOO_MUCH)
  l.apply(endRight(joint, { signers: [B] }, part, spend))
  expect(l.outcome(spending(C, part, 1n))).toBe(NO_RIGHT)
  l.apply(spending(B, spend, 50n))
  expect(l.balance(joint.at, usd)).toBe(400n)
})

it('lets nobody write a right into an account that another takes for theirs, since its id says what it began with', () => {
  const { l, usd, dollars } = start(), mine = name('mine'), theirs = name('theirs'), salt = name('salt'), rights = [right(mine, usd.resourceId, D, { total: 5n })]
  const own = newAccount(account.id, rules(group(1, A)), { salt, rights })
  // Bob knows all that Alice will begin hers with, and adds a right for himself: that is another account
  const trap = newAccount(account.id, rules(group(1, A)), { salt, rights: [...rights, right(theirs, usd.resourceId, B)] })
  expect(trap.at).not.toEqual(own.at)
  expect(l.outcome({ asks: [{ ...trap, at: own.at }], signers: [B] })).toBe(NOT_ITS_OWN)
  // Money goes there before it begins. Whoever begins it can only do so with just what she would
  l.apply(pay({ from: A, to: own.at, ...dollars(5n) }))
  expect(l.apply({ asks: [own], signers: [B] })).toEqual([own.at])
  const mineAt = { at: own.at, program: account.id }, taking = (by: Uint8Array, id: Uint8Array) => pay({ from: byRight(mineAt, { signers: [by] }, usd.resourceId, id), to: by, ...dollars(1n) })
  expect([l.outcome(taking(B, theirs)), l.outcome(taking(D, mine))]).toEqual([NO_RIGHT, 'accepted'])
  // And it begins once
  expect(l.outcome({ asks: [own], signers: [A] })).toBe('program:begun')
  expect(l.balance(own.at, usd)).toBe(5n)
})

it('issues an asset, and lets others make some of it', () => {
  const { l, joint } = shared(rules(group(1, A))), coin = l.asset(joint.at, 'coin'), mint = name('mint'), id = coin.resourceId
  l.apply(defineAsset(coin, acting(joint, { signers: [A] }, { rights: [right(mint, id, B, { mints: true, total: 100n })] }), [{ to: C, amount: 5n }]))
  const making = (amount: bigint, by: Party = byRight(joint, { signers: [B] }, id, mint)) => issue(coin, by, [{ to: B, amount }])
  expect([l.outcome(making(101n)), l.outcome(making(1n, B))]).toEqual([TOO_MUCH, 'supply:not_allowed'])
  l.apply(making(100n))
  expect([l.balance(bob, coin), l.balance(carol, coin)]).toEqual([100n, 5n])
})

it('lets a person back in, and shuts nobody out at once', () => {
  const mine = (...own: Uint8Array[]) => rules(group(1, ...own), { waitMs: 3n * DAY, helpers: group(1, C) }), { l, joint } = shared(mine(A, B)), by = (...signers: Uint8Array[]) => ({ signers })
  expect(l.outcome(change(joint, by(B), mine(B)))).toBe(NOT_DECIDED)
  l.apply(propose(joint, by(B), mine(B)))
  expect(l.outcome(finish(joint, B))).toBe(NOT_YET)
  l.apply(stop(joint, by(A)))
  l.apply(change(joint, by(A, C), mine(A)))
  l.apply(join(joint, by(A), { who: D, weight: 1n }))
  expect(AccountRules.decode(l.state.said(joint.at, RULES_KEY)!)).toEqual(mine(A, D))
  // Both are lost: the friend brings in Bob, and three days later he is
  l.apply(propose(joint, by(C), mine(B)))
  l.now += 3n * DAY
  l.apply(finish(joint, B))
  expect(AccountRules.decode(l.state.said(joint.at, RULES_KEY)!)).toEqual(mine(B))
})

it('never lets recovery helpers speak for the account to other contracts, offers, or issuers', () => {
  const mine = rules(group(1, A), { waitMs: 3n * DAY, helpers: group(1, C) })
  const { l, usd, dollars, joint } = shared(mine)
  // Another treasury where `joint` is the sole member, and an offer owned by `joint`
  const [firmId] = l.apply(pay({ from: A, to: newAccount(account.id, rules(group(1, joint.at))), ...dollars(200n) }))
  const firm = { at: firmId!, program: account.id }
  const offer = terms.aside(under.id, terms.sale({ owner: joint.at, sum: dollars(100n), price: dollars(100n), until: terms.forDays(5) }))
  l.apply(terms.setAside(offer, acting(joint, { signers: [A] })))
  // Helper C tries to attach `stop` (a no-op helpers are allowed to call) to impersonate `joint` via `relies`
  const stopByHelper = stop(joint, { signers: [C] }).asks![0]!
  expect(l.outcome(pay({ from: acting(firm, { accounts: [stopByHelper] }), to: C, ...dollars(50n) }))).toBe('word:not_agreed')
  expect(l.outcome(terms.takeAside(offer, 100n, { taker: joint.at, to: C, by: { accounts: [stopByHelper] } }))).toBe('word:not_agreed')
  // Helper C also cannot define an asset as `joint` or consume `joint`'s `once`
  const forged = l.asset(joint.at, 'forged').definition
  expect(l.outcome({ ...stop(joint, { signers: [C] }), definitions: [forged] })).toBe('resource:issuer_unsigned')
  expect(l.outcome({ ...stop(joint, { signers: [C] }), once: { id: onceId(null, name('stolen').slice(4)), at: joint.at } })).toBe('once:not_by_its_account')
  // While Alice (`own`) CAN still act through `joint` as a member of `firm`
  l.apply(pay({ from: acting(firm, { accounts: [acting(joint, { signers: [A] })] }), to: D, ...dollars(50n) }))
  expect(l.balance(dan, usd)).toBe(50n)
})

it('does not poison an owner transaction with spurious relies when a helper or co-member account is asked earlier without agreeing', () => {
  const s = start(), silent = fresh()
  s.l.apply({ asks: [silent] })
  // `silent` (an obedient account that returns `Agrees::No`) is both a co-member in a 1-of-2 `own` group and a `helper`
  const [guardedId] = s.l.apply(pay({ from: A, to: newAccount(account.id, rules(group(1, A, silent.at), { waitMs: 3n * DAY, helpers: group(1, silent.at) })), ...s.dollars(200n) }))
  const guarded = { at: guardedId!, program: account.id }
  // `silent` is asked before `guarded` and returns `Agrees::No`, yet Alice signs directly for `guarded`: must succeed!
  s.l.apply({
    ...pay({ from: acting(guarded, { signers: [A] }), to: D, ...s.dollars(25n) }),
    asks: [tell(silent.at, {}), acting(guarded, { signers: [A] })],
  })
  expect(s.l.balance(dan, s.usd)).toBe(25n)
  // `say` by Alice when `silent` is asked earlier without agreeing also succeeds
  const w = name('open-word'), plan = openPlan(w, s.l.draw({ ...pay({ from: acting(guarded, {}, { word: w }), to: D, ...s.dollars(10n) }), once: { id: onceId(100, name('p').slice(4)) } }))
  s.l.apply({ asks: [tell(silent.at, {}), ...say(guarded, { signers: [A] }, plan).asks!] })
  expect(s.l.state.said(guarded.at, wordKey(w))).not.toBeNull()
  // `unsay`, `propose`, `stop`, and `finish` all succeed without spurious `relies` poisoning when `silent` is asked earlier
  s.l.apply({ asks: [tell(silent.at, {}), ...unsay(guarded, { signers: [A] }, w).asks!] })
  expect(s.l.state.said(guarded.at, wordKey(w))).toBeNull()
  // Helper-only account where `silent` is the sole `own` member and C is a `helper`: C can propose, stop, and finish even if `silent` is asked earlier returning `Agrees::No`
  const [helpedId] = s.l.apply(pay({ from: A, to: newAccount(account.id, rules(group(1, silent.at), { waitMs: DAY, helpers: group(1, C) })), ...s.dollars(10n) }))
  const helped = { at: helpedId!, program: account.id }
  s.l.apply({ asks: [tell(silent.at, {}), ...propose(helped, { signers: [C] }, rules(group(1, B))).asks!] })
  s.l.apply({ asks: [tell(silent.at, {}), ...stop(helped, { signers: [C] }).asks!] })
  s.l.apply({ asks: [tell(silent.at, {}), ...propose(helped, { signers: [C] }, rules(group(1, B))).asks!] })
  s.l.now += DAY
  s.l.apply({ asks: [tell(silent.at, {}), ...finish(helped, D).asks!] })
  expect(AccountRules.decode(s.l.state.said(helped.at, RULES_KEY)!)).toEqual(rules(group(1, B)))
})

it('refuses passing on an already-expired right and enforces forSigners on bearer key-asset membership', () => {
  const { l, usd, art, dollars, joint } = shared(rules(group(1, A)))
  const expired = name('expired'), child = name('child')
  l.now = 1_000n
  l.apply(decide(joint, { signers: [A] }, { rights: [right(expired, usd.resourceId, B, { total: 50n, depth: 1, untilMs: 2_000n })] }))
  l.now = 2_000n
  expect(l.outcome(passOn(joint, { signers: [B] }, expired, right(child, usd.resourceId, C, { total: 10n })))).toBe(NOT_YET)

  // Bearer key-asset membership MUST honor `forSigners` (Spec 18 §6)
  const [keyedId] = l.apply(pay({ from: A, to: newAccount(account.id, rules(group(1, art.resourceId))), ...dollars(20n) }))
  const keyed = { at: keyedId!, program: account.id }
  const viaBearer = acting(keyed, { keys: [{ holder: B, resourceId: art.resourceId, amount: 1n }] })
  // With `forSigners: []`, Bob's self-transfer of `art` must NOT speak to `keyed`
  expect(l.outcome({ ...pay({ from: { ...viaBearer, forSigners: [] }, to: D, ...dollars(5n) }) })).toBe(NOT_DECIDED)
  // Without hiding Bob, it succeeds
  l.apply(pay({ from: viaBearer, to: D, ...dollars(5n) }))
  expect(l.balance(dan, usd)).toBe(5n)
})

it('merges asks for the same account cleanly and rejects conflicting program, first, maxGives, or forSigners', () => {
  const { l, usd, art, joint } = shared(rules(group(1, A)))
  // Order-insensitive `maxGives` and `forSigners` merge without throwing
  const a1 = { ...acting(joint, { signers: [A] }), maxGives: [{ of: usd.resourceId, max: 10n }, { of: art.resourceId, max: 5n }], forSigners: [A, B] }
  const a2 = { at: joint.at, program: joint.program, input: null, maxGives: [{ of: art.resourceId, max: 5n }, { of: usd.resourceId, max: 10n }], forSigners: [B, A], owes: true }
  const merged = l.draw({ asks: [a1, a2], gives: [{ from: { owner: a1, resourceId: usd.resourceId }, amount: 1n, to: D }] })
  expect(merged.deal.asks).toHaveLength(1)
  // Conflicting `program` throws
  expect(() => l.draw({ asks: [a1, { at: joint.at, program: under.id, input: null }], signers: [A] })).toThrow('two things')
  // Conflicting `first` throws
  const b1 = newAccount(account.id, rules(group(1, A)), { salt: name('s1') })
  const b2 = { ...b1, first: { salt: name('s2'), input: b1.first!.input } }
  expect(() => l.draw({ asks: [b1, b2], signers: [A] })).toThrow('two things')
  // Conflicting `maxGives` or `forSigners` throws
  expect(() => l.draw({ asks: [a1, { at: joint.at, program: joint.program, input: null, maxGives: [{ of: usd.resourceId, max: 9n }] }], signers: [A] })).toThrow('two things')
  expect(() => l.draw({ asks: [a1, { at: joint.at, program: joint.program, input: null, forSigners: [A] }], signers: [A] })).toThrow('two things')
})

it('deduplicates merged reads and rejects cyclic `after` dependencies when drawing a plan', () => {
  const { l, usd, joint } = shared(rules(group(1, A)))
  const readKey = { at: name('other'), key: utf8('k') }
  const a1 = { ...acting(joint, { signers: [A] }), reads: [readKey] }
  const a2 = { ...acting(joint, { signers: [A] }), reads: [readKey] }
  const drawn = l.draw({ asks: [a1, a2], gives: [{ from: { owner: a1, resourceId: usd.resourceId }, amount: 1n, to: D }] })
  expect(drawn.deal.asks).toHaveLength(1)
  expect(drawn.deal.asks[0]!.reads).toHaveLength(1)
  // Cyclic `after` throws clearly instead of silently mis-ordering asks
  const x: { at: Uint8Array; program: Uint8Array; input: null; after?: unknown[] } = { at: name('x'), program: account.id, input: null }
  const y = { at: name('y'), program: account.id, input: null, after: [x] }
  x.after = [y]
  expect(() => l.draw({ asks: [x as never], signers: [A] })).toThrow('cyclic after dependency')
})

it('keeps a deal between two and an arbiter', () => {
  const { l, usd, dollars } = start(), R = ESCROW_RIGHTS, [id] = l.apply(escrow(account.id, A, { buyer: A, seller: B, arbiter: C, ...dollars(100n), deadlineMs: 9n * DAY })), joint = { at: id!, program: account.id }
  const go = (who: Uint8Array, by: Uint8Array, to: Uint8Array) => pay({ from: byRight(joint, { signers: [who] }, usd.resourceId, by), to, ...dollars(100n) })
  expect([l.outcome(go(A, R.release, B)), l.outcome(go(C, R.award, B)), l.outcome(go(B, R.refund, A))]).toEqual(['accepted', 'accepted', 'accepted'])
  expect([l.outcome(go(B, R.release, B)), l.outcome(go(C, R.award, C)), l.outcome(go(D, R.expire, A)), l.outcome(pay({ from: acting(joint, { signers: [A] }), to: A, ...dollars(1n) }))]).toEqual([NOT_DECIDED, NO_RIGHT, NOT_YET, NOT_DECIDED])
  l.now = 9n * DAY
  expect([l.outcome(go(A, R.release, B)), l.outcome(go(D, R.expire, A))]).toEqual([NOT_YET, 'accepted'])
  // Anybody may send the money back, and nobody can make it pay the buyer for something of theirs
  expect(asAPrice(l, go(D, R.expire, A), alice, usd.resourceId)).toEqual(['accepted', 'deal:underpaid'])
})

it('trades in a pool, for a person and for an account', () => {
  const { l, usd, art, dollars, joint } = shared(rules(group(2, A, B)), {}), [id] = l.apply(newPool(market.id, A)), pool = { at: id!, program: market.id }, share = l.asset(pool.at, 'share')
  const book = () => PoolBook.decode(l.state.said(pool.at, BOOK_KEY)!)
  l.apply(openPool(pool, share, A, [dollars(400n), { resourceId: art.resourceId, amount: 400n }]))
  const shares = l.balance(alice, share)
  expect(l.outcome(trade(pool, book(), B, 0, 100n, 90n))).toBe('no:4')
  l.apply(trade(pool, book(), B, 0, 100n, 70n))
  expect(l.balance(bob, art)).toBe(1_079n)
  l.apply(trade(pool, book(), acting(joint, { signers: [A, B] }), 0, 100n, 50n))
  expect([l.balance(joint.at, usd), l.balance(joint.at, art) > 50n]).toEqual([400n, true])
  l.apply(leavePool(pool, book(), A, shares))
  expect([l.balance(pool.at, usd), l.balance(pool.at, art)]).toEqual([0n, 0n])
  // Money set aside for somebody by an account
  const carols = terms.aside(under.id, terms.said({ owner: joint.at, of: dollars(0n).resourceId, amount: 40n, takers: [C], until: terms.untilMs(5n * DAY) }))
  l.apply(terms.setAside(carols, acting(joint, { signers: [A, B] })))
  l.apply(terms.takeAside(carols, 15n, { taker: C, by: { signers: [C] } }))
  expect([l.balance(carol, usd), lot(l, carols).has]).toEqual([15n, 25n])
})

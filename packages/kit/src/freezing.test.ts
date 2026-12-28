import { equalBytes, onceId, sha256, unitAsset, utf8 } from '@chronolog-ledger/core'
import { expect, it } from 'vitest'
import { acting, group, newAccount, rules } from './account.js'
import { pay } from './accounts.js'
import { freeze, release } from './assets.js'
import type { IntentPlan, Contract } from './intent.js'
import * as terms from './terms.js'
import { program, TestLedger, testSigner } from './testing.js'

const [alice, bob, carol, dan] = ['alice', 'bob', 'carol', 'dan'].map(testSigner) as [ReturnType<typeof testSigner>, ReturnType<typeof testSigner>, ReturnType<typeof testSigner>, ReturnType<typeof testSigner>]
const A = alice.principalId, B = bob.principalId, C = carol.principalId, D = dan.principalId, DAY = 86_400_000n
const account = program('account'), under = program('terms'), why = sha256(utf8('An order of 3 May. Objections go to the court.'))

/** Alice issues notes and tickets. Two of an account's three members can freeze what others have of them. */
function start() {
  const signers = [alice, bob, carol, dan], bare = new TestLedger(signers)
  const [board] = bare.apply(newAccountPlan()) as [Uint8Array]
  const note = bare.asset(alice, 'note', { freezer: board }), ticket = bare.asset(alice, 'ticket', { freezer: board, kind: 'non-fungible' }), usd = bare.asset(alice, 'usd'), seat = sha256(utf8('seat 1'))
  const l = new TestLedger(signers, { assets: [note, ticket, usd], accounts: [{ owner: B, resourceId: note.resourceId, amount: 100n }, { owner: C, resourceId: usd.resourceId, amount: 100n }, { owner: B, resourceId: ticket.resourceId, unit: seat, amount: 1n }] })
  expect(l.apply(newAccountPlan())).toEqual([board])
  const joint = { at: board, program: account.id } satisfies Contract, deciding = (...who: Uint8Array[]) => acting(joint, { signers: who })
  const isFrozen = (owner: Uint8Array, resourceId: Uint8Array) => l.state.askRules(l.rules, [{ kind: 'frozen', owner, resourceId }])[0]
  return { l, note, ticket, seat, usd, deciding, isFrozen }
}
/** The same account on every ledger that carries this out. */
const newAccountPlan = (): IntentPlan => ({ asks: [newAccount(account.id, rules(group(2, A, C, D)), { salt: sha256(utf8('the board')) })], signers: [A], once: { id: onceId(null, sha256(utf8('the board')).slice(4)) } })

it('freezes what somebody has on the word of an account of several people, and releases it', () => {
  const { l, note, deciding, isFrozen } = start(), n = note.resourceId, of = [{ owner: B, resourceId: n, reason: why }], pays = pay({ from: B, to: D, resourceId: n, amount: 10n })
  expect(isFrozen(B, n)).toBeNull()
  expect(l.outcome(freeze(of, A))).toBe('freeze:not_allowed')
  expect(l.outcome(freeze(of, deciding(A)))).toBe('no:3')
  l.apply(pays)
  l.apply(freeze(of, deciding(A, C)))
  expect(isFrozen(B, n)).toMatchObject({ owner: B, resourceId: n, reason: why })
  expect(l.outcome(pays)).toBe('asset:frozen')
  // Those who freeze can't take it either
  const taking = l.draw({ asks: [deciding(A, C)], gives: [{ from: { owner: B, resourceId: n }, amount: 1n, to: A }] })
  expect(l.enters({ ...taking, deal: { ...taking.deal, signers: taking.deal.signers.filter(s => !equalBytes(s, B)) } })).toBe('intent:no_say')
  l.apply(pay({ from: D, to: B, resourceId: n, amount: 10n }))
  l.apply(release(of, deciding(C, D)))
  l.apply(pays)
  expect([isFrozen(B, n), l.balance(bob, note)]).toEqual([null, 90n])
})

it('leaves what was set aside before until that account is frozen too, and freezes one unit alone', () => {
  const { l, note, ticket, seat, usd, deciding, isFrozen } = start(), n = note.resourceId
  const sold = terms.sale({ owner: B, sum: { resourceId: n, amount: 20n }, price: { resourceId: usd.resourceId, amount: 40n }, per: 20n, until: terms.untilMs(9n * DAY) })
  const offer = (name: string) => { const a = terms.aside(under.id, sold, sha256(utf8(name))); return { a, set: terms.setAside(a, B) } }
  const byCarol = (a: terms.Aside, n: bigint) => terms.takeAside(a, n, { taker: C, by: { signers: [C] } })
  const first = offer('first'), again = offer('again')
  l.apply(first.set)
  l.apply(byCarol(first.a, 20n))
  l.apply(again.set)
  l.apply(freeze([{ owner: B, resourceId: n, reason: why }, { owner: B, resourceId: ticket.resourceId, unit: seat, reason: why }], deciding(A, D)))
  // Bob can't set aside any more. What lay there before goes on, until its own account is frozen
  expect(l.outcome(offer('too late').set)).toBe('asset:frozen')
  expect(l.outcome(byCarol(again.a, 20n))).toBe('accepted')
  l.apply(freeze([{ owner: again.a.at, resourceId: n, reason: why }], deciding(A, D)))
  expect(l.outcome(byCarol(again.a, 20n))).toBe('asset:frozen')
  expect(l.outcome(terms.takeAside(again.a, 20n, { taker: B, by: { signers: [B] } }))).toBe('asset:frozen')
  const one = unitAsset(ticket.resourceId, seat)
  expect(isFrozen(B, one)).not.toBeNull()
  expect(l.outcome(pay({ from: B, to: C, resourceId: one, amount: 1n }))).toBe('asset:frozen')
  l.apply(release([{ owner: B, resourceId: ticket.resourceId, unit: seat, reason: why }], deciding(A, D)))
  l.apply(pay({ from: B, to: C, resourceId: one, amount: 1n }))
})

import { onceId, rowId, sha256, txId, unitAsset, utf8 } from '@chronolog-ledger/core'
import { expect, it } from 'vitest'
import { acting, group, newAccount, rules } from './account.js'
import { pay } from './accounts.js'
import { freeze, release } from './assets.js'
import { buildIntent, type IntentPlan, type Thing } from './intent.js'
import { sell, takeFrom, untilDay } from './rows.js'
import { program, TestLedger, testSigner } from './testing.js'

const [alice, bob, carol, dan] = ['alice', 'bob', 'carol', 'dan'].map(testSigner) as [ReturnType<typeof testSigner>, ReturnType<typeof testSigner>, ReturnType<typeof testSigner>, ReturnType<typeof testSigner>]
const A = alice.principalId, B = bob.principalId, C = carol.principalId, D = dan.principalId, DAY = 86_400_000n
const account = program('account'), why = sha256(utf8('An order of 3 May. Objections go to the court.'))

/** Alice issues notes and tickets. Two of an account's three members can freeze what others have of them. */
function start() {
  const signers = [alice, bob, carol, dan], bare = new TestLedger(signers, { programs: [account.bytes] })
  const [board] = bare.apply(newAccountPlan()) as [Uint8Array]
  const note = bare.asset(alice, 'note', { freezer: board }), ticket = bare.asset(alice, 'ticket', { freezer: board, kind: 'non-fungible' }), usd = bare.asset(alice, 'usd'), seat = sha256(utf8('seat 1'))
  const l = new TestLedger(signers, { programs: [account.bytes], assets: [note, ticket, usd], accounts: [{ owner: B, resourceId: note.resourceId, amount: 100n }, { owner: C, resourceId: usd.resourceId, amount: 100n }, { owner: B, resourceId: ticket.resourceId, unit: seat, amount: 1n }] })
  expect(l.apply(newAccountPlan())).toEqual([board])
  const at = { thing: board, program: account.id } satisfies Thing, deciding = (...who: Uint8Array[]) => acting(at, { signers: who })
  const isFrozen = (owner: Uint8Array, resourceId: Uint8Array) => l.state.ask(l.rules, [{ kind: 'frozen', owner, resourceId }])[0]
  const lay = (plan: IntentPlan) => { const t = l.transaction(plan), id = rowId(txId(t.intent.body), 0); l.submit(t); return { rowId: id, row: l.state.lying(id)! } }
  return { l, note, ticket, seat, usd, deciding, isFrozen, lay }
}
/** The same account on every ledger that carries this out. */
const newAccountPlan = (): IntentPlan => ({ asks: [newAccount(account.id, rules(group(2, A, C, D)))], signers: [A], once: { id: onceId(null, sha256(utf8('the board')).slice(4)) } })

it('freezes what somebody has on the word of an account of several people, and releases it', () => {
  const { l, note, deciding, isFrozen } = start(), n = note.resourceId, of = [{ owner: B, resourceId: n, reason: why }], pays = pay({ from: B, to: D, resourceId: n, amount: 10n })
  expect(isFrozen(B, n)).toBeNull()
  expect(l.outcome(freeze(of, A))).toBe('freeze:not_allowed')
  expect(l.outcome(freeze(of, deciding(A)))).toBe('ask:no(3)')
  l.apply(pays)
  l.apply(freeze(of, deciding(A, C)))
  expect(isFrozen(B, n)).toMatchObject({ owner: B, resourceId: n, reason: why })
  expect(l.outcome(pays)).toBe('asset:frozen')
  // Those who freeze can't take it either
  expect(l.outcome({ takes: [{ from: { owner: B, resourceId: n }, amount: 1n, to: A, by: deciding(A, C) }] })).not.toBe('accepted')
  l.apply(pay({ from: D, to: B, resourceId: n, amount: 10n }))
  l.apply(release(of, deciding(C, D)))
  l.apply(pays)
  expect([isFrozen(B, n), l.balance(bob, note)]).toEqual([null, 90n])
})

it('stops an offer that lies there, and freezes one unit alone', () => {
  const { l, note, ticket, seat, usd, deciding, isFrozen, lay } = start(), sold = sell({ from: B, sum: { resourceId: note.resourceId, amount: 20n }, price: { resourceId: usd.resourceId, amount: 40n }, until: untilDay(9n * DAY) })
  const lying = lay(sold)
  l.apply(takeFrom(lying, 20n, C))
  const again = lay(sold)
  l.apply(freeze([{ owner: B, resourceId: note.resourceId, reason: why }, { owner: B, resourceId: ticket.resourceId, unit: seat, reason: why }], deciding(A, D)))
  expect(l.outcome(takeFrom(again, 20n, C))).toBe('asset:frozen')
  const one = unitAsset(ticket.resourceId, seat)
  expect(isFrozen(B, one)).not.toBeNull()
  expect(l.outcome(pay({ from: B, to: C, resourceId: one, amount: 1n }))).toBe('asset:frozen')
  l.apply(release([{ owner: B, resourceId: ticket.resourceId, unit: seat, reason: why }], deciding(A, D)))
  l.apply(pay({ from: B, to: C, resourceId: one, amount: 1n }))
})

it('says whose a row is only where that matters, and asks for it there', () => {
  const { l, note, usd } = start(), row = sha256(utf8('row')), from = (resourceId: Uint8Array, owner?: Uint8Array) => buildIntent(l.ref, { takes: [{ from: { rowId: row, resourceId, ...owner && { owner } }, amount: 1n, to: C, by: C }], once: { id: onceId(null, row.slice(4)) } }, C)
  expect(from(note.resourceId, B).holders).toEqual([{ owner: B, resourceId: note.resourceId }])
  expect(() => from(note.resourceId)).toThrow(/whose the row is/u)
  expect(from(usd.resourceId).holders).toEqual([])
})

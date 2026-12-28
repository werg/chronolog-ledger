import { expect, it } from 'vitest'
import { decodeBookAnswers, encodeBookQuestions, encodeLedgerCbor, onceId, sha256, toCbor, toHex, unitAsset, utf8, type BookQuestion } from '@chronolog-ledger/core'
import { topic } from '@chronolog-ledger/ledger-program/world'
import { idOf } from './intent.js'
import { AccountRules, group, newAccount, noteKey, rules, RULES_KEY } from './account.js'
import * as terms from './terms.js'
import { program, TestLedger, testSigner } from './testing.js'

const alice = testSigner('alice'), bob = testSigner('bob'), carol = testSigner('carol'), dave = testSigner('dave'), nobody = sha256(utf8('nobody'))

it('tells what a ledger holds, by the program every replica runs', () => {
  const account = program('account'), l = new TestLedger([alice, bob, carol, dave]), usd = l.asset(alice, 'usd'), art = l.asset(alice, 'art', { kind: 'non-fungible' }), unit = sha256(utf8('unit'))
  const A = alice.principalId, B = bob.principalId, C = carol.principalId, ask = <const Q extends readonly BookQuestion[]>(...questions: Q) => l.state.askBook(l.rules, questions)
  const minute = Number(l.now / 60_000n), first = onceId(minute + 5, sha256(utf8('first')).slice(4))
  const once = { kind: 'mark', topic: topic('account', A), mark: { kind: 'once', onceId: first } } as const, unitMade = (unit: Uint8Array) => ({ kind: 'mark', topic: topic('supply', art.resourceId), mark: { kind: 'unit', unit } }) as const
  const own = rules(group(1, A)), begins = newAccount(account.id, own, { notes: { deed: utf8('a house') } }), made = (amount: bigint, to: Uint8Array) => ({ from: { supply: usd.resourceId, by: A }, amount, to })
  const t = l.sign({ asks: [begins], once: { id: first, at: A }, definitions: [usd.definition, art.definition], gives: [made(100n, A), made(50n, B), { from: { supply: art.resourceId, unit, by: A }, amount: 1n, to: B }] })
  expect(ask(once, { kind: 'resource', resourceId: usd.resourceId })).toEqual([{ mark: null, known: true }, null])
  const [deeds] = l.submit(t) as [Uint8Array]

  expect(ask({ kind: 'balance', owner: B, resourceId: usd.resourceId }, { kind: 'balance', owner: C, resourceId: usd.resourceId }, { kind: 'balance', owner: B, resourceId: unitAsset(art.resourceId, unit) }, once, unitMade(unit), unitMade(nobody)))
    .toEqual([50n, 0n, 1n, ...[1, 2].map(() => ({ mark: { txId: idOf(t) }, known: true })), { mark: null, known: true }])
  expect(ask({ kind: 'resource', resourceId: usd.resourceId })[0]).toEqual({ definition: usd.definition, supply: { totalMinted: 150n, totalBurned: 0n, circulating: 150n } })
  expect(ask({ kind: 'limits' })[0]).toMatchObject({ maxFuel: l.ref.maxFuel, bounds: { asks: 16n, partBytes: 1_048_576n } })
  // An account with a program: which one, and what stands in its state
  const said = (account: Uint8Array, rowKey: Uint8Array) => ({ kind: 'state', account, rowKey }) as const, [rulesOfIt, deed, ...none] = ask(said(deeds, RULES_KEY), said(deeds, noteKey('deed')), said(deeds, noteKey('will')), said(A, RULES_KEY))
  expect([l.state.programOf(deeds), AccountRules.decode(rulesOfIt!), deed, none]).toEqual([account.id, own, utf8('a house'), [null, null]])

  // Half of Bob's money, set aside for two days: a state like any other, and a balance of its account
  const held = terms.aside(program('terms').id, terms.said({ owner: B, of: usd.resourceId, amount: 25n, to: B, until: terms.forDays(2) })), mine = { owner: B, resourceId: usd.resourceId }
  const at = l.now
  l.apply(terms.setAside(held, B))
  l.apply(terms.takeAside(held, 5n, { taker: B, to: C, by: { signers: [B] } }))
  const [kept, noneKept, ...balances] = ask(said(held.at, terms.TERMS_KEY), said(nobody, terms.TERMS_KEY), { kind: 'balance', ...mine, owner: held.at }, { kind: 'balance', ...mine }, { kind: 'balance', ...mine, owner: C })
  expect([terms.Kept.decode(kept!), noneKept, balances]).toEqual([{ used: { all: 5n, latest: 0n, period: 0n }, terms: held.terms, untilMs: at + 2n * terms.DAY_MS }, null, [20n, 25n, 5n]])

  // Once the marks of its time are gone, nobody can tell from the state whether it was carried out
  l.now += 70n * 24n * 60n * 60_000n
  l.apply({ signers: [A], once: { id: onceId(Number(l.now / 60_000n) + 5, new Uint8Array(28)) } })
  expect(ask(once)).toEqual([{ mark: null, known: false }])
})
it('reads no other answers than those', () => {
  const asks = [{ kind: 'balance', owner: nobody, resourceId: nobody }, { kind: 'mark', topic: topic('account', nobody), mark: { kind: 'unit', unit: nobody } }] as const, none = { mark: null, known: true }, said = (...x: unknown[]) => encodeLedgerCbor(toCbor(x))
  expect(toHex(encodeBookQuestions([{ kind: 'limits' }]))).toBe('81a1646b696e64666c696d697473')
  for (const bad of [said(), said(1), said(new Uint8Array(32)), said(new Uint8Array(32), none, null), said(null, none), said(new Uint8Array(32), null), said(new Uint8Array(31), none)]) expect(() => decodeBookAnswers(asks, bad)).toThrow()
  expect(decodeBookAnswers(asks, said(new Uint8Array(32), none))).toEqual([0n, none])
})

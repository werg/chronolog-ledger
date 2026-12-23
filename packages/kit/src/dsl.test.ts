import { expect, it } from 'vitest'
import { u256ToBytes } from '@chronolog-ledger/core'
import { recordTy, U256Ty, UnitTy, vec } from '@chronolog-ledger/crl-ref'
import { judgedBy, UNIT, wire } from './codec.js'
import { predicate, reject, rules, total, tx, u256 } from './dsl.js'
import { TestLedger, testSigner } from './testing.js'

const alice = testSigner('alice')
it('says of a sum that it is none where a program could not hold it, and leaves nothing out', () => {
  const all = (1n << 256n) - 1n, shares = predicate(recordTy({ shares: vec(U256Ty, 4) }), UnitTy, d => tx.target.cases({
    OutputInit: () => total(d.get('shares'), x => x).match(reject(1), sum => rules([sum.eq(u256(all)), 2])) }, reject(3)))
  const l = new TestLedger([alice]), take = (...of: bigint[]) => l.outcome({ signers: [alice.principalId], programs: [shares.program],
    outputs: [{ ownership: judgedBy(shares.ref), datum: wire({ shares: of.map(u256ToBytes) }), redeemer: UNIT }] })
  l.programs = 'open'
  expect([take(all), take(all - 1n, 1n), take(0n, all, 0n)]).toEqual(['accepted', 'accepted', 'accepted'])
  expect([take(all, 1n), take(1n, all), take(all, all, 5n), take(1n << 255n, 1n << 255n)]).toEqual(Array(4).fill('predicate:rejected(1)'))
  expect(take(5n)).toBe('predicate:rejected(2)')
})

import { sha256, utf8 } from '@chronolog-ledger/core'
import { expect, it } from 'vitest'
import { approve, group, newAccount, rules } from './account.js'
import { recordResult, resultAt } from './results.js'
import { program, TestLedger, testSigner } from './testing.js'

const [alice, bob, carol] = [testSigner('alice'), testSigner('bob'), testSigner('carol')], run = sha256(utf8('a long computation')), right = sha256(utf8('what it gives')), wrong = sha256(utf8('something else'))

it('keeps what two of three checkers found, each by themselves', () => {
  const account = program('account'), [A, B, C] = [alice, bob, carol].map(s => s.principalId) as [Uint8Array, Uint8Array, Uint8Array]
  const l = new TestLedger([alice, bob, carol])
  const [thing] = l.apply({ asks: [newAccount(account.id, rules(group(2, A, B, C)))], signers: [A] }), checkers = { thing: thing!, program: account.id }
  const at = resultAt(checkers, run), stands = () => l.state.said(at.at, at.key)
  // Nobody can say it alone, nor with a word that was given for another result
  expect(l.outcome(recordResult(checkers, { signers: [A] }, run, right))).toBe('no:3')
  const said = (who: typeof alice, output: Uint8Array) => approve(l.ref, l.draw(recordResult(checkers, { signers: [who.principalId] }, run, output)), who)
  expect(l.outcome({ ...recordResult(checkers, { signers: [B] }, run, right), statements: [said(carol, wrong)] })).toBe('no:3')
  expect(stands()).toBeNull()
  l.apply({ ...recordResult(checkers, { signers: [B] }, run, right), statements: [said(alice, right)] })
  expect(stands()).toEqual(right)
  // Once
  expect(l.outcome(recordResult(checkers, { signers: [A, C] }, run, right))).toBe('once:done')
})

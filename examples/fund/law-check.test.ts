// What a checker does before saying that a strategy keeps the fund's law, with the real checker: from the law's file and the author's proof, to the very verdict that
// the other suites take from `proved/fund.json`.
import { describe, expect, it } from 'vitest'
import { checkClaim, checkerOf, readLaw } from '@chronolog/proof-checker'
import { contentRef } from '@chronolog-ledger/core'
import { program } from '@chronolog-ledger/kit/testing'
import { lawOf, proved, provedStrategy } from './strategies.js'

const law = readLaw(proved('fund.law')), checker = checkerOf(law)
const ask = (contract: Uint8Array, proof: Uint8Array) => checkClaim({ ...law, checker, contract, proof })

describe('the fund\'s law, asked with the real checker', () => {
  it('is the one that the fund names, with what this repository puts around a strategy', () => {
    expect(lawOf(law.spec)).toEqual(provedStrategy('strategy').law)
    expect([contentRef(new Uint8Array(law.shell!)), law.exit]).toEqual([program('strategy').id, null])
  })
  it.each(['strategy', 'heap_terms'])('lets %s in, with the same marks as before', name => {
    const it = provedStrategy(name), { status, fuel, reason, module, proof, marks, verdict } = ask(it.bytes, proved(`${name}.proof`))
    expect([verdict, status, reason], reason).toEqual(['passed', 0, ''])
    expect([module, proof, marks].map(x => new Uint8Array(x!))).toEqual([it.module, it.proof, it.marks])
    expect(fuel).toBeGreaterThan(0n)
  })
  it('refuses a proof about another program, and one that is put behind a program it is not about', () => {
    const [mine, others] = [proved('strategy.proof'), proved('heap_terms.proof')], size = (it: Uint8Array) => 4 + new DataView(it.buffer, it.byteOffset).getUint32(0, true)
    expect(ask(provedStrategy('strategy').bytes, others)).toMatchObject({ verdict: 'refused', reason: 'the proof is about another contract', marks: null })
    const mixed = new Uint8Array([...mine.subarray(0, size(mine)), ...others.subarray(size(others))])
    expect(ask(provedStrategy('strategy').bytes, mixed)).toMatchObject({ verdict: 'refused', reason: 'it isn\'t proved', marks: null })
  })
})

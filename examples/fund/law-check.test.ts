// What a member does before saying that a strategy keeps the fund's law, with the real checker: from the law's file and the author's proof, to the very verdict that
// the other suites take from `proved/fund.json`.
import { describe, expect, it } from 'vitest'
import { checkClaim, checkerOf, readLaw } from '@chronolog/proof-checker'
import { contentRef } from '@chronolog-ledger/core'
import { lawsSpecHash, readLawsSpec } from '@chronolog-ledger/kit'
import { program } from '@chronolog-ledger/kit/testing'
import { proved, provedFund } from './strategies.js'

const law = readLaw(proved('fund.law')), checker = checkerOf(law)
const ask = (contract: Uint8Array, proof: Uint8Array) => checkClaim({ ...law, checker, contract, proof })

describe('the fund\'s law, asked with the real checker', () => {
  it('is the one that the ledger names, with the owner\'s contracts of this repository', () => {
    expect(lawsSpecHash(readLawsSpec(law.spec))).toEqual(lawsSpecHash(provedFund('strategy').law))
    expect([law.shell, law.exit].map(it => contentRef(new Uint8Array(it!)))).toEqual([program('fund').id, program('fund_exit').id])
  })
  it.each(['strategy', 'heap_terms'])('lets %s in, with the same marks as before', name => {
    const { bytes, verdict } = provedFund(name), { status, fuel, reason, module, proof, marks, ...said } = ask(bytes, proved(`${name}.proof`))
    expect([said.verdict, status, reason], reason).toEqual(['passed', 0, ''])
    expect([module, proof, marks].map(it => new Uint8Array(it!))).toEqual([verdict.module, verdict.proof, verdict.marks])
    expect(fuel).toBeGreaterThan(0n)
  })
  it('refuses a proof about another contract, and one that is put behind a program it is not about', () => {
    const [mine, others] = [proved('strategy.proof'), proved('heap_terms.proof')], size = (it: Uint8Array) => 4 + new DataView(it.buffer, it.byteOffset).getUint32(0, true)
    expect(ask(provedFund('strategy').bytes, others)).toMatchObject({ verdict: 'refused', reason: 'the proof is about another contract', marks: null })
    const mixed = new Uint8Array([...mine.subarray(0, size(mine)), ...others.subarray(size(others))])
    expect(ask(provedFund('strategy').bytes, mixed)).toMatchObject({ verdict: 'refused', reason: 'it isn\'t proved', marks: null })
  })
})

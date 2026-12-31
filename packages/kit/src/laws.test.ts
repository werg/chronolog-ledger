import { describe, expect, it } from 'vitest'
import { accountId, equalBytes, toHex, type First } from '@chronolog-ledger/core'
import { accountHasLaw, lawBytes, rattleLawToSpec } from './laws.js'

describe('kit laws helpers (packages/kit/src/laws.ts)', () => {
  const checker = '11'.repeat(32)
  const shell = '22'.repeat(32)
  const lawHex = '33'.repeat(32)

  it('converts a valid Rattle LawSpec into Chronolog LawSpec', () => {
    const spec = rattleLawToSpec({ checker, shell, statement: 'Wasm.Promise.FileKeeps Passes {file}' })
    expect(spec).toEqual({
      checker,
      asks: ['Wasm.Promise.FileKeeps Passes ', ''],
      shell,
      of: 'answer',
    })
    expect(rattleLawToSpec({ checker, shell: null, statement: 'A {file} B' }, 'whole')).toEqual({
      checker,
      asks: ['A ', ' B'],
      shell: null,
      of: 'whole',
    })
  })

  it('rejects malformed Rattle LawSpecs and law ids', () => {
    expect(() => rattleLawToSpec({ checker: 'bad', shell: null, statement: '{file}' })).toThrow('LAW_INVALID')
    expect(() => rattleLawToSpec({ checker, shell: 'short', statement: '{file}' })).toThrow('LAW_INVALID')
    expect(() => rattleLawToSpec({ checker, shell: null, statement: 'no placeholder' })).toThrow('LAW_INVALID')
    expect(() => rattleLawToSpec({ checker, shell: null, statement: '{file} and {file}' })).toThrow('LAW_INVALID')
    expect(() => lawBytes('not-hex')).toThrow('LAW_ID_INVALID')
    expect(toHex(lawBytes(lawHex))).toBe(lawHex)
  })

  it('verifies the id → First → program → law chain (Spec 28 §13.9)', () => {
    const first: First = {
      program: new Uint8Array(32).fill(0xaa),
      salt: new Uint8Array(32).fill(0xbb),
      input: new Uint8Array([1, 2, 3]),
    }
    const at = accountId(first)
    const shown = accountHasLaw(at, first, lawHex, (p, l) => equalBytes(p, first.program) && toHex(l) === lawHex)
    expect(shown.kept).toBe(true)
    expect(equalBytes(shown.program, first.program)).toBe(true)

    const notShown = accountHasLaw(at, first, lawHex, () => false)
    expect(notShown.kept).toBe(false)

    // Mismatched First (attacker tries to pass a different program for `at`) throws immediately
    const forged: First = { ...first, program: new Uint8Array(32).fill(0xcc) }
    expect(() => accountHasLaw(at, forged, lawHex, () => true)).toThrow('ACCOUNT_FIRST_MISMATCH')
  })
})

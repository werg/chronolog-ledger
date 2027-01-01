import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import {
  defaultProvedReviewGuardWasm,
  ProvedReviewGuardWasm,
  REVIEW_GUARD_WASM_SHA256,
} from './review-guard-wasm.js'
import { embeddedReviewGuardWasmBytes } from './review-guard-wasm-bytes.js'

describe('Rattle-proved Wasm-byte guards (zero imports, zero axioms, zero rustc/Dafny TCB)', () => {
  it('verifies review-guard.wasm bytes match disk artifact, pins SHA-256, and exhaustively matches fail-closed spec', () => {
    const onDisk = new Uint8Array(readFileSync(new URL('../wasm/review-guard.wasm', import.meta.url)))
    const embedded = embeddedReviewGuardWasmBytes()
    expect(embedded).toEqual(onDisk)

    // Tampering 1 byte is rejected before instantiation
    const tampered = new Uint8Array(embedded)
    tampered[tampered.length - 1]! ^= 1
    expect(() => ProvedReviewGuardWasm.fromBytes(tampered)).toThrow(REVIEW_GUARD_WASM_SHA256)

    const guard = defaultProvedReviewGuardWasm()
    for (const isKnownProgram of [false, true]) {
      for (const hasPinnedLaws of [false, true]) {
        for (const hasMaxGives of [false, true]) {
          for (const termsAmbiguous of [false, true]) {
            for (const otherConcerns of [0, 1]) {
              for (const hiddenOutgoingCount of [0, 1]) {
                for (const exceedsCap of [false, true]) {
                  for (const allLinesShown of [false, true]) {
                    const expected =
                      (isKnownProgram || (hasPinnedLaws && hasMaxGives)) &&
                      !termsAmbiguous &&
                      otherConcerns === 0 &&
                      hiddenOutgoingCount === 0 &&
                      !exceedsCap &&
                      allLinesShown
                        ? 'allow'
                        : 'refuse'
                    expect(
                      guard.decide({
                        isKnownProgram, hasPinnedLaws, hasMaxGives, termsAmbiguous,
                        otherConcerns, hiddenOutgoingCount, exceedsCap, allLinesShown,
                      }),
                    ).toBe(expected)
                  }
                }
              }
            }
          }
        }
      }
    }
  })
})

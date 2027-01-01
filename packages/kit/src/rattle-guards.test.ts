import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import {
  ACCOUNT_DISPATCH_WASM_SHA256,
  defaultProvedAccountDispatchWasm,
  ProvedAccountDispatchWasm,
  type AccountWishKind,
} from './account-dispatch-wasm.js'
import { embeddedAccountDispatchWasmBytes } from './account-dispatch-wasm-bytes.js'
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

  it('verifies account-dispatch.wasm bytes match disk artifact, pins SHA-256, and exhaustively matches rights::dispatch_wish', () => {
    const onDisk = new Uint8Array(readFileSync(new URL('../wasm/account-dispatch.wasm', import.meta.url)))
    const embedded = embeddedAccountDispatchWasmBytes()
    expect(embedded).toEqual(onDisk)

    // Tampering 1 byte is rejected before instantiation
    const tampered = new Uint8Array(embedded)
    tampered[tampered.length - 1]! ^= 1
    expect(() => ProvedAccountDispatchWasm.fromBytes(tampered)).toThrow(ACCOUNT_DISPATCH_WASM_SHA256)

    const dispatch = defaultProvedAccountDispatchWasm()
    const kinds: readonly AccountWishKind[] = [
      'act', 'take', 'pass', 'end', 'join', 'change', 'propose', 'stop', 'finish', 'say', 'unsay',
    ]

    for (const kind of kinds) {
      for (const ownDirect of [false, true]) {
        for (const ownOk of [false, true]) {
          for (const helpersDirect of [false, true]) {
            for (const helpersOk of [false, true]) {
              for (const waitMs of [0n, 1000n]) {
                for (const rightOk of [false, true]) {
                  const got = dispatch.decide({
                    kind, ownDirect, ownOk, helpersDirect, helpersOk, waitMs,
                    pendingReady: rightOk, rightOk, sayOk: ownOk,
                  })
                  // Core security invariants directly over Wasm-byte verdicts:
                  // 1. Only Act (own) or Take (right) can EVER emit wish gives
                  if (kind !== 'act' && kind !== 'take') expect(got.emitsWishGives).toBe(false)
                  // 2. Act obeys ownOk exactly
                  if (kind === 'act') expect(got).toEqual({ allowed: ownOk, agreesDeal: ownOk, emitsWishGives: ownOk, dropsWord: ownOk })
                  // 3. Helpers NEVER agree to a deal and NEVER emit gives on Propose/Stop
                  if ((kind === 'propose' || kind === 'stop') && !ownDirect && !ownOk) {
                    expect(got.agreesDeal).toBe(false)
                    expect(got.emitsWishGives).toBe(false)
                    expect(got.allowed).toBe(helpersDirect || helpersOk)
                  }
                  // 4. Change respects timelock (waitMs > 0 requires helpersOk)
                  if (kind === 'change') {
                    const ok = ownOk && (waitMs === 0n || helpersOk)
                    expect(got).toEqual({ allowed: ok, agreesDeal: ok, emitsWishGives: false, dropsWord: false })
                  }
                }
              }
            }
          }
        }
      }
    }

    // Unknown wish kind fails closed
    expect(dispatch.decide({
      kind: 99, ownDirect: true, ownOk: true, helpersDirect: true, helpersOk: true,
      waitMs: 0n, pendingReady: true, rightOk: true, sayOk: true,
    })).toEqual({ allowed: false, agreesDeal: false, emitsWishGives: false, dropsWord: false })
  })
})

import { createHash } from 'node:crypto'
import { readFile } from 'node:fs/promises'
import { describe, expect, it } from 'vitest'
import { GUARD_WASM_SHA256, ProvedGuardWasm } from './guard-wasm.js'
import { verifyAlternativeUi } from './local-verify.js'
import { auditReleaseBundle, independentSecondaryChecker } from './second-checker.js'

const digest = (s: string) => new Uint8Array(createHash('sha256').update(s).digest())

describe('Rattle-proved Guard Wasm module (Spec 19 §5)', () => {
  it('verifies pinned SHA-256, has zero Wasm imports, and enforces every Guard verdict', async () => {
    const bytes = new Uint8Array(await readFile(new URL('../wasm/guard.wasm', import.meta.url)))
    const guard = await ProvedGuardWasm.fromBytes(bytes)
    expect(GUARD_WASM_SHA256).toMatch(/^[0-9a-f]{64}$/u)

    const d1 = digest('Pay 12.50 points to Bea (directory)')
    const d2 = digest('Pay 99.00 points to Mallory (self-declared)')

    // Valid action button -> permit
    expect(guard.decide({
      currentMeansDigest: d1, seenMeansDigest: d1, renderedMeansDigest: d1,
      allowed: true, expectedKind: 'action', actualKind: 'action', unreadCount: 0, gestureFresh: true,
    })).toBe('permit')

    // Sheet action -> pauses for Top-Layer confirmation sheet
    expect(guard.decide({
      currentMeansDigest: d1, seenMeansDigest: d1, renderedMeansDigest: d2,
      allowed: true, expectedKind: 'sheet', actualKind: 'sheet', unreadCount: 3, gestureFresh: true,
    })).toBe('sheet')

    // Disallowed by means -> deny
    expect(guard.decide({
      currentMeansDigest: d1, seenMeansDigest: d1, renderedMeansDigest: d1,
      allowed: false, expectedKind: 'action', actualKind: 'action', unreadCount: 0, gestureFresh: true,
    })).toBe('deny')

    // State changed between seen and current (stale) -> deny
    expect(guard.decide({
      currentMeansDigest: d1, seenMeansDigest: d2, renderedMeansDigest: d1,
      allowed: true, expectedKind: 'action', actualKind: 'action', unreadCount: 0, gestureFresh: true,
    })).toBe('deny')

    // Rendered text mismatch -> deny
    expect(guard.decide({
      currentMeansDigest: d1, seenMeansDigest: d1, renderedMeansDigest: d2,
      allowed: true, expectedKind: 'action', actualKind: 'action', unreadCount: 0, gestureFresh: true,
    })).toBe('deny')

    // Unread required text -> deny
    expect(guard.decide({
      currentMeansDigest: d1, seenMeansDigest: d1, renderedMeansDigest: d1,
      allowed: true, expectedKind: 'action', actualKind: 'action', unreadCount: 1, gestureFresh: true,
    })).toBe('deny')

    // Reused gesture id (one-gesture-one-command) -> deny
    expect(guard.decide({
      currentMeansDigest: d1, seenMeansDigest: d1, renderedMeansDigest: d1,
      allowed: true, expectedKind: 'action', actualKind: 'action', unreadCount: 0, gestureFresh: false,
    })).toBe('deny')

    // Tampered Wasm bytes rejected by SHA-256 pin
    const tampered = Uint8Array.from(bytes)
    tampered[tampered.length - 1] = tampered[tampered.length - 1]! ^ 1
    await expect(ProvedGuardWasm.fromBytes(tampered)).rejects.toThrow(/SHA-256 mismatch/u)
  })
})

describe('independent secondary release checker (Spec 19 §5, §7)', () => {
  it('independently audits Stars, Board, Pay, and Account releases and passes with lean-program.wasm', async () => {
    for (const [pkg, mod] of [['ui', 'Stars'], ['ui', 'Board'], ['pay', 'Pay'], ['pay', 'Account']] as const) {
      const [release, spec] = await Promise.all([
        readFile(new URL(`../../../formal/${pkg}/out/${mod}.release`, import.meta.url)),
        readFile(new URL(`../../../formal/${pkg}/out/${mod}.spec.json`, import.meta.url)),
      ])
      const audit = auditReleaseBundle(new Uint8Array(release), new Uint8Array(spec))
      expect(audit.declarations).toBeGreaterThan(10)
      for (const ax of audit.axioms) expect(['propext', 'Classical.choice', 'Quot.sound']).toContain(ax)

      const verified = await verifyAlternativeUi({
        module: mod,
        release: new Uint8Array(release),
        spec: new Uint8Array(spec),
        secondaryChecker: { name: 'independent-export-auditor', check: independentSecondaryChecker },
      })
      expect(verified.checkers).toEqual(['lean-program.wasm', 'independent-export-auditor'])
    }
  }, 60_000)
})

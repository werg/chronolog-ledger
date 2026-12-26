import { createHash } from 'node:crypto'
import { readFile } from 'node:fs/promises'
import { gzipSync } from 'node:zlib'
import { describe, expect, it } from 'vitest'
import { embeddedGuardWasmBytes } from './guard-wasm-bytes.js'
import { defaultProvedGuardWasm, GUARD_WASM_CAS_SHA256, GUARD_WASM_SHA256, ProvedGuardWasm } from './guard-wasm.js'
import { verifyAlternativeUi } from './local-verify.js'
import { auditReleaseBundle, independentSecondaryChecker } from './second-checker.js'

const digest = (s: string) => new Uint8Array(createHash('sha256').update(s).digest())

describe('Rattle-proved Guard Wasm module (Spec 19 §5)', () => {
  it('verifies pinned SHA-256, has zero Wasm imports, matches embedded runtime bytes, and enforces every Guard verdict', async () => {
    const bytes = new Uint8Array(await readFile(new URL('../wasm/guard.wasm', import.meta.url)))
    expect(embeddedGuardWasmBytes()).toEqual(bytes)
    const guard = await ProvedGuardWasm.fromBytes(bytes)
    expect(defaultProvedGuardWasm()).toBeInstanceOf(ProvedGuardWasm)
    expect(GUARD_WASM_SHA256).toMatch(/^[0-9a-f]{64}$/u)
    expect(GUARD_WASM_CAS_SHA256).toMatch(/^[0-9a-f]{64}$/u)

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
      expect(audit.theoremHead).toBe('Ui.App.KeepsHistory')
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

  it('rejects sorryAx, closed-namespace smuggling, and trivial True theorems', () => {
    const spec = new TextEncoder().encode(JSON.stringify({
      theorem: 'Bad.keeps',
      program: ['Bad.app'],
      closed: ['Ui.'],
      pins: {},
    }))
    // 1. sorryAx rejected
    const withSorry = gzipSync(Buffer.from([
      '{"in":1,"str":{"pre":0,"str":"sorryAx"}}',
      '{"axiom":{"name":1,"type":0,"levelParams":[],"isUnsafe":false}}',
    ].join('\n')))
    expect(() => auditReleaseBundle(new Uint8Array(withSorry), spec)).toThrow(/disallowed axiom "sorryAx"/u)

    // 2. Unpinned declaration inside closed namespace Ui. rejected
    const smuggledUi = gzipSync(Buffer.from([
      '{"in":1,"str":{"pre":0,"str":"Ui"}}',
      '{"in":2,"str":{"pre":1,"str":"Fake"}}',
      '{"def":{"name":2,"type":0,"value":0,"levelParams":[]}}',
    ].join('\n')))
    expect(() => auditReleaseBundle(new Uint8Array(smuggledUi), spec)).toThrow(/closed namespace "Ui\."/u)

    // 3. Trivial `theorem Bad.keeps : True` rejected
    const trivialThm = gzipSync(Buffer.from([
      '{"in":1,"str":{"pre":0,"str":"Bad"}}',
      '{"in":2,"str":{"pre":1,"str":"app"}}',
      '{"in":3,"str":{"pre":1,"str":"keeps"}}',
      '{"in":4,"str":{"pre":0,"str":"True"}}',
      '{"ie":0,"const":{"name":4,"us":[]}}',
      '{"def":{"name":4,"type":0,"value":0,"levelParams":[]}}',
      '{"def":{"name":2,"type":0,"value":0,"levelParams":[]}}',
      '{"thm":{"name":3,"type":0,"value":0,"levelParams":[]}}',
    ].join('\n')))
    expect(() => auditReleaseBundle(new Uint8Array(trivialThm), spec)).toThrow(/invalid or trivial head "True"/u)
  })
})

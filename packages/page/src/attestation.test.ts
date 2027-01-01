import { describe, expect, it } from 'vitest'
import { computeAttestation, formatAttestationFacts, ledgerUiAttestation, type ArtifactClaim } from './attestation.js'

describe('computed proof attestation & trust inspector (Spec 18 §4 & §7 #6)', () => {
  it('mechanically discharges cross-layer obligations and leaves only true residual TCB', () => {
    const summary = ledgerUiAttestation({
      uiModule: 'CrossLedger',
      uiReleaseHash: 'a'.repeat(64),
      uiTheorems: ['same_effect', 'keeps', 'always_can_reclaim'],
      accountProgramHash: 'b'.repeat(64),
      platformManifestHash: 'c'.repeat(64),
      platformVerified: true,
      maxGivesCapped: true,
      fallbackRenderer: true,
      strictGuard: true,
    })

    expect(summary.allDualCheckedUi).toBe(true)
    expect(summary.nonStandardAxioms).toEqual([])

    const dischargedIds = summary.discharged.map(d => d.assumption.id).sort()
    expect(dischargedIds).toEqual([
      'account:dispatch',
      'book:maxGives',
      'guard:verdict',
      'platform:delivery',
      'review:fail-closed-gate',
      'review:lines-and-sums',
    ])

    // Under fallbackRenderer + strictGuard, MUI/Radix and QUICK shims are eliminated from residual TCB
    const residualIds = summary.trusted.map(r => r.assumption.id).sort()
    expect(residualIds).toEqual([
      'account:cbor-io-shell',
      'tcb:hardware-and-browser',
      'tcb:rust-compiler',
    ])

    // Default (non-fallback, non-strict) surfaces those two optional TCB items transparently
    const standard = ledgerUiAttestation({
      uiModule: 'CrossLedger',
      uiReleaseHash: 'a'.repeat(64),
      uiTheorems: ['same_effect', 'keeps'],
      accountProgramHash: 'b'.repeat(64),
      platformManifestHash: 'c'.repeat(64),
      platformVerified: true,
      maxGivesCapped: true,
    })
    expect(standard.trusted.map(r => r.assumption.id)).toContain('ui:component-library')
    expect(standard.trusted.map(r => r.assumption.id)).toContain('translator:quick-shims')

    const facts = formatAttestationFacts(summary)
    expect(facts.some(([k, v]) => k === 'Proved theorems' && v.includes('nanoda + con-ron'))).toBe(true)
    expect(facts.some(([k, v]) => k === 'Discharged obligations' && v.includes('6'))).toBe(true)
  })

  it('keeps platform:delivery and book:maxGives as residual trust when omitted', () => {
    const unverified = ledgerUiAttestation({
      uiModule: 'Pay',
      uiReleaseHash: '1'.repeat(64),
      uiTheorems: ['same_effect', 'keeps'],
      accountProgramHash: '2'.repeat(64),
      platformVerified: false,
      maxGivesCapped: false,
    })
    const residualIds = unverified.trusted.map(r => r.assumption.id)
    expect(residualIds).toContain('platform:delivery')
    expect(residualIds).toContain('book:maxGives')
  })

  it('refuses to discharge assumptions with theorems that rely on non-standard axioms or differential tests alone', () => {
    const claims: ArtifactClaim[] = [
      {
        id: 'ui:bad',
        label: 'Test UI',
        kind: 'ui',
        hash: '0'.repeat(64),
        verification: 'dual-lean-checked',
        theorems: [],
        assumes: [
          { id: 'dep:axiom', description: 'Needs clean axiom proof', reason: 'test' },
          { id: 'dep:tested', description: 'Needs formal proof, not test', reason: 'test' },
        ],
      },
      {
        id: 'contract:cheating',
        label: 'Cheating proof',
        kind: 'contract',
        hash: '1'.repeat(64),
        verification: 'aeneas-lean',
        theorems: [{
          name: 'Bad.theorem',
          statement: 'Uses sorryAx',
          checkers: ['lean-kernel'],
          axioms: ['propext', 'sorryAx'],
          discharges: ['dep:axiom'],
        }],
        assumes: [],
      },
      {
        id: 'review:tested-only',
        label: 'Tested only',
        kind: 'review',
        hash: null,
        verification: 'differential-tested',
        theorems: [{
          name: 'TestOnly.parity',
          statement: 'Differential test',
          checkers: ['vitest'],
          axioms: [],
          discharges: ['dep:tested'],
        }],
        assumes: [],
      },
    ]

    const att = computeAttestation(claims)
    expect(att.nonStandardAxioms).toEqual([{ artifactId: 'contract:cheating', theorem: 'Bad.theorem', axioms: ['sorryAx'] }])
    expect(att.discharged).toEqual([])
    expect(att.trusted.map(t => t.assumption.id).sort()).toEqual(['dep:axiom', 'dep:tested'])
  })
})

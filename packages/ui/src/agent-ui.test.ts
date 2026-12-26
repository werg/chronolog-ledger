import { describe, expect, it } from 'vitest'
import { sha256, utf8 } from '@chronolog-ledger/core'
import {
  bundleDigest,
  CheckerVerificationCodec,
  composeAxiomPolicy,
  DualCheckerPolicyCodec,
  evaluateGenerativeProposal,
  GenerativeUiProposalCodec,
  PolicyCompositionError,
  proposalDigest,
  STANDARD_LEAN_AXIOMS,
  UiAxiomBundleCodec,
  type CheckerVerification,
  type DualCheckerPolicy,
  type GenerativeUiProposal,
  type UiAxiomBundle,
} from './agent-ui.js'

const hashOf = (label: string): Uint8Array => sha256(utf8(label))

const RULES_HASH = hashOf('rules:AgentControl:v1')
const PACK_HASH = hashOf('library-pack:mui-v9:v1')
const GUARD_WASM_HASH = hashOf('guard.wasm:rattle:v1')
const EXPORT_HASH = hashOf('lean-export:AgentControl:release-1')
const LEAN_BIN_HASH = hashOf('lean-program.wasm:v1')
const NANODA_BIN_HASH = hashOf('nanoda:v1')

function makeDualPolicy(overrides: Partial<DualCheckerPolicy> = {}): DualCheckerPolicy {
  return {
    version: 'v1',
    requiredCheckers: ['lean', 'nanoda'],
    allowedAxioms: [...STANDARD_LEAN_AXIOMS],
    requireSameEffect: true,
    requireGuardWasmPin: true,
    ...overrides,
  }
}

function makeLogBundle(overrides: Partial<UiAxiomBundle> = {}): UiAxiomBundle {
  return {
    version: 'v1',
    name: 'treasury-log-constitution',
    rulesHash: RULES_HASH,
    libraryPackHash: PACK_HASH,
    guardWasmHash: GUARD_WASM_HASH,
    axioms: [
      {
        id: 'ui.quiet',
        theorem: 'AgentControl.keeps',
        category: 'non-interference',
        description: 'Zero outbound links and zero CAS fetches across every Guard run.',
      },
      {
        id: 'ui.dispute.loud',
        theorem: 'AgentControl.loud_dispute',
        category: 'dispute',
        description: 'Equivocation disputes appear unmasked on every reachable screen.',
      },
    ],
    checkerPolicy: makeDualPolicy({ requiredCheckers: ['lean'] }),
    ...overrides,
  }
}

function makeUserBundle(overrides: Partial<UiAxiomBundle> = {}): UiAxiomBundle {
  return {
    version: 'v1',
    name: 'owner-personal-constitution',
    rulesHash: RULES_HASH,
    libraryPackHash: PACK_HASH,
    guardWasmHash: GUARD_WASM_HASH,
    axioms: [
      {
        id: 'ui.exit.kill-switch',
        theorem: 'AgentControl.kill_switch_always_available',
        category: 'liveness',
        description: 'Kill switch must be unconditionally available on every screen.',
      },
      {
        id: 'ui.disclosure.no-hidden-terms',
        theorem: 'AgentControl.no_hidden_terms',
        category: 'disclosure',
        description: 'Sensitive commands must disclose amounts, caps, and drain recipient.',
      },
    ],
    checkerPolicy: makeDualPolicy({ requiredCheckers: ['lean', 'nanoda'] }),
    ...overrides,
  }
}

function makeProposal(overrides: Partial<GenerativeUiProposal> = {}): GenerativeUiProposal {
  return {
    version: 'v1',
    proposalId: 'prop-agent-control-001',
    moduleName: 'AgentControl',
    rulesHash: RULES_HASH,
    libraryPackHash: PACK_HASH,
    guardWasmHash: GUARD_WASM_HASH,
    leanExportHash: EXPORT_HASH,
    authorAgent: 'ui-synth-agent-v1',
    claimedAxioms: [
      'AgentControl.keeps',
      'AgentControl.loud_dispute',
      'AgentControl.kill_switch_always_available',
      'AgentControl.no_hidden_terms',
    ],
    createdAtMs: 1_760_000_000_000n,
    ...overrides,
  }
}

function makeVerification(
  checker: 'lean' | 'nanoda',
  overrides: Partial<CheckerVerification> = {},
): CheckerVerification {
  return {
    checker,
    checkerBinaryHash: checker === 'lean' ? LEAN_BIN_HASH : NANODA_BIN_HASH,
    proposalExportHash: EXPORT_HASH,
    rulesHash: RULES_HASH,
    provedAxioms: [
      'AgentControl.keeps',
      'AgentControl.loud_dispute',
      'AgentControl.kill_switch_always_available',
      'AgentControl.no_hidden_terms',
    ],
    usedAxioms: ['propext', 'Classical.choice', 'Quot.sound'],
    sameEffectProved: true,
    ok: true,
    error: null,
    ...overrides,
  }
}

describe('agent-ui canonical CBOR codecs', () => {
  it('round-trips DualCheckerPolicy, UiAxiomBundle, GenerativeUiProposal, and CheckerVerification canonically', () => {
    const policy = makeDualPolicy()
    const policyBytes = DualCheckerPolicyCodec.encode(policy)
    expect(DualCheckerPolicyCodec.decode(policyBytes)).toEqual(policy)

    const bundle = makeLogBundle()
    const bundleBytes = UiAxiomBundleCodec.encode(bundle)
    expect(UiAxiomBundleCodec.decode(bundleBytes)).toEqual(bundle)
    expect(bundleDigest(bundle).length).toBe(32)

    const proposal = makeProposal()
    const proposalBytes = GenerativeUiProposalCodec.encode(proposal)
    expect(GenerativeUiProposalCodec.decode(proposalBytes)).toEqual(proposal)
    expect(proposalDigest(proposal).length).toBe(32)

    const verification = makeVerification('nanoda')
    const verBytes = CheckerVerificationCodec.encode(verification)
    expect(CheckerVerificationCodec.decode(verBytes)).toEqual(verification)
  })
})

describe('composeAxiomPolicy', () => {
  it('merges log and user axioms, enforces dual-kernel lean+nanoda, and intersects allowed axioms', () => {
    const logBundle = makeLogBundle({
      checkerPolicy: makeDualPolicy({
        requiredCheckers: ['lean'],
        allowedAxioms: ['propext', 'Classical.choice', 'Quot.sound'],
        requireSameEffect: false,
      }),
    })
    const userBundle = makeUserBundle({
      checkerPolicy: makeDualPolicy({
        requiredCheckers: ['lean'],
        allowedAxioms: ['propext', 'Quot.sound'],
        requireSameEffect: true,
      }),
    })

    const composed = composeAxiomPolicy(logBundle, userBundle)

    expect(composed.checkerPolicy.requiredCheckers).toEqual(['lean', 'nanoda'])
    expect(composed.checkerPolicy.allowedAxioms).toEqual(['propext', 'Quot.sound'])
    expect(composed.checkerPolicy.requireSameEffect).toBe(true)
    expect(composed.axioms.map(a => a.id)).toEqual([
      'ui.disclosure.no-hidden-terms',
      'ui.dispute.loud',
      'ui.exit.kill-switch',
      'ui.quiet',
    ])
  })

  it('rejects non-standard axioms in either bundle allowlist', () => {
    const badUser = makeUserBundle({
      checkerPolicy: makeDualPolicy({ allowedAxioms: ['propext', 'sorryAx'] }),
    })
    expect(() => composeAxiomPolicy(makeLogBundle(), badUser)).toThrowError(PolicyCompositionError)
  })

  it('rejects mismatched rulesHash, libraryPackHash, guardWasmHash, or conflicting axiom definitions', () => {
    expect(() =>
      composeAxiomPolicy(makeLogBundle(), makeUserBundle({ rulesHash: hashOf('other-rules') })),
    ).toThrowError(PolicyCompositionError)

    expect(() =>
      composeAxiomPolicy(makeLogBundle(), makeUserBundle({ libraryPackHash: hashOf('other-pack') })),
    ).toThrowError(PolicyCompositionError)

    expect(() =>
      composeAxiomPolicy(makeLogBundle(), makeUserBundle({ guardWasmHash: hashOf('other-guard') })),
    ).toThrowError(PolicyCompositionError)

    const conflicting = makeUserBundle({
      axioms: [
        {
          id: 'ui.quiet',
          theorem: 'AgentControl.fake_quiet',
          category: 'non-interference',
          description: 'Conflicting theorem name for ui.quiet',
        },
      ],
    })
    expect(() => composeAxiomPolicy(makeLogBundle(), conflicting)).toThrowError(PolicyCompositionError)
  })
})

describe('evaluateGenerativeProposal', () => {
  it('admits a valid proposal verified by both lean and nanoda with only standard axioms', () => {
    const policy = composeAxiomPolicy(makeLogBundle(), makeUserBundle())
    const proposal = makeProposal()
    const verdict = evaluateGenerativeProposal(proposal, policy, [
      makeVerification('lean'),
      makeVerification('nanoda'),
    ])

    expect(verdict.status).toBe('admitted')
    if (verdict.status === 'admitted') {
      expect(verdict.verifiedCheckers).toEqual(['lean', 'nanoda'])
      expect(verdict.verifiedAxioms).toEqual([
        'ui.disclosure.no-hidden-terms',
        'ui.dispute.loud',
        'ui.exit.kill-switch',
        'ui.quiet',
      ])
    }
  })

  it('refuses single-checker verification when dual-kernel (lean + nanoda) is required', () => {
    const policy = composeAxiomPolicy(makeLogBundle(), makeUserBundle())
    const verdict = evaluateGenerativeProposal(makeProposal(), policy, [makeVerification('lean')])

    expect(verdict.status).toBe('refused')
    if (verdict.status === 'refused') {
      expect(verdict.reasons.map(r => r.code)).toContain('missing_checker_verification')
    }
  })

  it('refuses proposals that use forbidden axioms such as sorryAx or custom axioms', () => {
    const policy = composeAxiomPolicy(makeLogBundle(), makeUserBundle())
    const verdict = evaluateGenerativeProposal(makeProposal(), policy, [
      makeVerification('lean', { usedAxioms: ['propext', 'sorryAx'] }),
      makeVerification('nanoda', { usedAxioms: ['propext', 'Lean.ofReduceBool'] }),
    ])

    expect(verdict.status).toBe('refused')
    if (verdict.status === 'refused') {
      const forbidden = verdict.reasons.filter(r => r.code === 'forbidden_axiom')
      expect(forbidden).toHaveLength(2)
    }
  })

  it('refuses proposals with mismatched libraryPackHash, rulesHash, or guardWasmHash', () => {
    const policy = composeAxiomPolicy(makeLogBundle(), makeUserBundle())
    const badProposal = makeProposal({
      libraryPackHash: hashOf('library-pack:evil-mui'),
      rulesHash: hashOf('rules:wrong'),
      guardWasmHash: hashOf('guard.wasm:unpinned'),
    })
    const verdict = evaluateGenerativeProposal(badProposal, policy, [
      makeVerification('lean'),
      makeVerification('nanoda'),
    ])

    expect(verdict.status).toBe('refused')
    if (verdict.status === 'refused') {
      const codes = verdict.reasons.map(r => r.code)
      expect(codes).toContain('library_pack_hash_mismatch')
      expect(codes).toContain('rules_hash_mismatch')
      expect(codes).toContain('guard_wasm_hash_mismatch')
    }
  })

  it('refuses when a user personal axiom is missing from the proposal or checker proofs', () => {
    const policy = composeAxiomPolicy(makeLogBundle(), makeUserBundle())
    const proposal = makeProposal({
      claimedAxioms: ['AgentControl.keeps', 'AgentControl.loud_dispute'],
    })
    const verdict = evaluateGenerativeProposal(proposal, policy, [
      makeVerification('lean', { provedAxioms: ['AgentControl.keeps', 'AgentControl.loud_dispute'] }),
      makeVerification('nanoda', { provedAxioms: ['AgentControl.keeps', 'AgentControl.loud_dispute'] }),
    ])

    expect(verdict.status).toBe('refused')
    if (verdict.status === 'refused') {
      const codes = verdict.reasons.map(r => r.code)
      expect(codes).toContain('unclaimed_required_axiom')
      expect(codes).toContain('missing_proved_axiom')
    }
  })

  it('refuses when a checker fails, verifies the wrong export hash, omits SameEffect, or submits duplicates', () => {
    const policy = composeAxiomPolicy(makeLogBundle(), makeUserBundle())
    const verdict = evaluateGenerativeProposal(makeProposal(), policy, [
      makeVerification('lean', { ok: false, error: 'type mismatch in keeps', sameEffectProved: false }),
      makeVerification('lean'),
      makeVerification('nanoda', { proposalExportHash: hashOf('other-export') }),
    ])

    expect(verdict.status).toBe('refused')
    if (verdict.status === 'refused') {
      const codes = verdict.reasons.map(r => r.code)
      expect(codes).toContain('checker_failed')
      expect(codes).toContain('missing_same_effect_proof')
      expect(codes).toContain('duplicate_checker_report')
      expect(codes).toContain('export_hash_mismatch')
    }
  })
})

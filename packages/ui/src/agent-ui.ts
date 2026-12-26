/**
 * Axiom-Guided Agent Programming & Generative Provable UI Pipeline (Spec 24).
 *
 * Canonical CBOR codecs (`UiAxiomBundle`, `GenerativeUiProposal`, `DualCheckerPolicy`,
 * `CheckerVerification`), log+user axiom policy composition (`composeAxiomPolicy`), and
 * deterministic dual-kernel admission evaluation (`evaluateGenerativeProposal`).
 */
import { codec, equalBytes, prefixedHash, toHex, type Of } from '@chronolog-ledger/core'

/** The exact and complete allowlist of Lean 4 foundational axioms permitted in verified UIs. */
export const STANDARD_LEAN_AXIOMS = ['propext', 'Classical.choice', 'Quot.sound'] as const
export type StandardLeanAxiom = (typeof STANDARD_LEAN_AXIOMS)[number]

/** Independent proof-checker kernels supported by Chronolog Ledger (Spec 19 §8, Spec 24 §3). */
export const CHECKER_KERNELS = ['lean', 'nanoda'] as const
export type CheckerKernel = (typeof CHECKER_KERNELS)[number]

/** Standard behavioral axiom categories in the UI Axiom Kit (`formal/ui/Ui/Axioms.lean`). */
export const AXIOM_CATEGORIES = [
  'liveness',
  'disclosure',
  'anti-dark-pattern',
  'non-interference',
  'finality',
  'dispute',
  'custom',
] as const
export type AxiomCategory = (typeof AXIOM_CATEGORIES)[number]

const STANDARD_AXIOM_SET: ReadonlySet<string> = new Set(STANDARD_LEAN_AXIOMS)

const nonEmptyStr = codec.where(codec.str, s => s.length > 0 && s.trim().length > 0, 'expected non-empty string')

export const CheckerKernelCodec = codec.oneOf(...CHECKER_KERNELS)
export const AxiomCategoryCodec = codec.oneOf(...AXIOM_CATEGORIES)

/** A single required behavioral axiom theorem in a UI constitution bundle. */
export const AxiomSpecCodec = codec.record({
  id: nonEmptyStr,
  theorem: nonEmptyStr,
  category: AxiomCategoryCodec,
  description: codec.str,
})
export type AxiomSpec = Of<typeof AxiomSpecCodec>

/** Policy governing independent multi-kernel proof checking and foundational axiom bounds. */
export const DualCheckerPolicyCodec = codec.record({
  version: codec.oneOf('v1'),
  requiredCheckers: codec.list(CheckerKernelCodec),
  allowedAxioms: codec.list(nonEmptyStr),
  requireSameEffect: codec.flag,
  requireGuardWasmPin: codec.flag,
})
export type DualCheckerPolicy = Of<typeof DualCheckerPolicyCodec>

/** Content-addressed UI Axiom Bundle ("Constitution") owned by a log or a user's device. */
export const UiAxiomBundleCodec = codec.record({
  version: codec.oneOf('v1'),
  name: nonEmptyStr,
  rulesHash: codec.id,
  libraryPackHash: codec.id,
  guardWasmHash: codec.nullable(codec.id),
  axioms: codec.list(AxiomSpecCodec),
  checkerPolicy: DualCheckerPolicyCodec,
})
export type UiAxiomBundle = Of<typeof UiAxiomBundleCodec>

/** Canonical proposal for a Just-In-Time generative JSX-in-Lean UI synthesized by an agent. */
export const GenerativeUiProposalCodec = codec.record({
  version: codec.oneOf('v1'),
  proposalId: nonEmptyStr,
  moduleName: nonEmptyStr,
  rulesHash: codec.id,
  libraryPackHash: codec.id,
  guardWasmHash: codec.nullable(codec.id),
  leanExportHash: codec.id,
  authorAgent: nonEmptyStr,
  claimedAxioms: codec.list(nonEmptyStr),
  createdAtMs: codec.u64,
})
export type GenerativeUiProposal = Of<typeof GenerativeUiProposalCodec>

/** Deterministic report from a single independent proof-checker kernel (`lean` or `nanoda`). */
export const CheckerVerificationCodec = codec.record({
  checker: CheckerKernelCodec,
  checkerBinaryHash: codec.id,
  proposalExportHash: codec.id,
  rulesHash: codec.id,
  provedAxioms: codec.list(nonEmptyStr),
  usedAxioms: codec.list(nonEmptyStr),
  sameEffectProved: codec.flag,
  ok: codec.flag,
  error: codec.nullable(codec.str),
})
export type CheckerVerification = Of<typeof CheckerVerificationCodec>

/** Canonical SHA-256 content digest of a `UiAxiomBundle`. */
export function bundleDigest(bundle: UiAxiomBundle): Uint8Array {
  return prefixedHash('chronolog-ledger/ui-axiom-bundle/v1', UiAxiomBundleCodec.encode(bundle))
}

/** Canonical SHA-256 content digest of a `GenerativeUiProposal`. */
export function proposalDigest(proposal: GenerativeUiProposal): Uint8Array {
  return prefixedHash('chronolog-ledger/generative-ui-proposal/v1', GenerativeUiProposalCodec.encode(proposal))
}

/** Canonical SHA-256 content digest of a `DualCheckerPolicy`. */
export function policyDigest(policy: DualCheckerPolicy): Uint8Array {
  return prefixedHash('chronolog-ledger/dual-checker-policy/v1', DualCheckerPolicyCodec.encode(policy))
}

export class PolicyCompositionError extends Error {
  constructor(
    readonly code:
      | 'rules_hash_mismatch'
      | 'library_pack_hash_mismatch'
      | 'guard_wasm_hash_mismatch'
      | 'forbidden_allowed_axiom'
      | 'conflicting_axiom_definition',
    message: string,
  ) {
    super(message)
    this.name = 'PolicyCompositionError'
  }
}

/** Merged effective policy combining a log's release bundle and a user's personal device bundle. */
export interface ComposedAxiomPolicy {
  readonly rulesHash: Uint8Array
  readonly libraryPackHash: Uint8Array
  readonly guardWasmHash: Uint8Array | null
  readonly axioms: readonly AxiomSpec[]
  readonly checkerPolicy: DualCheckerPolicy
  readonly logBundleHash: Uint8Array
  readonly userBundleHash: Uint8Array
}

function assertStandardAxiomsOnly(bundleName: string, axioms: readonly string[]): void {
  for (const ax of axioms) {
    if (!STANDARD_AXIOM_SET.has(ax)) {
      throw new PolicyCompositionError(
        'forbidden_allowed_axiom',
        `Bundle "${bundleName}" permits non-standard axiom "${ax}"; only ${STANDARD_LEAN_AXIOMS.join(', ')} are allowed`,
      )
    }
  }
}

/**
 * Merge a log-level `UiAxiomBundle` and a user's personal `UiAxiomBundle` into one fail-closed
 * effective policy:
 * - Requires identical `rulesHash` and `libraryPackHash` pins (and compatible `guardWasmHash` pins).
 * - Rejects any non-standard foundational axiom outside `STANDARD_LEAN_AXIOMS`.
 * - Enforces dual-kernel checking (`lean` + `nanoda`).
 * - Intersects `allowedAxioms` (stricter wins) and unions `axioms` (both log and user laws must hold).
 */
export function composeAxiomPolicy(logBundle: UiAxiomBundle, userBundle: UiAxiomBundle): ComposedAxiomPolicy {
  // Validate canonical structure of both bundles before composing.
  const logBundleHash = bundleDigest(logBundle)
  const userBundleHash = bundleDigest(userBundle)

  if (!equalBytes(logBundle.rulesHash, userBundle.rulesHash)) {
    throw new PolicyCompositionError(
      'rules_hash_mismatch',
      `Log bundle rulesHash (${toHex(logBundle.rulesHash)}) does not match user bundle rulesHash (${toHex(userBundle.rulesHash)})`,
    )
  }

  if (!equalBytes(logBundle.libraryPackHash, userBundle.libraryPackHash)) {
    throw new PolicyCompositionError(
      'library_pack_hash_mismatch',
      `Log bundle libraryPackHash (${toHex(logBundle.libraryPackHash)}) does not match user bundle libraryPackHash (${toHex(userBundle.libraryPackHash)})`,
    )
  }

  let guardWasmHash: Uint8Array | null = null
  if (logBundle.guardWasmHash !== null && userBundle.guardWasmHash !== null) {
    if (!equalBytes(logBundle.guardWasmHash, userBundle.guardWasmHash)) {
      throw new PolicyCompositionError(
        'guard_wasm_hash_mismatch',
        `Log bundle guardWasmHash (${toHex(logBundle.guardWasmHash)}) conflicts with user bundle guardWasmHash (${toHex(userBundle.guardWasmHash)})`,
      )
    }
    guardWasmHash = logBundle.guardWasmHash
  } else {
    guardWasmHash = logBundle.guardWasmHash ?? userBundle.guardWasmHash
  }

  assertStandardAxiomsOnly(logBundle.name, logBundle.checkerPolicy.allowedAxioms)
  assertStandardAxiomsOnly(userBundle.name, userBundle.checkerPolicy.allowedAxioms)

  const logAllowed = new Set(logBundle.checkerPolicy.allowedAxioms)
  const userAllowed = new Set(userBundle.checkerPolicy.allowedAxioms)
  const allowedAxioms = STANDARD_LEAN_AXIOMS.filter(ax => logAllowed.has(ax) && userAllowed.has(ax))

  // Always enforce dual-kernel checking (`lean` + `nanoda`) in canonical order.
  const checkerSet = new Set<CheckerKernel>([
    ...CHECKER_KERNELS,
    ...logBundle.checkerPolicy.requiredCheckers,
    ...userBundle.checkerPolicy.requiredCheckers,
  ])
  const requiredCheckers = CHECKER_KERNELS.filter(k => checkerSet.has(k))

  // Deduplicated union of required axioms, failing closed on conflicting definitions for the same id.
  const axiomMap = new Map<string, AxiomSpec>()
  for (const spec of [...logBundle.axioms, ...userBundle.axioms]) {
    const existing = axiomMap.get(spec.id)
    if (existing !== undefined) {
      if (existing.theorem !== spec.theorem || existing.category !== spec.category) {
        throw new PolicyCompositionError(
          'conflicting_axiom_definition',
          `Conflicting definitions for axiom "${spec.id}": "${existing.theorem}" (${existing.category}) vs "${spec.theorem}" (${spec.category})`,
        )
      }
      continue
    }
    axiomMap.set(spec.id, spec)
  }
  const axioms = [...axiomMap.values()].sort((a, b) => (a.id < b.id ? -1 : a.id > b.id ? 1 : 0))

  const checkerPolicy: DualCheckerPolicy = {
    version: 'v1',
    requiredCheckers,
    allowedAxioms,
    requireSameEffect: logBundle.checkerPolicy.requireSameEffect || userBundle.checkerPolicy.requireSameEffect,
    requireGuardWasmPin: logBundle.checkerPolicy.requireGuardWasmPin || userBundle.checkerPolicy.requireGuardWasmPin,
  }

  return {
    rulesHash: logBundle.rulesHash,
    libraryPackHash: logBundle.libraryPackHash,
    guardWasmHash,
    axioms,
    checkerPolicy,
    logBundleHash,
    userBundleHash,
  }
}

export type ProposalRefusalCode =
  | 'rules_hash_mismatch'
  | 'library_pack_hash_mismatch'
  | 'guard_wasm_hash_mismatch'
  | 'unclaimed_required_axiom'
  | 'missing_checker_verification'
  | 'duplicate_checker_report'
  | 'checker_failed'
  | 'export_hash_mismatch'
  | 'forbidden_axiom'
  | 'missing_proved_axiom'
  | 'missing_same_effect_proof'

export interface ProposalRefusal {
  readonly code: ProposalRefusalCode
  readonly detail: string
}

export type ProposalVerdict =
  | {
      readonly status: 'admitted'
      readonly proposalHash: Uint8Array
      readonly verifiedAxioms: readonly string[]
      readonly verifiedCheckers: readonly CheckerKernel[]
    }
  | {
      readonly status: 'refused'
      readonly proposalHash: Uint8Array
      readonly reasons: readonly ProposalRefusal[]
    }

/**
 * Deterministically evaluate a `GenerativeUiProposal` against a composed axiom policy and
 * independent checker verification reports (`lean` + `nanoda`). Fails closed on any pin mismatch,
 * missing checker, failed check, forbidden axiom, or unproved required theorem.
 */
export function evaluateGenerativeProposal(
  proposal: GenerativeUiProposal,
  policy: ComposedAxiomPolicy,
  verifications: readonly CheckerVerification[],
): ProposalVerdict {
  const proposalHash = proposalDigest(proposal)
  const reasons: ProposalRefusal[] = []

  // 1. Check rulesHash, libraryPackHash, and guardWasmHash pins.
  if (!equalBytes(proposal.rulesHash, policy.rulesHash)) {
    reasons.push({
      code: 'rules_hash_mismatch',
      detail: `Proposal rulesHash (${toHex(proposal.rulesHash)}) does not match policy rulesHash (${toHex(policy.rulesHash)})`,
    })
  }

  if (!equalBytes(proposal.libraryPackHash, policy.libraryPackHash)) {
    reasons.push({
      code: 'library_pack_hash_mismatch',
      detail: `Proposal libraryPackHash (${toHex(proposal.libraryPackHash)}) does not match policy libraryPackHash (${toHex(policy.libraryPackHash)})`,
    })
  }

  if (policy.checkerPolicy.requireGuardWasmPin || policy.guardWasmHash !== null) {
    if (proposal.guardWasmHash === null) {
      reasons.push({
        code: 'guard_wasm_hash_mismatch',
        detail: 'Policy requires a pinned guardWasmHash, but proposal omitted guardWasmHash',
      })
    } else if (policy.guardWasmHash !== null && !equalBytes(proposal.guardWasmHash, policy.guardWasmHash)) {
      reasons.push({
        code: 'guard_wasm_hash_mismatch',
        detail: `Proposal guardWasmHash (${toHex(proposal.guardWasmHash)}) does not match policy guardWasmHash (${toHex(policy.guardWasmHash)})`,
      })
    }
  }

  // 2. Check that the proposal claims every required axiom theorem.
  const claimedSet = new Set(proposal.claimedAxioms)
  for (const axiom of policy.axioms) {
    if (!claimedSet.has(axiom.id) && !claimedSet.has(axiom.theorem)) {
      reasons.push({
        code: 'unclaimed_required_axiom',
        detail: `Proposal does not claim required axiom "${axiom.id}" (${axiom.theorem})`,
      })
    }
  }

  // 3. Index checker verifications and reject duplicate reports for the same kernel.
  const byChecker = new Map<CheckerKernel, CheckerVerification>()
  for (const report of verifications) {
    // Validate canonical shape of each report.
    CheckerVerificationCodec.encode(report)
    if (byChecker.has(report.checker)) {
      reasons.push({
        code: 'duplicate_checker_report',
        detail: `Duplicate verification report provided for checker "${report.checker}"`,
      })
      continue
    }
    byChecker.set(report.checker, report)
  }

  // 4. Effective axiom allowlist is strictly bounded by STANDARD_LEAN_AXIOMS ∩ policy.allowedAxioms.
  const allowedAxioms = new Set(policy.checkerPolicy.allowedAxioms.filter(ax => STANDARD_AXIOM_SET.has(ax)))

  // 5. Ensure every required checker is present and passed every constraint.
  const requiredCheckers = [...new Set<CheckerKernel>(policy.checkerPolicy.requiredCheckers)]
  for (const checker of requiredCheckers) {
    if (!byChecker.has(checker)) {
      reasons.push({
        code: 'missing_checker_verification',
        detail: `Required independent checker "${checker}" did not provide a verification report`,
      })
    }
  }

  // 6. Validate every provided verification report (required and optional) fail-closed.
  for (const [checker, report] of byChecker.entries()) {
    if (!report.ok) {
      reasons.push({
        code: 'checker_failed',
        detail: `Checker "${checker}" refused proposal: ${report.error ?? 'unspecified verification error'}`,
      })
    }

    if (!equalBytes(report.proposalExportHash, proposal.leanExportHash)) {
      reasons.push({
        code: 'export_hash_mismatch',
        detail: `Checker "${checker}" verified export ${toHex(report.proposalExportHash)}, expected ${toHex(proposal.leanExportHash)}`,
      })
    }

    if (!equalBytes(report.rulesHash, policy.rulesHash)) {
      reasons.push({
        code: 'rules_hash_mismatch',
        detail: `Checker "${checker}" verified rulesHash ${toHex(report.rulesHash)}, expected ${toHex(policy.rulesHash)}`,
      })
    }

    for (const ax of report.usedAxioms) {
      if (!STANDARD_AXIOM_SET.has(ax) || !allowedAxioms.has(ax)) {
        reasons.push({
          code: 'forbidden_axiom',
          detail: `Checker "${checker}" reported forbidden axiom "${ax}"`,
        })
      }
    }

    if (policy.checkerPolicy.requireSameEffect && !report.sameEffectProved) {
      reasons.push({
        code: 'missing_same_effect_proof',
        detail: `Checker "${checker}" did not verify Rules.SameEffect / Signed.SameEffect`,
      })
    }

    const provedSet = new Set(report.provedAxioms)
    for (const axiom of policy.axioms) {
      if (!provedSet.has(axiom.theorem) && !provedSet.has(axiom.id)) {
        reasons.push({
          code: 'missing_proved_axiom',
          detail: `Checker "${checker}" did not prove required axiom "${axiom.id}" (${axiom.theorem})`,
        })
      }
    }
  }

  if (reasons.length > 0) {
    return { status: 'refused', proposalHash, reasons }
  }

  return {
    status: 'admitted',
    proposalHash,
    verifiedAxioms: policy.axioms.map(a => a.id),
    verifiedCheckers: CHECKER_KERNELS.filter(k => byChecker.has(k)),
  }
}

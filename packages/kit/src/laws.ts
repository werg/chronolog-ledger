import {
  ADMIT_CLAIM, ADMIT_REFUTE, AdmitClaimPayload, AdmitRefutePayload, admitCommit, admittedId, compareBytes, prefixedHash, sha256, statementDigest,
  type AdmissionAct, type CheckerClaim, type SignedStatement,
} from '@chronolog-ledger/core'
import { codec } from '@chronolog-ledger/core'
import { signStatement, type IntentPlan, type LedgerId, type Signer } from './intent.js'

/**
 * Off-path proof checking and on-log admission by `L + 1` enrolled members (Spec 17 §5–§6).
 *
 * 1. Resource owner publishes a `LawsSpec` whose hash (`lawsSpecHash`) pins the interface, laws,
 *    statement template, checker image (e.g. `antt-image`), and deterministic limits.
 * 2. Each enrolled checker runs the pinned checker off-path on `(laws, module, proof)`, records its
 *    per-run `marks`, and commits `admitCommit(laws, module, proof, checker, marks)` on-log (`commitLawCheck`).
 * 3. Once `L + 1` enrolled checkers have committed, they reveal their signed `ADMIT_CLAIM` statements
 *    and anyone submits `admitLawModule` to permanently write `admitted/<hash(laws, module)>`.
 * 4. Anyone may repeat the check; if the proof fails, `L + 1` enrolled checkers sign `ADMIT_REFUTE`
 *    and `convictLawModule` permanently stops the module while keeping rows and exits open.
 */

export const LawsSpec = codec.record({
  /** CAS hash of the resource interface & laws bundle (e.g. AnTT law specs). */
  laws: codec.id,
  /** CAS hash of the pinned proof checker module (e.g. metered `antt-image` WASM). */
  checker: codec.id,
  /** Statement name/template checked by the checker (e.g. `Wasm.Promise.FileKeeps`). */
  statement: codec.str,
  /** Maximum deterministic fuel allowed for a proof check run. */
  maxFuel: codec.u64,
  /** Maximum linear memory (bytes) allowed for a proof check run. */
  maxMemoryBytes: codec.u64,
})
export type LawsSpec = codec.Of<typeof LawsSpec>

/** Canonical 32-byte `laws` hash for a `LawsSpec`. */
export const lawsSpecHash = (spec: LawsSpec): Uint8Array => prefixedHash('chronolog-ledger/laws/v1', LawsSpec.encode(spec))

/** Deterministic topic id for `admitted/<hash(laws, module)>`. */
export { admittedId, admitCommit }

export interface LawCheckBundle {
  readonly laws: Uint8Array
  readonly module: Uint8Array
  readonly proof: Uint8Array
}

/** Result returned by a deterministic off-path proof checker (such as `antt-image`). */
export interface CheckerVerdict {
  /** Exit status: 0 = passed (theorem holds, no axioms/holes), non-zero = refused/error. */
  readonly status: number
  /** Per-run intermediate execution marks hashed with the checker's identity in phase-1 commit. */
  readonly marks: Uint8Array
  /** Optional diagnostic message when `status !== 0`. */
  readonly reason?: string
}

/** Phase-1 anti-copying commitment plan for one enrolled checker. */
export function commitLawCheck(
  checker: Uint8Array,
  bundle: LawCheckBundle & { readonly marks: Uint8Array },
  once?: IntentPlan['once'],
): IntentPlan {
  const commitment = admitCommit(bundle.laws, bundle.module, bundle.proof, checker, bundle.marks)
  const act: AdmissionAct = { kind: 'commit', laws: bundle.laws, module: bundle.module, checker, commitment }
  return { signers: [checker], admissions: [act], ...(once ? { once } : {}) }
}

/** Sign an enrolled checker's `ADMIT_CLAIM` Chronolog derivation claim for phase-2 reveal. */
export function signLawClaim(
  ledger: LedgerId,
  checker: Signer,
  bundle: LawCheckBundle & { readonly marks: Uint8Array; readonly passed?: boolean },
): SignedStatement {
  return signStatement(
    ledger,
    ADMIT_CLAIM,
    AdmitClaimPayload,
    { laws: bundle.laws, module: bundle.module, proof: bundle.proof, marks: bundle.marks, passed: bundle.passed ?? true },
    [checker],
  )
}

export interface SignedLawClaim {
  readonly checker: Uint8Array
  readonly marks: Uint8Array
  readonly statement: SignedStatement
}

/**
 * Phase-2 reveal plan: assembles `L + 1` enrolled checkers' signed `ADMIT_CLAIM` statements
 * (sorted by checker principal id) into an `AdmissionAct.admit` transition writing `admitted/<hash>`.
 */
export function admitLawModule(
  bundle: LawCheckBundle,
  claims: readonly SignedLawClaim[],
  options: { readonly submitter?: Uint8Array; readonly once?: IntentPlan['once'] } = {},
): IntentPlan {
  const sorted = [...claims].sort((a, b) => compareBytes(a.checker, b.checker))
  const entries: CheckerClaim[] = sorted.map(c => ({ checker: c.checker, marks: c.marks, statement: statementDigest(c.statement.core) }))
  const act: AdmissionAct = { kind: 'admit', laws: bundle.laws, module: bundle.module, proof: bundle.proof, claims: entries }
  return {
    ...(options.submitter ? { signers: [options.submitter] } : {}),
    statements: sorted.map(c => c.statement),
    admissions: [act],
    ...(options.once ? { once: options.once } : {}),
  }
}

/** Sign an `ADMIT_REFUTE` statement co-signed by `L + 1` enrolled checkers after finding a false claim. */
export function signLawRefutation(
  ledger: LedgerId,
  refuters: readonly Signer[],
  bundle: LawCheckBundle & { readonly reason: string },
): SignedStatement {
  const sorted = [...refuters].sort((a, b) => compareBytes(a.principalId, b.principalId))
  return signStatement(
    ledger,
    ADMIT_REFUTE,
    AdmitRefutePayload,
    { laws: bundle.laws, module: bundle.module, proof: bundle.proof, reason: bundle.reason },
    sorted,
  )
}

/** Build a fraud-conviction plan that permanently stops an admitted `(laws, module)` pair. */
export function convictLawModule(
  target: { readonly laws: Uint8Array; readonly module: Uint8Array },
  refutation: SignedStatement,
  options: { readonly submitter?: Uint8Array; readonly once?: IntentPlan['once'] } = {},
): IntentPlan {
  const act: AdmissionAct = {
    kind: 'convict',
    laws: target.laws,
    module: target.module,
    refuters: [...refutation.core.signers],
    statement: statementDigest(refutation.core),
  }
  return {
    ...(options.submitter ? { signers: [options.submitter] } : {}),
    statements: [refutation],
    admissions: [act],
    ...(options.once ? { once: options.once } : {}),
  }
}

/**
 * Run the resource's pinned proof checker off-path (e.g. `antt-image`) as an enrolled checker,
 * producing either `{ passed: true, commitPlan, claim }` or `{ passed: false, status, reason }`.
 */
export async function checkAndPrepareLawClaim(
  ledger: LedgerId,
  checker: Signer,
  bundle: LawCheckBundle,
  runChecker: (bundle: LawCheckBundle) => Promise<CheckerVerdict> | CheckerVerdict,
): Promise<
  | { readonly passed: true; readonly marks: Uint8Array; readonly commitPlan: IntentPlan; readonly claim: SignedLawClaim }
  | { readonly passed: false; readonly status: number; readonly reason: string }
> {
  const verdict = await runChecker(bundle)
  if (verdict.status !== 0) {
    return { passed: false, status: verdict.status, reason: verdict.reason ?? `checker exited with status ${verdict.status}` }
  }
  const marks = verdict.marks.length === 32 ? verdict.marks : sha256(verdict.marks)
  const commitPlan = commitLawCheck(checker.principalId, { ...bundle, marks })
  const statement = signLawClaim(ledger, checker, { ...bundle, marks, passed: true })
  return { passed: true, marks, commitPlan, claim: { checker: checker.principalId, marks, statement } }
}

import {
  ADMIT_CLAIM, ADMIT_REFUTE, AdmitClaimPayload, AdmitRefutePayload, admitCommit, admittedId, compareBytes, equalBytes, fromHex, lawsId, prefixedHash, statementDigest,
  type AdmissionAct, type CheckerClaim, type SignedStatement,
} from '@chronolog-ledger/core'
import { codec } from '@chronolog-ledger/core'
import { signStatement, type IntentPlan, type LedgerId, type Signer, type Thing } from './intent.js'

/**
 * How a program gets in that has to keep a law (Spec 17 §5–§6), such as somebody's strategy for a fund:
 *
 * 1. Whoever owns the thing says what the law is and how it is checked (`LawsSpec`), and the thing names the hash of that.
 * 2. Members who are enrolled as checkers run the check, each by themselves, and commit to the marks of their run (`commitLawCheck`).
 * 3. When `L + 1` have, they show what they committed to, and anybody enters that (`admitLawModule`). The program is in for good, for all things with this law.
 * 4. Anybody may repeat the check. If a claim was false, `L + 1` checkers say so and the program is stopped (`convictLawModule`). From then on the way out that the law names answers for the thing.
 */

/** A law as its owner pins it. `claim.mjs` of Chronolog Rattle goes by this and by the bytes alone. */
export const LawsSpec = codec.record({
  /** The way out: a contract of the owner's that answers for a thing once the thing's own program is convicted (`wayOut`). Null: then nothing leaves the thing any more. */
  exit: codec.nullable(codec.id),
  /** The hash of what the owner puts around every program: it reads the ledger's question, and writes the answer out of what the program says. Null: nothing. */
  shell: codec.nullable(codec.id),
  /** The hash of the checker: a metered module that has the law, its library and its limits in its memory. */
  checker: codec.id,
  /** What is to be proved, with one gap `{file}` for the program's bytes. */
  statement: codec.str,
  maxFuel: codec.u64,
  maxMemoryBytes: codec.u64,
})
export type LawsSpec = codec.Of<typeof LawsSpec>

/** Canonical 32-byte `laws` hash for a `LawsSpec`. */
export const lawsSpecHash = (spec: LawsSpec): Uint8Array => lawsId(spec.exit ?? new Uint8Array(32), restOf(spec))
/** All of a law but its way out. */
const restOf = (spec: LawsSpec): Uint8Array => prefixedHash('chronolog-ledger/laws-rest/v1', LawsSpec.encode({ ...spec, exit: null }))
/** A thing whose program was convicted, as it is asked from then on: the way out answers that its laws have named from the beginning. */
export function wayOut(spec: LawsSpec, at: Thing): Thing {
  if (!spec.exit) throw new TypeError('laws: these name no way out')
  return { thing: at.thing, program: spec.exit, instead: { program: at.program, rest: restOf(spec) } }
}

/** What `law.sh` of Chronolog Rattle wrote down of a law, with hashes in hex and numbers in digits. */
export interface LawsSpecText { readonly exit: string | null; readonly shell: string | null; readonly checker: string; readonly statement: string; readonly maxFuel: string; readonly maxMemoryBytes: string }
export const readLawsSpec = (it: LawsSpecText): LawsSpec =>
  ({ exit: it.exit === null ? null : fromHex(it.exit), shell: it.shell === null ? null : fromHex(it.shell), checker: fromHex(it.checker), statement: it.statement, maxFuel: BigInt(it.maxFuel), maxMemoryBytes: BigInt(it.maxMemoryBytes) })

/** Deterministic topic id for `admitted/<hash(laws, module)>`. */
export { admittedId, admitCommit }

export interface LawCheckBundle {
  readonly laws: Uint8Array
  readonly module: Uint8Array
  readonly proof: Uint8Array
}

/** What a run of the checker came to, and about which bytes. */
export interface CheckerVerdict {
  /** `not judged`: this device could not do it. That says nothing about the program, and nobody may sign anything for it. */
  readonly verdict: 'passed' | 'refused' | 'not judged'
  readonly module: Uint8Array
  readonly proof: Uint8Array
  /** The same for everybody who runs the check, and known to nobody else. Only of a run that passed. */
  readonly marks: Uint8Array | null
  readonly reason: string
}

/** What `claim.mjs check` of Chronolog Rattle printed. */
export interface CheckerVerdictText { readonly verdict: string; readonly module: string; readonly proof: string; readonly marks: string | null; readonly reason: string }
export function readVerdict({ verdict, module, proof, marks, reason }: CheckerVerdictText): CheckerVerdict {
  if (verdict !== 'passed' && verdict !== 'refused' && verdict !== 'not judged') throw new TypeError('laws: no verdict')
  return { verdict, module: fromHex(module), proof: fromHex(proof), marks: marks === null ? null : fromHex(marks), reason }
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
  bundle: LawCheckBundle & { readonly marks: Uint8Array },
): SignedStatement {
  return signStatement(
    ledger,
    ADMIT_CLAIM,
    AdmitClaimPayload,
    { laws: bundle.laws, module: bundle.module, proof: bundle.proof, marks: bundle.marks, passed: true },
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

/** Runs the law's check as an enrolled checker, and makes of it what to enter now (`commitPlan`) and what to show once enough others have committed (`claim`). */
export async function checkAndPrepareLawClaim(
  ledger: LedgerId,
  checker: Signer,
  spec: LawsSpec,
  bundle: Omit<LawCheckBundle, 'laws'>,
  run: (spec: LawsSpec) => Promise<CheckerVerdict> | CheckerVerdict,
): Promise<
  | { readonly verdict: 'passed'; readonly marks: Uint8Array; readonly commitPlan: IntentPlan; readonly claim: SignedLawClaim }
  | { readonly verdict: 'refused' | 'not judged'; readonly reason: string }
> {
  const { verdict, module, proof, marks, reason } = await run(spec)
  if (!equalBytes(module, bundle.module) || !equalBytes(proof, bundle.proof)) throw new TypeError('laws: the verdict is about something else')
  if (verdict !== 'passed') return { verdict, reason }
  if (marks?.length !== 32) throw new TypeError('laws: a run that passed has marks')
  const all = { ...bundle, laws: lawsSpecHash(spec), marks }
  return { verdict, marks, commitPlan: commitLawCheck(checker.principalId, all), claim: { checker: checker.principalId, marks, statement: signLawClaim(ledger, checker, all) } }
}

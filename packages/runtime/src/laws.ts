import {
  isLaw, isLawChecker, isLawShown, lawCheckersMap, lawClaimMessage, lawCommit, lawId, lawProofKey,
  lawRefuteMessage, lemmaProgramId, parseLawPolicy, putLawChecker, readLawChecker, shownId,
  signLawClaim, signLawRefutation, verifyLawClaim, verifyLawRefutation,
  type Law, type LawChecker, type LawCheckerStep, type LawClaim, type LawConviction,
  type LawPolicy, type LawProofCheck, type LawProofCheckInput, type LawProofCheckResult, type PrincipalId, type ShownRecord,
} from '@chronolog/peer-session'
import { accountId, equalBytes, fixedBytes, fromHex, toHex, type First } from '@chronolog-ledger/core'
import { rattleLawToSpec, type RattleLawSpec } from '@chronolog-ledger/kit'
import type { LedgerSession } from './ledger-session.js'

export {
  isLaw, isLawChecker, isLawShown, lawCheckersMap, lawClaimMessage, lawCommit, lawId, lawProofKey,
  lawRefuteMessage, lemmaProgramId, parseLawPolicy, putLawChecker, readLawChecker, shownId,
  signLawClaim, signLawRefutation, verifyLawClaim, verifyLawRefutation,
  type Law, type LawChecker, type LawCheckerStep, type LawClaim, type LawConviction,
  type LawPolicy, type LawProofCheck, type LawProofCheckInput, type LawProofCheckResult, type PrincipalId, type RattleLawSpec, type ShownRecord,
}

const HEX64 = /^[0-9a-f]{64}$/u

/** Normalize a 32-byte hash (`Uint8Array` or 64-hex string) to lowercase 64-char hex. */
export function hashHex(value: Uint8Array | string, label = 'hash'): string {
  if (typeof value === 'string') {
    if (!HEX64.test(value)) throw new RangeError(`INVALID_${label.toUpperCase()}: expected 64 lowercase hex characters`)
    return value
  }
  return toHex(fixedBytes(value))
}

/** Convert a Rattle `@chronolog/proof-checker` `LawSpec` to Chronolog's canonical `Law` and 32-byte `lawId` (both hex and bytes). */
export function lawFromRattle(spec: RattleLawSpec, of: 'answer' | 'whole' = 'answer'): {
  readonly law: Law
  readonly idHex: string
  readonly id: Uint8Array
} {
  const law = rattleLawToSpec(spec, of)
  const idHex = lawId(law)
  return { law, idHex, id: fromHex(idHex) }
}

/** Minimal verdict shape returned by `@chronolog/proof-checker`'s `checkClaim` (or any compatible proof checker). */
export interface ProofCheckerVerdict {
  readonly verdict: 'passed' | 'refused' | 'not judged'
  readonly reason: string
  readonly module: Uint8Array
  readonly proof: Uint8Array
  readonly marks: Uint8Array | null
  readonly fuel?: bigint
}

/** Local checker signer identity matching `LogIdentity` / `signLawClaim`. */
export interface LawCheckerSigner {
  readonly id: PrincipalId
  readonly signingSeed: Uint8Array
}

/** Secret-preserving output of phase-1 `commitLawCheck`: keep `marks` private until `L + 1` checkers have committed. */
export interface CommittedLawCheck {
  readonly law: string
  readonly program: string
  readonly proof: string
  readonly marks: string
  readonly commit: string
  readonly output?: string
  readonly claim: LawClaim
}

export type LawCheckOutcome =
  | { readonly status: 'not_judged'; readonly reason: string }
  | { readonly status: 'refused'; readonly reason: string; readonly program: string; readonly proof: string }
  | { readonly status: 'committed'; readonly committed: CommittedLawCheck }

/**
 * Verifies the `id → First → program → shown laws` chain (Spec 28 §13.9) against `ledger`'s authority state.
 * Throws if `first` does not hash to `at`.
 */
export function accountProgramLaws(ledger: LedgerSession, at: Uint8Array, first: First): {
  readonly program: Uint8Array
  readonly programHex: string
  readonly standing: readonly ShownRecord[]
} {
  const expected = accountId(first)
  if (!equalBytes(expected, fixedBytes(at))) {
    throw new Error('ACCOUNT_FIRST_MISMATCH: First does not hash to this account id')
  }
  const programHex = toHex(first.program)
  const standing = ledger.shownLaws({ program: programHex, standingOnly: true })
  return { program: first.program, programHex, standing }
}

export interface LawCheckerRunnerOptions {
  readonly ledger: LedgerSession
  /** Checker's authority signing identity. Defaults to `ledger.session.identity`. */
  readonly signer?: LawCheckerSigner
  /** Runs the local proof checker (e.g. `@chronolog/proof-checker`'s `checkClaim`) for `(contract, proof)`. */
  readonly check: (asked: { readonly law: string; readonly contract: Uint8Array; readonly proof: Uint8Array }) => Promise<ProofCheckerVerdict> | ProofCheckerVerdict
}

/**
 * Stateful two-phase anti-copying law checker runner (Spec 17 §6, Spec 28 §4.2 part 1):
 * 1. `checkAndCommit(law, contract, proof)` runs the checker locally, refuses to sign on `'not judged'` or `'refused'`,
 *    submits the phase-1 anti-copying commitment (`law_commit`), and prepares the phase-2 `LawClaim` without revealing `marks`.
 * 2. `readyToReveal(program, law)` checks whether at least `L + 1` enrolled checkers have committed.
 * 3. `reveal(committed, peerClaims)` submits `law_show` (`by: 'claims'`) once `L + 1` checkers have committed and signed identical `marks`.
 * 4. `convict(law, program, proof, reason, refuters)` co-signs and submits `law_convict` if a shown claim turns out false.
 * 5. `admitByLemma(program, fromLaw, toLaw)` submits `law_show` (`by: 'lemma'`).
 */
export class LawCheckerRunner {
  private readonly signer: LawCheckerSigner
  constructor(private readonly options: LawCheckerRunnerOptions) {
    this.signer = options.signer ?? options.ledger.session.identity
  }

  /**
   * Run the checker and submit phase-1 `law_commit` if it passed.
   * Never commits or signs anything on `'not judged'` or `'refused'`.
   */
  async checkAndCommit(
    law: Uint8Array | string,
    contract: Uint8Array,
    proof: Uint8Array,
    options: { readonly output?: Uint8Array | string; readonly authorTimeMs?: number } = {},
  ): Promise<LawCheckOutcome> {
    const lawHex = hashHex(law, 'law')
    const verdict = await this.options.check({ law: lawHex, contract, proof })
    const programHex = toHex(fixedBytes(verdict.module))
    const proofHex = toHex(fixedBytes(verdict.proof))
    if (verdict.verdict === 'not judged') return { status: 'not_judged', reason: verdict.reason }
    if (verdict.verdict === 'refused' || verdict.marks === null) {
      return { status: 'refused', reason: verdict.reason || 'proof refused', program: programHex, proof: proofHex }
    }
    const marksHex = toHex(fixedBytes(verdict.marks))
    const outputHex = options.output !== undefined ? hashHex(options.output, 'output') : undefined
    await this.options.ledger.commitLawCheck(
      { program: programHex, law: lawHex, proof: proofHex, marks: marksHex },
      options.authorTimeMs !== undefined ? { authorTimeMs: options.authorTimeMs } : undefined,
    )
    const commit = lawCommit(lawHex, programHex, proofHex, this.signer.id, marksHex)
    const claim = signLawClaim(this.options.ledger.session.logId, this.signer, {
      law: lawHex,
      program: programHex,
      proof: proofHex,
      marks: marksHex,
      output: outputHex ?? null,
    })
    return {
      status: 'committed',
      committed: {
        law: lawHex,
        program: programHex,
        proof: proofHex,
        marks: marksHex,
        commit,
        ...(outputHex !== undefined ? { output: outputHex } : {}),
        claim,
      },
    }
  }

  /** How many enrolled checkers have committed to `(program, law)` so far vs the `L + 1` threshold. */
  commitProgress(program: Uint8Array | string, law: Uint8Array | string): {
    readonly committed: number
    readonly needed: number
    readonly ready: boolean
    readonly checkers: readonly string[]
  } {
    const policy = this.options.ledger.lawPolicy()
    const needed = policy ? policy.liars + 1 : Infinity
    const commits = this.options.ledger.lawCommits({ program, law })
    const checkers = commits.map(c => c.checker)
    return { committed: checkers.length, needed, ready: Number.isFinite(needed) && checkers.length >= needed, checkers }
  }

  /** Phase-2 reveal: submit `law_show` (`by: 'claims'`) once `L + 1` enrolled checkers committed and signed identical `marks`. */
  async reveal(
    committed: CommittedLawCheck,
    peerClaims: readonly LawClaim[] = [],
    options: { readonly authorTimeMs?: number } = {},
  ): Promise<ShownRecord> {
    const seen = new Set<string>()
    const claims: LawClaim[] = []
    for (const c of [committed.claim, ...peerClaims]) {
      if (!seen.has(c.checker)) {
        seen.add(c.checker)
        claims.push(c)
      }
    }
    claims.sort((a, b) => (a.checker < b.checker ? -1 : a.checker > b.checker ? 1 : 0))
    return await this.options.ledger.showLaw(
      {
        program: committed.program,
        law: committed.law,
        by: 'claims',
        from: committed.proof,
        marks: committed.marks,
        ...(committed.output !== undefined ? { output: committed.output } : {}),
        claims,
      },
      options.authorTimeMs !== undefined ? { authorTimeMs: options.authorTimeMs } : undefined,
    )
  }

  /** Co-sign and submit `law_convict` by `L + 1` enrolled checkers to permanently revoke a false `shown` record. */
  async convict(
    params: {
      readonly law: Uint8Array | string
      readonly program: Uint8Array | string
      readonly proof: Uint8Array | string
      readonly reason: string
    },
    refuters: readonly LawCheckerSigner[],
    options: { readonly authorTimeMs?: number } = {},
  ): Promise<ShownRecord> {
    const law = hashHex(params.law, 'law'), program = hashHex(params.program, 'program'), proof = hashHex(params.proof, 'proof')
    const signed = signLawRefutation(this.options.ledger.session.logId, refuters, { law, program, proof, reason: params.reason })
    return await this.options.ledger.convictLaw(
      { law, program, proof, reason: params.reason, refuters: signed.refuters, signatures: signed.signatures },
      options.authorTimeMs !== undefined ? { authorTimeMs: options.authorTimeMs } : undefined,
    )
  }

  /** Derive `(program, toLaw)` via `by: 'lemma'` once `(program, fromLaw)` and `(lemmaProgramId(fromLaw, toLaw), toLaw)` are shown. */
  async admitByLemma(
    program: Uint8Array | string,
    fromLaw: Uint8Array | string,
    toLaw: Uint8Array | string,
    options: { readonly authorTimeMs?: number } = {},
  ): Promise<ShownRecord> {
    return await this.options.ledger.showLaw(
      {
        program: hashHex(program, 'program'),
        law: hashHex(toLaw, 'law'),
        by: 'lemma',
        from: hashHex(fromLaw, 'fromLaw'),
      },
      options.authorTimeMs !== undefined ? { authorTimeMs: options.authorTimeMs } : undefined,
    )
  }
}

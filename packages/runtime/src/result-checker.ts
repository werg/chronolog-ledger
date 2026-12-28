import { equalBytes, ownHash, planId, statementDigest, toHex, type SignedStatement } from '@chronolog-ledger/core'
import {
  approve, draw, idOf, keySigner, recordResult, resultAt, signDrawn,
  type IntentPlan, type Signer, type Speaking, type Thing,
} from '@chronolog-ledger/kit'
import type { LedgerSession } from './ledger-session.js'

/** Deterministic local evaluator for a Chronolog derivation id (`run`); returns `null` if inputs or module are unavailable. */
export type ProcessResultEvaluator = (run: Uint8Array) => Promise<Uint8Array | null>

export interface CheckProcessResultOptions {
  readonly ledger: LedgerSession
  /** The checker account (`crates/contracts/account`) that holds recorded process results as notes. */
  readonly checkers: Thing & { readonly thing: Uint8Array }
  /** Chronolog derivation id identifying the program, inputs and limits. */
  readonly run: Uint8Array
  /** Local evaluator for `run`. */
  readonly evaluate: ProcessResultEvaluator
  /** How this checker speaks for `checkers`. Defaults to `{ signers: [signer.principalId] }`. */
  readonly by?: Speaking
  /** Local checker signer used for off-chain approvals or signatures on the deal. Defaults to `keySigner(ledger.session.identity)`. */
  readonly signer?: Signer
  /** Additional local signers when `by` names multiple keys. */
  readonly signers?: readonly Signer[]
  /**
   * Optional peer-proposed output to verify before signing or recording.
   * If local evaluation disagrees with `proposed`, returns `{ status: 'diverged', expected, proposed }`
   * without signing any statement or submitting anything.
   */
  readonly proposed?: Uint8Array
  /**
   * - `'record'` (default): build the deterministic `recordResult` deal (attaching any peer `approvals`) and submit it to `ledger`.
   * - `'approve'`: return a signed off-chain `SignedStatement` (`approve`) for the deterministic plan without submitting.
   */
  readonly mode?: 'record' | 'approve'
  /** Peer approval statements (`approve`) collected from other checkers for the same `(checkers, run, output)`. */
  readonly approvals?: readonly SignedStatement[]
  /** Whole public keys of peer signers (e.g. peers whose `approvals` are attached) so the session can verify them. */
  readonly keys?: readonly Uint8Array[]
  /** Optional retryable command id when submitting (`mode === 'record'`). Defaults to `'result:' + hex(once.id)`. */
  readonly commandId?: string
  readonly authorTimeMs?: number
}

export type CheckProcessResultOutcome =
  | { readonly status: 'already_recorded'; readonly output: Uint8Array }
  | { readonly status: 'unavailable' }
  | { readonly status: 'diverged'; readonly expected: Uint8Array; readonly proposed: Uint8Array }
  | {
      readonly status: 'approved'
      readonly output: Uint8Array
      readonly plan: IntentPlan
      readonly planHash: Uint8Array
      readonly statement: SignedStatement
      readonly publicKey: Uint8Array
      readonly publicKeys: readonly Uint8Array[]
    }
  | {
      readonly status: 'recorded'
      readonly output: Uint8Array
      readonly plan: IntentPlan
      readonly planHash: Uint8Array
      readonly factId: string
      readonly outcome: 'accepted'
    }
  | {
      readonly status: 'pending'
      readonly output: Uint8Array
      readonly plan: IntentPlan
      readonly planHash: Uint8Array
      readonly factId: string
      readonly outcome: 'pending'
    }
  | {
      readonly status: 'refused'
      readonly output: Uint8Array
      readonly plan: IntentPlan
      readonly planHash: Uint8Array
      readonly factId: string
      readonly outcome: string
    }

function dedupeBytes(items: readonly Uint8Array[]): Uint8Array[] {
  const seen = new Set<string>(), out: Uint8Array[] = []
  for (const item of items) {
    const key = toHex(item)
    if (!seen.has(key)) {
      seen.add(key)
      out.push(item)
    }
  }
  return out
}

function dedupeSigners(signers: readonly Signer[]): Signer[] {
  const seen = new Set<string>(), out: Signer[] = []
  for (const signer of signers) {
    const key = toHex(signer.principalId)
    if (!seen.has(key)) {
      seen.add(key)
      out.push(signer)
    }
  }
  return out
}

function dedupeStatements(statements: readonly SignedStatement[]): SignedStatement[] {
  const seen = new Set<string>(), out: SignedStatement[] = []
  for (const statement of statements) {
    const key = toHex(statementDigest(statement.core))
    if (!seen.has(key)) {
      seen.add(key)
      out.push(statement)
    }
  }
  return out
}

function resolveSigners(ledger: LedgerSession, options: Pick<CheckProcessResultOptions, 'signer' | 'signers'>): Signer[] {
  if (options.signer) return dedupeSigners([options.signer, ...(options.signers ?? [])])
  if (options.signers?.length) return dedupeSigners(options.signers)
  return [keySigner(ledger.session.identity)]
}

/**
 * Deterministic process-result checker runner:
 * 1. Reads `resultAt(checkers, run)` on `ledger`; if already recorded, skips evaluation and returns `{ status: 'already_recorded', output }`.
 * 2. Evaluates `run` via `evaluate(run)`; if `null`, returns `{ status: 'unavailable' }`.
 * 3. If `proposed` is supplied and differs from the locally evaluated output, returns `{ status: 'diverged', expected, proposed }` and NEVER signs.
 * 4. Builds the deterministic `recordResult(checkers, by, run, output)` plan and either signs an off-chain approval (`mode: 'approve'`) or submits it (`mode: 'record'`).
 */
export async function checkProcessResult(options: CheckProcessResultOptions): Promise<CheckProcessResultOutcome> {
  const { ledger, checkers, run, evaluate, proposed } = options
  const place = resultAt(checkers, run)
  const existing = await ledger.state(place.at, place.key)
  if (existing !== null) {
    return { status: 'already_recorded', output: existing }
  }

  const output = await evaluate(run)
  if (output === null) {
    return { status: 'unavailable' }
  }
  if (proposed !== undefined && !equalBytes(output, proposed)) {
    return { status: 'diverged', expected: output, proposed }
  }

  const allSigners = resolveSigners(ledger, options)
  const speaking: Speaking = options.by ?? { signers: allSigners.map(s => s.principalId) }
  const statements = dedupeStatements(options.approvals ?? [])
  const plan: IntentPlan = {
    ...recordResult(checkers, speaking, run, output),
    ...(statements.length ? { statements } : {}),
  }
  const terms = await ledger.terms()
  const drawn = await draw(terms, plan, below => ledger.needs(below))
  const planHash = planId(drawn.deal, ownHash(drawn.own))

  if (options.mode === 'approve') {
    const statement = approve(terms, drawn, ...allSigners)
    const publicKeys = allSigners.map(s => s.publicKey)
    return { status: 'approved', output, plan, planHash, statement, publicKey: publicKeys[0]!, publicKeys }
  }

  const keys = dedupeBytes([...allSigners.map(s => s.publicKey), ...(options.keys ?? [])])
  const commandId = options.commandId ?? 'result:' + toHex(drawn.deal.once.id)
  const { factId, outcome } = await ledger.submit(signDrawn(terms, drawn, allSigners), {
    commandId,
    keys,
    approved: idOf(drawn),
    ...(options.authorTimeMs !== undefined ? { authorTimeMs: options.authorTimeMs } : {}),
  })
  if (outcome === 'accepted') return { status: 'recorded', output, plan, planHash, factId, outcome }
  if (outcome === 'pending') return { status: 'pending', output, plan, planHash, factId, outcome }
  return { status: 'refused', output, plan, planHash, factId, outcome }
}

export interface ResultCheckerOptions {
  readonly ledger: LedgerSession
  readonly checkers: Thing & { readonly thing: Uint8Array }
  readonly evaluate: ProcessResultEvaluator
  readonly by?: Speaking
  readonly signer?: Signer
  readonly signers?: readonly Signer[]
  readonly keys?: readonly Uint8Array[]
}

/** Stateful runner bound to one replica, checker account, signer and evaluator. */
export class ResultChecker {
  constructor(private readonly options: ResultCheckerOptions) {}

  /** Read the already-recorded output for `run`, or `null` if none stands on the ledger yet. */
  async read(run: Uint8Array): Promise<Uint8Array | null> {
    const place = resultAt(this.options.checkers, run)
    return await this.options.ledger.state(place.at, place.key)
  }

  /** Run `checkProcessResult` for `run` with optional per-call overrides. */
  check(
    run: Uint8Array,
    overrides: Omit<CheckProcessResultOptions, 'ledger' | 'checkers' | 'evaluate' | 'run'> = {},
  ): Promise<CheckProcessResultOutcome> {
    const keys = dedupeBytes([...(this.options.keys ?? []), ...(overrides.keys ?? [])])
    return checkProcessResult({ ...this.options, ...overrides, run, keys })
  }

  /** Evaluate `run` (verifying `proposed` if supplied) and return a signed approval statement without submitting. */
  approve(run: Uint8Array, proposed?: Uint8Array): Promise<CheckProcessResultOutcome> {
    return this.check(run, { mode: 'approve', ...(proposed !== undefined ? { proposed } : {}) })
  }

  /** Evaluate `run` (verifying `proposed` if supplied) and submit the deterministic `recordResult` deal. */
  record(
    run: Uint8Array,
    options: Pick<CheckProcessResultOptions, 'proposed' | 'approvals' | 'keys' | 'commandId' | 'authorTimeMs'> = {},
  ): Promise<CheckProcessResultOutcome> {
    return this.check(run, { ...options, mode: 'record' })
  }
}

import { equalBytes, utf8, type SignedStatement } from '@chronolog-ledger/core'
import {
  keySigner, provedRunStatement, signProvedRun,
  type Contract, type LedgerId, type ProvedRunStatement, type Signer, type Speaking,
} from '@chronolog-ledger/kit'
import type { LedgerSession } from './ledger-session.js'
import { provedRun, type HandedProof, type ProvedRun, type ProvedRunOptions } from './proved-run.js'
import { checkProcessResult, type CheckProcessResultOutcome } from './result-checker.js'

/** Parses or validates a verified ZK run into canonical output bytes to commit on-ledger (throw to refuse). */
export type ProvedOutputMapper = (run: ProvedRun) => Uint8Array

export interface CheckProvedRunBase {
  /** The handed `wasm-native/v1` proof bundle to verify. */
  readonly proof: HandedProof
  /** Verification constraints (`program`, `place`, `maxFuel`, `expect`, `hiddenPrograms`, `moduleRoots`, etc.). */
  readonly verify: ProvedRunOptions
  /** Optional parser/validator turning the verified `ProvedRun` into canonical output bytes. Defaults to UTF-8 bytes of `stdout`. */
  readonly outputOf?: ProvedOutputMapper
  /** Optional peer-proposed output bytes; if local verified output disagrees, refuses to sign (`status: 'diverged'`). */
  readonly proposed?: Uint8Array
}

export interface CheckProvedRunStatementOptions extends CheckProvedRunBase {
  readonly mode: 'statement'
  readonly ledger: LedgerId
  /** The program to name in the `ProvedRunStatement`: needed for a hidden one alone. For any other it is the one that was proved, and nothing else can be signed. */
  readonly program?: Uint8Array
  readonly signers: readonly Signer[]
}

export interface CheckProvedRunAccountOptions extends CheckProvedRunBase {
  readonly mode: 'approve' | 'record'
  readonly ledger: LedgerSession
  /** M-of-N checker `account` contract recording verified outputs as notes (`recordProvedRun`). */
  readonly checkers: Contract
  readonly by?: Speaking
  readonly signer?: Signer
  readonly signers?: readonly Signer[]
  readonly approvals?: readonly SignedStatement[]
  readonly keys?: readonly Uint8Array[]
  readonly commandId?: string
  readonly authorTimeMs?: number
}

export type CheckProvedRunOptions = CheckProvedRunStatementOptions | CheckProvedRunAccountOptions

export type CheckProvedRunOutcome =
  | { readonly status: 'invalid'; readonly reason: string }
  | { readonly status: 'diverged'; readonly verified: ProvedRun; readonly expected: Uint8Array; readonly proposed: Uint8Array }
  | {
      readonly status: 'signed'
      readonly verified: ProvedRun
      readonly output: Uint8Array
      readonly statement: ProvedRunStatement
      readonly signed: SignedStatement
    }
  | (CheckProcessResultOutcome & { readonly verified: ProvedRun })

/**
 * Verifies a `wasm-native/v1` ZK proof off-chain and settles its output onto a ledger either as:
 * - `mode: 'statement'`: an ML-DSA-65 signed `ProvedRunStatement` (single or M-of-N verifiers), or
 * - `mode: 'approve'` / `'record'`: an M-of-N threshold-approved note on a checker `account` contract (`ResultChecker` flow).
 *
 * Never signs or submits when proof verification fails, exceeds `maxFuel`, fails `outputOf`, or disagrees with `proposed`.
 */
export async function checkProvedRun(options: CheckProvedRunOptions): Promise<CheckProvedRunOutcome> {
  let verified: ProvedRun
  let output: Uint8Array
  try {
    verified = await provedRun(options.proof, options.verify)
    output = options.outputOf ? options.outputOf(verified) : utf8(verified.stdout)
  } catch (error) {
    return { status: 'invalid', reason: error instanceof Error ? error.message : String(error) }
  }

  if (options.proposed !== undefined && !equalBytes(output, options.proposed)) {
    return { status: 'diverged', verified, expected: output, proposed: options.proposed }
  }

  if (options.mode === 'statement') {
    const proved = verified.open.program, program = proved ?? options.program
    if (proved && options.program && !equalBytes(proved, options.program)) {
      return { status: 'invalid', reason: 'PROVED_RUN_OTHER_PROGRAM: the proof is of another program than the statement would name' }
    }
    if (!program) {
      return { status: 'invalid', reason: 'PROVED_RUN_NO_PROGRAM: supply program for the ProvedRunStatement of a hidden program' }
    }
    const statement = provedRunStatement({
      run: verified.run,
      program,
      place: options.verify.place,
      output,
      fuelUsed: verified.fuelUsed,
    })
    const signed = signProvedRun(options.ledger, statement, options.signers)
    return { status: 'signed', verified, output, statement, signed }
  }

  const outcome = await checkProcessResult({
    ledger: options.ledger,
    checkers: options.checkers,
    run: verified.run,
    evaluate: async () => output,
    proposed: options.proposed,
    mode: options.mode,
    by: options.by,
    signer: options.signer,
    signers: options.signers,
    approvals: options.approvals,
    keys: options.keys,
    commandId: options.commandId,
    authorTimeMs: options.authorTimeMs,
  })
  return { ...outcome, verified }
}

export interface ZkProofCheckerOptions {
  readonly ledger: LedgerSession
  /** Optional M-of-N checker `account` contract for `approve` / `record` modes. */
  readonly checkers?: Contract
  readonly by?: Speaking
  readonly signer?: Signer
  readonly signers?: readonly Signer[]
  readonly keys?: readonly Uint8Array[]
  readonly hiddenPrograms?: ReadonlySet<string>
  readonly moduleRoots?: ProvedRunOptions['moduleRoots']
  readonly verifiedBatches?: Set<string>
}

/** Stateful ZK proof verifier bound to one replica/signer, supporting both signed `ProvedRunStatement`s and M-of-N checker accounts. */
export class ZkProofChecker {
  private readonly batches: Set<string>
  constructor(private readonly options: ZkProofCheckerOptions) {
    this.batches = options.verifiedBatches ?? new Set<string>()
  }

  private resolveSigners(overrides?: { readonly signer?: Signer; readonly signers?: readonly Signer[] }): Signer[] {
    const list: Signer[] = []
    if (overrides?.signer) list.push(overrides.signer)
    else if (this.options.signer) list.push(this.options.signer)
    if (overrides?.signers?.length) list.push(...overrides.signers)
    else if (this.options.signers?.length) list.push(...this.options.signers)
    if (list.length === 0) list.push(keySigner(this.options.ledger.session.identity))
    return list
  }

  private verifyOptions(verify: ProvedRunOptions): ProvedRunOptions {
    return {
      ...(this.options.hiddenPrograms !== undefined ? { hiddenPrograms: this.options.hiddenPrograms } : {}),
      ...(this.options.moduleRoots !== undefined ? { moduleRoots: this.options.moduleRoots } : {}),
      ...verify,
      verifiedBatches: verify.verifiedBatches ?? this.batches,
    }
  }

  /** Verify `proof` and sign a canonical `ProvedRunStatement`. */
  async signStatement(
    proof: HandedProof,
    verify: ProvedRunOptions,
    options: { readonly outputOf?: ProvedOutputMapper; readonly proposed?: Uint8Array; readonly program?: Uint8Array; readonly signers?: readonly Signer[] } = {},
  ): Promise<CheckProvedRunOutcome> {
    const { logId, domainId } = await this.options.ledger.terms()
    return checkProvedRun({
      mode: 'statement',
      ledger: { logId, domainId },
      proof,
      verify: this.verifyOptions(verify),
      outputOf: options.outputOf,
      proposed: options.proposed,
      program: options.program,
      signers: this.resolveSigners({ signers: options.signers }),
    })
  }

  /** Verify `proof` and sign an off-chain M-of-N approval for `recordProvedRun` on `checkers`. */
  approve(
    proof: HandedProof,
    verify: ProvedRunOptions,
    options: { readonly checkers?: Contract; readonly outputOf?: ProvedOutputMapper; readonly proposed?: Uint8Array; readonly by?: Speaking } = {},
  ): Promise<CheckProvedRunOutcome> {
    const checkers = options.checkers ?? this.options.checkers
    if (!checkers) throw new Error('ZK_CHECKER_NO_ACCOUNT: supply checkers contract for approve mode')
    return checkProvedRun({
      mode: 'approve',
      ledger: this.options.ledger,
      checkers,
      proof,
      verify: this.verifyOptions(verify),
      outputOf: options.outputOf,
      proposed: options.proposed,
      by: options.by ?? this.options.by,
      signer: this.options.signer,
      signers: this.options.signers,
      keys: this.options.keys,
    })
  }

  /** Verify `proof` and submit `recordProvedRun` on `checkers` (attaching any peer `approvals`). */
  record(
    proof: HandedProof,
    verify: ProvedRunOptions,
    options: {
      readonly checkers?: Contract
      readonly outputOf?: ProvedOutputMapper
      readonly proposed?: Uint8Array
      readonly by?: Speaking
      readonly approvals?: readonly SignedStatement[]
      readonly keys?: readonly Uint8Array[]
      readonly commandId?: string
      readonly authorTimeMs?: number
    } = {},
  ): Promise<CheckProvedRunOutcome> {
    const checkers = options.checkers ?? this.options.checkers
    if (!checkers) throw new Error('ZK_CHECKER_NO_ACCOUNT: supply checkers contract for record mode')
    return checkProvedRun({
      mode: 'record',
      ledger: this.options.ledger,
      checkers,
      proof,
      verify: this.verifyOptions(verify),
      outputOf: options.outputOf,
      proposed: options.proposed,
      by: options.by ?? this.options.by,
      signer: this.options.signer,
      signers: this.options.signers,
      approvals: options.approvals,
      keys: [...(this.options.keys ?? []), ...(options.keys ?? [])],
      commandId: options.commandId,
      authorTimeMs: options.authorTimeMs,
    })
  }
}

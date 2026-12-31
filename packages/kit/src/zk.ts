import { codec, concatBytes, fixedBytes, prefixedHash, sha256, statementType, uint32be, utf8, type Of, type SignedStatement } from '@chronolog-ledger/core'
import { type Speaking } from './account.js'
import { signStatement, type Contract, type IntentPlan, type LedgerId, type Signer } from './intent.js'
import { recordResult, resultAt } from './results.js'

/**
 * Reusable L2 ZK proof-to-ledger settlement primitives (Spec 23, Spec 25).
 *
 * Arbitrary off-chain or private Wasm runs proved under Chronolog's `wasm-native/v1` proof system
 * (`@chronolog-ledger/runtime` `provedRun` / `ZkProofChecker`) settle onto any ledger contract in one of two ways:
 * 1. **Signed statement (`ProvedRunStatement`):** 1 or M-of-N ML-DSA-65 verifiers sign the canonical statement
 *    binding `(run, program, place, outputHash, fuelUsed)` for a contract that verifies statements directly.
 * 2. **M-of-N checker account (`recordProvedRun` / `provedRunAt`):** an `account` contract records the verified
 *    output bytes as a note under `run`, readable by any other contract via `reads` without trusting a single key.
 */
const { id, record, u64 } = codec

/** Canonical statement type name for verified `wasm-native/v1` runs. */
export const PROVED_RUN_STATEMENT_NAME = 'chronolog-ledger/proved-run/v1'
export const PROVED_RUN_STATEMENT_TYPE = statementType(PROVED_RUN_STATEMENT_NAME)

/** Canonical statement binding a verified Wasm-native proof to a ledger deal. */
export const ProvedRunStatement = record({
  run: id,
  program: id,
  place: id,
  outputHash: id,
  fuelUsed: u64,
})
export type ProvedRunStatement = Of<typeof ProvedRunStatement>

/**
 * Canonical 32-byte `place` binding a `wasm-native/v1` proof to one ledger, one contract, one domain tag,
 * and one canonical question payload. Replaying a proof across ledgers, contracts, or questions fails verification.
 */
export function zkRunPlace(
  { logId, domainId }: LedgerId,
  contract: Uint8Array,
  tag: string,
  question: Uint8Array,
): Uint8Array {
  const domain = utf8(domainId), tagBytes = utf8(tag)
  return prefixedHash(
    'chronolog-ledger/zk-run/v1',
    fixedBytes(logId),
    uint32be(domain.length),
    domain,
    fixedBytes(contract),
    uint32be(tagBytes.length),
    tagBytes,
    uint32be(question.length),
    question,
  )
}

/** Build a `ProvedRunStatement` from a verified run's ids, output bytes, and metered fuel. */
export function provedRunStatement(params: {
  readonly run: Uint8Array
  readonly program: Uint8Array
  readonly place: Uint8Array
  readonly output: Uint8Array | string
  readonly fuelUsed: bigint
}): ProvedRunStatement {
  const bytes = typeof params.output === 'string' ? utf8(params.output) : params.output
  return {
    run: fixedBytes(params.run),
    program: fixedBytes(params.program),
    place: fixedBytes(params.place),
    outputHash: sha256(bytes),
    fuelUsed: params.fuelUsed,
  }
}

/** Sign a `ProvedRunStatement` with one or more ML-DSA-65 verifier signers. */
export const signProvedRun = (
  ledger: LedgerId,
  statement: ProvedRunStatement,
  verifiers: readonly Signer[],
): SignedStatement => signStatement(ledger, PROVED_RUN_STATEMENT_TYPE, ProvedRunStatement, statement, verifiers)

/**
 * Record a ZK-verified run's output bytes on an M-of-N checker `account` contract (`results.ts`).
 * Every checker that verifies the proof constructs this exact deterministic plan, signs `approve`,
 * and any party submits the threshold-approved deal.
 */
export const recordProvedRun = (checkers: Contract, by: Speaking, run: Uint8Array, output: Uint8Array): IntentPlan =>
  recordResult(checkers, by, run, output)

/** State location (`{ at, key }`) where `recordProvedRun` stores the verified output for `run`, for contract `reads`. */
export const provedRunAt = (checkers: Contract, run: Uint8Array): { readonly at: Uint8Array; readonly key: Uint8Array } =>
  resultAt(checkers, run)

/** Deterministic 32-byte digest over an ordered list of shard outputs (for multi-shard L2 ZK evaluations). */
export const shardOutputsDigest = (outputs: readonly Uint8Array[]): Uint8Array =>
  prefixedHash('chronolog-ledger/zk-shards/v1', ...outputs.map(o => concatBytes(uint32be(o.length), o)))

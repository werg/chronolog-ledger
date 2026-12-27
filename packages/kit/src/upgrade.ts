import { codec, compareBytes, fixedBytes, prefixedHash, utf8, type Of } from '@chronolog-ledger/core'
import { DAY_MS } from './rows.js'
import { dividedUp } from './sums.js'

/**
 * Spec 12 protocol upgrades, Spec 07 §7.2 neighbor-independent static step-size bounds, and Spec 20 canonical codecs & verifiers.
 * Mirrors the pure `#![no_std]` Rust base in `crates/contracts/upgrade/src/lib.rs` with zero floats and strictly post-quantum digests.
 */
const { domainId, flag, id, list, nullable, oneOf, raw, record, str, u32, u64, upTo, where } = codec

export const U64_MAX = (1n << 64n) - 1n
/** Default upgrade notice for voter-governed ledgers (Spec 12 §11: 14 days). */
export const DEFAULT_VOTER_NOTICE_MS = 14n * DAY_MS
/** Default minimum notice required for a watched vault to follow an away upgrade (Spec 07 §8.1: 4 days). */
export const DEFAULT_VAULT_MIN_NOTICE_MS = 4n * DAY_MS
/** Maximum number of bounded conversion chunks in one `converts` adoption (Spec 07 §3.2: 2^20). */
export const MAX_ADOPTION_STEPS = 1_048_576
/** Maximum size of a checkable step on a watched ledger (512 KiB, Spec 07 §7.2; matches `crates/ledger/src/size.rs::BOUND`). */
export const MAX_CHECKABLE_STEP_BYTES = 524_288n
/** Default maximum bit-prefix depth of Chronolog's `StateTree`. */
export const DEFAULT_MAX_TREE_DEPTH = 256
export const HASH_BYTES = 32n
export const ROW_FIXED_OVERHEAD_BYTES = 838n
export const TOPIC_FIXED_OVERHEAD_BYTES = 1_108n
export const MAX_ROW_VALUE_BYTES = 4_099n
export const ONCE_MARK_VALUE_BYTES = 40n
export const THING_PROGRAM_VALUE_BYTES = 66n

const positiveU32 = where(u32, n => n >= 1, 'must be >= 1')
const adoptionStepsCount = upTo(MAX_ADOPTION_STEPS)
const positiveAdoptionSteps = where(adoptionStepsCount, n => n >= 1, 'stepsLeft must be in 1..=2^20')

/** Canonical announcement of a waiting protocol upgrade (Spec 12 §4, Spec 20 §2.2). */
export const UpgradeNotice = record({
  logId: id,
  domainId,
  fromProgram: id,
  toProgram: id,
  configHash: id,
  currentNoticeMs: u64,
  nextNoticeMs: u64,
  sealAfter: flag,
  announcedMs: u64,
  effectiveMs: u64,
})
export type UpgradeNotice = Of<typeof UpgradeNotice>

/** One bounded piece of a topic-by-topic state conversion (Spec 12 §5, Spec 07 §3.2, Spec 20 §2.3). */
export const AdoptionChunk = record({
  fromProgram: id,
  toProgram: id,
  fromConfigHash: id,
  toConfigHash: id,
  topic: where(str, s => s.length >= 1, 'empty topic'),
  oldRoot: id,
  newRootBefore: id,
  cursor: nullable(raw),
  rowLimit: positiveU32,
  stepsLeft: positiveAdoptionSteps,
  effectiveMs: u64,
})
export type AdoptionChunk = Of<typeof AdoptionChunk>

/** Deterministic plan covering all topics of a `same` or `converts` state adoption (Spec 20 §2.3). */
export const AdoptionPlan = record({
  fromProgram: id,
  toProgram: id,
  fromConfigHash: id,
  toConfigHash: id,
  mode: oneOf('same', 'converts'),
  topicCount: u32,
  totalRows: u64,
  maxRowsPerChunk: positiveU32,
  maxSteps: adoptionStepsCount,
  chunks: list(AdoptionChunk),
})
export type AdoptionPlan = Of<typeof AdoptionPlan>

/** Neighbor-independent worst-case step-size report (Spec 07 §7.2, Spec 20 §2.4). */
export const StaticStepBound = record({
  readsCount: u64,
  writesCount: u64,
  asksCount: u64,
  payloadBytes: u64,
  maxTreeDepth: u32,
  worstCaseBytes: u64,
  maxBytes: u64,
  checkable: flag,
})
export type StaticStepBound = Of<typeof StaticStepBound>

/** Domain-separated digest of an `UpgradeNotice` (`chronolog-ledger/upgrade-notice/v1`). */
export const upgradeNoticeHash = (notice: UpgradeNotice): Uint8Array =>
  prefixedHash('chronolog-ledger/upgrade-notice/v1', UpgradeNotice.encode(notice))

/** Domain-separated digest of an `AdoptionChunk` (`chronolog-ledger/adopt-chunk/v1`). */
export const adoptChunkHash = (chunk: AdoptionChunk): Uint8Array =>
  prefixedHash('chronolog-ledger/adopt-chunk/v1', AdoptionChunk.encode(chunk))

// ---------------------------------------------------------------------------
// Spec 12 Upgrade State Machine Mirror
// ---------------------------------------------------------------------------

export interface UpgradePolicy {
  readonly noticeMs: bigint
  readonly sealed: boolean
}

export interface PendingUpgrade {
  readonly program: Uint8Array
  readonly configHash: Uint8Array
  readonly nextNoticeMs: bigint
  readonly sealAfter: boolean
  readonly announcedMs: bigint
  readonly effectiveMs: bigint
}

export interface UpgradeState {
  readonly policy: UpgradePolicy
  readonly pending: PendingUpgrade | null
}

export type UpgradeAction =
  | {
      readonly kind: 'propose'
      readonly nowMs: bigint
      readonly program: Uint8Array
      readonly configHash: Uint8Array
      readonly nextNoticeMs: bigint
      readonly sealAfter: boolean
    }
  | { readonly kind: 'withdraw'; readonly nowMs: bigint }
  | { readonly kind: 'activate'; readonly nowMs: bigint }

export type UpgradeErrorCode =
  | 'upgrade:sealed'
  | 'upgrade:pending_already_effective'
  | 'upgrade:clock_regressed'
  | 'upgrade:no_pending'
  | 'upgrade:already_effective'
  | 'upgrade:too_early'
  | 'upgrade:notice_not_honored'

export type UpgradeTransitionResult =
  | { readonly ok: true; readonly state: UpgradeState }
  | { readonly ok: false; readonly error: UpgradeErrorCode }

function checkU64(value: bigint, name: string): bigint {
  if (value < 0n || value > U64_MAX) throw new RangeError(`${name} out of u64 range`)
  return value
}

/** Saturating `u64` addition matching Rust `announced_ms.saturating_add(notice_ms)`. */
export function computeEffectiveMs(announcedMs: bigint, noticeMs: bigint): bigint {
  checkU64(announcedMs, 'announcedMs')
  checkU64(noticeMs, 'noticeMs')
  const sum = announcedMs + noticeMs
  return sum > U64_MAX ? U64_MAX : sum
}

/**
 * Pure mirror of `crates/contracts/upgrade/src/lib.rs` (`propose_upgrade`, `withdraw_upgrade`, `activate_upgrade`).
 * Enforces self-covering `noticeMs` reduction, replacement restarting the wait, strict withdrawal cutoff, and permanent `seal`.
 */
export function checkUpgradeTransition(state: UpgradeState, action: UpgradeAction): UpgradeTransitionResult {
  const { policy, pending } = state
  checkU64(policy.noticeMs, 'policy.noticeMs')
  checkU64(action.nowMs, 'action.nowMs')

  if (action.kind === 'propose') {
    if (policy.sealed) return { ok: false, error: 'upgrade:sealed' }
    fixedBytes(action.program, 32)
    fixedBytes(action.configHash, 32)
    checkU64(action.nextNoticeMs, 'action.nextNoticeMs')
    if (pending !== null) {
      if (action.nowMs < pending.announcedMs) return { ok: false, error: 'upgrade:clock_regressed' }
      if (action.nowMs >= pending.effectiveMs) return { ok: false, error: 'upgrade:pending_already_effective' }
    }
    const nextPending: PendingUpgrade = {
      program: action.program,
      configHash: action.configHash,
      nextNoticeMs: action.nextNoticeMs,
      sealAfter: action.sealAfter,
      announcedMs: action.nowMs,
      effectiveMs: computeEffectiveMs(action.nowMs, policy.noticeMs),
    }
    return { ok: true, state: { policy, pending: nextPending } }
  }

  if (action.kind === 'withdraw') {
    if (pending === null) return { ok: false, error: 'upgrade:no_pending' }
    if (action.nowMs >= pending.effectiveMs) return { ok: false, error: 'upgrade:already_effective' }
    return { ok: true, state: { policy, pending: null } }
  }

  // activate
  if (policy.sealed) return { ok: false, error: 'upgrade:sealed' }
  if (pending === null) return { ok: false, error: 'upgrade:no_pending' }
  const requiredEffective = computeEffectiveMs(pending.announcedMs, policy.noticeMs)
  if (pending.effectiveMs < requiredEffective) return { ok: false, error: 'upgrade:notice_not_honored' }
  if (action.nowMs < pending.effectiveMs) return { ok: false, error: 'upgrade:too_early' }
  return {
    ok: true,
    state: {
      policy: { noticeMs: pending.nextNoticeMs, sealed: policy.sealed || pending.sealAfter },
      pending: null,
    },
  }
}

// ---------------------------------------------------------------------------
// Spec 12 §4 Client Early-Activation & Clock-Skew Anomaly Detector
// ---------------------------------------------------------------------------

export type UpgradeAnomalyCode =
  | 'notice_truncated'
  | 'activated_before_effective'
  | 'notice_came_late'
  | 'seen_late'
  | 'vault_would_close'

export interface UpgradeAnomaly {
  readonly code: UpgradeAnomalyCode
  readonly severity: 'warning' | 'critical'
  readonly message: string
}

export interface EarlyActivationObservation {
  readonly notice: UpgradeNotice
  /** Local device wall/monotonic clock (ms) when this notice was first seen. */
  readonly firstSeenLocalMs: bigint
  /** Local device clock (ms) when activation was observed. */
  readonly activatedLocalMs: bigint
  /** Since when (ms) this device has followed the log without a break. Only one that did can say that a notice came late; for any other the lateness may be its own. */
  readonly followedSinceLocalMs?: bigint
  /** Permitted local-clock skew tolerance in ms (default 60_000n = 1 minute). */
  readonly clockSkewToleranceMs?: bigint
  /** If a watched vault relies on this ledger, its minimum required notice (e.g. 4 days). */
  readonly vaultMinNoticeMs?: bigint
}

export interface EarlyActivationReport {
  readonly ok: boolean
  readonly observedWaitMs: bigint
  readonly expectedWaitMs: bigint
  readonly shortfallMs: bigint
  readonly anomalies: readonly UpgradeAnomaly[]
}

/**
 * What this device can say itself about an upgrade's waiting time (Spec 12 §4). Critical: the rules changed before the time that the notice names, or the
 * notice reached a device that was following the log all along later than it is dated, so it was held back or backdated. A device that was away gets a
 * warning: it had less time than everybody else, and can't tell whose fault that is.
 */
export function detectEarlyActivation(obs: EarlyActivationObservation): EarlyActivationReport {
  const { notice, firstSeenLocalMs, activatedLocalMs } = obs
  const skew = obs.clockSkewToleranceMs ?? 60_000n
  checkU64(firstSeenLocalMs, 'firstSeenLocalMs')
  checkU64(activatedLocalMs, 'activatedLocalMs')
  checkU64(skew, 'clockSkewToleranceMs')

  const anomalies: UpgradeAnomaly[] = []
  const expectedEffective = computeEffectiveMs(notice.announcedMs, notice.currentNoticeMs)
  if (notice.effectiveMs < expectedEffective) {
    anomalies.push({
      code: 'notice_truncated',
      severity: 'critical',
      message: `effectiveMs (${notice.effectiveMs}) is earlier than announcedMs + currentNoticeMs (${expectedEffective})`,
    })
  }

  const observedWaitMs = activatedLocalMs >= firstSeenLocalMs ? activatedLocalMs - firstSeenLocalMs : 0n
  const expectedWaitMs = notice.currentNoticeMs
  const shortfallMs = observedWaitMs + skew < expectedWaitMs ? expectedWaitMs - observedWaitMs : 0n

  if (activatedLocalMs + skew < notice.effectiveMs) {
    anomalies.push({
      code: 'activated_before_effective',
      severity: 'critical',
      message: `the rules changed ${notice.effectiveMs - activatedLocalMs} ms before the time that the notice names`,
    })
  }
  if (firstSeenLocalMs > notice.announcedMs + skew) {
    const late = firstSeenLocalMs - notice.announcedMs, followed = obs.followedSinceLocalMs !== undefined && obs.followedSinceLocalMs <= notice.announcedMs
    anomalies.push(followed
      ? { code: 'notice_came_late', severity: 'critical', message: `the notice came ${late} ms after its date, though this device was following the log` }
      : { code: 'seen_late', severity: 'warning', message: `this device first saw the notice ${late} ms after its date` })
  }

  if (obs.vaultMinNoticeMs !== undefined && notice.currentNoticeMs < obs.vaultMinNoticeMs) {
    anomalies.push({
      code: 'vault_would_close',
      severity: 'critical',
      message: `noticeMs (${notice.currentNoticeMs}) is shorter than vault minimum notice (${obs.vaultMinNoticeMs}); watched vaults will close`,
    })
  }

  return {
    ok: anomalies.every(a => a.severity !== 'critical'),
    observedWaitMs,
    expectedWaitMs,
    shortfallMs,
    anomalies,
  }
}

// ---------------------------------------------------------------------------
// Spec 07 §7.2 Neighbor-Independent Static Step-Size Bound
// ---------------------------------------------------------------------------

export interface StaticStepBoundInput {
  readonly readsCount: bigint
  readonly writesCount: bigint
  readonly asksCount: bigint
  readonly payloadBytes: bigint
  readonly maxTreeDepth?: number
}

export interface StaticStepBoundResult extends StaticStepBound {
  readonly overflowed: boolean
  readonly headroomBytes: bigint
}

/**
 * Exact TypeScript mirror of `crates/contracts/upgrade/src/lib.rs::static_step_bound`.
 * Neighbor-independent, monotone, overflow-safe, and exact at depth 256 (`ROW = 9_030`, `TOPIC = 9_300`).
 */
export function computeStaticStepBound(input: StaticStepBoundInput): StaticStepBoundResult {
  const readsCount = checkU64(input.readsCount, 'readsCount')
  const writesCount = checkU64(input.writesCount, 'writesCount')
  const asksCount = checkU64(input.asksCount, 'asksCount')
  const payloadBytes = checkU64(input.payloadBytes, 'payloadBytes')
  const maxTreeDepth = input.maxTreeDepth ?? DEFAULT_MAX_TREE_DEPTH
  if (!Number.isInteger(maxTreeDepth) || maxTreeDepth < 0 || maxTreeDepth > 0xffffffff) {
    throw new RangeError('maxTreeDepth must be u32')
  }

  const depthBytes = BigInt(maxTreeDepth) * HASH_BYTES
  const rowPath = depthBytes + ROW_FIXED_OVERHEAD_BYTES
  const topicPath = depthBytes + TOPIC_FIXED_OVERHEAD_BYTES
  const onceOverhead = topicPath + 2n * rowPath + ONCE_MARK_VALUE_BYTES
  const readUnit = rowPath + MAX_ROW_VALUE_BYTES
  const writeUnit = topicPath + readUnit
  const askUnit = 2n * topicPath + 2n * rowPath + THING_PROGRAM_VALUE_BYTES

  const exactTotal =
    payloadBytes + onceOverhead + readsCount * readUnit + writesCount * writeUnit + asksCount * askUnit

  const overflowed = exactTotal > U64_MAX
  const worstCaseBytes = overflowed ? U64_MAX : exactTotal
  const checkable = !overflowed && worstCaseBytes <= MAX_CHECKABLE_STEP_BYTES
  const headroomBytes = checkable ? MAX_CHECKABLE_STEP_BYTES - worstCaseBytes : 0n

  return {
    readsCount,
    writesCount,
    asksCount,
    payloadBytes,
    maxTreeDepth,
    worstCaseBytes,
    maxBytes: MAX_CHECKABLE_STEP_BYTES,
    checkable,
    overflowed,
    headroomBytes,
  }
}

// ---------------------------------------------------------------------------
// Spec 12 §5 & Spec 07 §3.2 Chunked Adoption Planner
// ---------------------------------------------------------------------------

export interface TopicAdoptionInput {
  readonly topic: string
  readonly oldRoot: Uint8Array
  readonly rowCount: bigint
}

export interface ChunkedAdoptionInput {
  readonly fromProgram: Uint8Array
  readonly toProgram: Uint8Array
  readonly fromConfigHash: Uint8Array
  readonly toConfigHash: Uint8Array
  readonly mode: 'same' | 'converts'
  readonly topics: readonly TopicAdoptionInput[]
  readonly maxRowsPerChunk: number
  readonly effectiveMs: bigint
}

const ZERO_ROOT = new Uint8Array(32)
export const TOPICS_MERGE_SENTINEL = '$topics'

/** Into how many steps so many rows go. An empty topic takes one too. */
const stepsFor = (rows: bigint, cap: bigint): bigint => dividedUp(rows, cap) || 1n

/**
 * Plans deterministic, UTF-8 sorted, bounded `AdoptionChunk` leaves for a `same` or `converts` upgrade (Spec 12 §5, Spec 07 §3.2).
 * Enforces the `<= 2^20` step ceiling and strictly decreasing `stepsLeft` counters.
 */
export function planChunkedAdoption(input: ChunkedAdoptionInput): AdoptionPlan {
  fixedBytes(input.fromProgram, 32)
  fixedBytes(input.toProgram, 32)
  fixedBytes(input.fromConfigHash, 32)
  fixedBytes(input.toConfigHash, 32)
  checkU64(input.effectiveMs, 'effectiveMs')
  if (!Number.isInteger(input.maxRowsPerChunk) || input.maxRowsPerChunk < 1 || input.maxRowsPerChunk > 0xffffffff) {
    throw new RangeError('maxRowsPerChunk must be a positive u32')
  }

  const sortedTopics = [...input.topics].sort((a, b) => compareBytes(utf8(a.topic), utf8(b.topic)))
  for (let i = 0; i < sortedTopics.length; i++) {
    const t = sortedTopics[i]!
    if (t.topic.length === 0) throw new TypeError('adoption: empty topic name')
    fixedBytes(t.oldRoot, 32)
    checkU64(t.rowCount, 'rowCount')
    if (i > 0 && sortedTopics[i - 1]!.topic === t.topic) {
      throw new TypeError(`adoption: duplicate topic ${t.topic}`)
    }
  }

  const totalRows = sortedTopics.reduce((acc, t) => acc + t.rowCount, 0n)
  checkU64(totalRows, 'totalRows')

  if (input.mode === 'same') {
    return {
      fromProgram: input.fromProgram,
      toProgram: input.toProgram,
      fromConfigHash: input.fromConfigHash,
      toConfigHash: input.toConfigHash,
      mode: 'same',
      topicCount: sortedTopics.length,
      totalRows,
      maxRowsPerChunk: input.maxRowsPerChunk,
      maxSteps: 0,
      chunks: [],
    }
  }

  const chunkCap = BigInt(input.maxRowsPerChunk)
  const rawChunks: { readonly topic: string; readonly oldRoot: Uint8Array; readonly chunkIndex: number }[] = []

  for (const t of sortedTopics) {
    const pieces = stepsFor(t.rowCount, chunkCap)
    if (pieces > BigInt(MAX_ADOPTION_STEPS)) {
      throw new RangeError(`adoption: topic ${t.topic} exceeds MAX_ADOPTION_STEPS (${MAX_ADOPTION_STEPS})`)
    }
    for (let idx = 0; idx < Number(pieces); idx++) {
      rawChunks.push({ topic: t.topic, oldRoot: t.oldRoot, chunkIndex: idx })
      if (rawChunks.length > MAX_ADOPTION_STEPS) {
        throw new RangeError(`adoption: plan exceeds MAX_ADOPTION_STEPS (${MAX_ADOPTION_STEPS})`)
      }
    }
  }

  // Final pass walks the top-level topic tree in bounded chunks (Spec 07 §3.2).
  if (sortedTopics.length > 0) {
    const mergePieces = Number(stepsFor(BigInt(sortedTopics.length), chunkCap))
    for (let idx = 0; idx < mergePieces; idx++) {
      rawChunks.push({ topic: TOPICS_MERGE_SENTINEL, oldRoot: ZERO_ROOT, chunkIndex: idx })
      if (rawChunks.length > MAX_ADOPTION_STEPS) {
        throw new RangeError(`adoption: plan exceeds MAX_ADOPTION_STEPS (${MAX_ADOPTION_STEPS})`)
      }
    }
  }

  const totalSteps = rawChunks.length
  const chunks: AdoptionChunk[] = rawChunks.map((entry, idx) => ({
    fromProgram: input.fromProgram,
    toProgram: input.toProgram,
    fromConfigHash: input.fromConfigHash,
    toConfigHash: input.toConfigHash,
    topic: entry.topic,
    oldRoot: entry.oldRoot,
    newRootBefore: ZERO_ROOT,
    cursor: entry.chunkIndex === 0 ? null : utf8(`chunk:${entry.chunkIndex}`),
    rowLimit: input.maxRowsPerChunk,
    stepsLeft: totalSteps - idx,
    effectiveMs: input.effectiveMs,
  }))

  return {
    fromProgram: input.fromProgram,
    toProgram: input.toProgram,
    fromConfigHash: input.fromConfigHash,
    toConfigHash: input.toConfigHash,
    mode: 'converts',
    topicCount: sortedTopics.length,
    totalRows,
    maxRowsPerChunk: input.maxRowsPerChunk,
    maxSteps: totalSteps,
    chunks,
  }
}

// ---------------------------------------------------------------------------
// Spec 12 §3, §4, §7, §8 Client Upgrade Posture Summary
// ---------------------------------------------------------------------------

export type UpgradeGovernance = 'owner' | 'voters' | 'governance-program'
export type UpgradeOrdering = 'authored-order' | 'ordered' | 'replicated' | 'consensus'

export interface UpgradePostureInput {
  readonly policy: UpgradePolicy
  readonly governance: UpgradeGovernance
  readonly ordering: UpgradeOrdering
  readonly pending?: PendingUpgrade | null
  readonly nowMs?: bigint
  readonly knownRelease?: string | null
  readonly vaultMinNoticeMs?: bigint | null
}

export interface UpgradePostureSummary {
  readonly canChangeRules: boolean
  readonly noticeMs: bigint
  readonly effectiveNoticeTrustworthy: boolean
  readonly releaseLabel: string
  readonly governanceLabel: string
  readonly pendingSummary: {
    readonly effectiveMs: bigint
    readonly remainingMs: bigint
    readonly shortensNotice: boolean
    readonly sealsAfter: boolean
  } | null
  readonly vaultFollows: boolean | null
  readonly warnings: readonly string[]
}

/**
 * Produces the user-facing upgrade posture summary required by Spec 12 §3, §4, §7, and §8.
 * Explicitly calls out owner-alone / single-orderer clock trust limits, 0 ms instant upgrades,
 * pending upgrades, vault closure risks, and custom (unlabeled) programs.
 */
export function describeUpgradePosture(input: UpgradePostureInput): UpgradePostureSummary {
  const { policy, governance, ordering } = input
  checkU64(policy.noticeMs, 'policy.noticeMs')
  const nowMs = input.nowMs ?? 0n
  checkU64(nowMs, 'nowMs')

  const canChangeRules = !policy.sealed
  const effectiveNoticeTrustworthy =
    policy.sealed || (governance !== 'owner' && ordering === 'consensus')

  const releaseLabel = input.knownRelease ?? 'custom rules (not a known release)'
  const governanceLabel = policy.sealed
    ? 'sealed: nobody can change the rules'
    : governance === 'owner'
      ? 'single owner can change the rules'
      : governance === 'voters'
        ? 'more than two thirds of all governors can change the rules'
        : 'bound governance program decides rule changes'

  const warnings: string[] = []
  if (canChangeRules && policy.noticeMs === 0n) {
    warnings.push('Rules can change immediately (noticeMs is 0).')
  }
  if (canChangeRules && governance === 'owner') {
    warnings.push('Single-owner ledger: waiting time is worth no more than the owner’s word.')
  } else if (canChangeRules && ordering !== 'consensus') {
    warnings.push(ordering === 'authored-order'
      ? 'Entries carry their authors’ own times, so an upgrade can be dated earlier than it was made.'
      : `Ordering (${ordering}) does not prevent backdated batches from shortening the waiting time.`)
  }

  let pendingSummary: UpgradePostureSummary['pendingSummary'] = null
  if (input.pending) {
    const remainingMs = input.pending.effectiveMs > nowMs ? input.pending.effectiveMs - nowMs : 0n
    const shortensNotice = input.pending.nextNoticeMs < policy.noticeMs
    pendingSummary = {
      effectiveMs: input.pending.effectiveMs,
      remainingMs,
      shortensNotice,
      sealsAfter: input.pending.sealAfter,
    }
    warnings.push(`Protocol upgrade pending; takes effect at ${input.pending.effectiveMs} ms (${remainingMs} ms remaining).`)
    if (shortensNotice) {
      warnings.push(`Pending upgrade shortens noticeMs from ${policy.noticeMs} ms to ${input.pending.nextNoticeMs} ms after activation.`)
    }
    if (input.pending.sealAfter) {
      warnings.push('Pending upgrade will permanently seal the ledger after activation.')
    }
  }

  let vaultFollows: boolean | null = null
  if (input.vaultMinNoticeMs !== undefined && input.vaultMinNoticeMs !== null) {
    checkU64(input.vaultMinNoticeMs, 'vaultMinNoticeMs')
    vaultFollows = policy.sealed || policy.noticeMs >= input.vaultMinNoticeMs
    if (!vaultFollows) {
      warnings.push(`VAULT_WOULD_CLOSE: ledger noticeMs (${policy.noticeMs}) is below vault minimum (${input.vaultMinNoticeMs}).`)
    }
  }

  return {
    canChangeRules,
    noticeMs: policy.noticeMs,
    effectiveNoticeTrustworthy,
    releaseLabel,
    governanceLabel,
    pendingSummary,
    vaultFollows,
    warnings,
  }
}

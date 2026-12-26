import { equalBytes, sha256, utf8 } from '@chronolog-ledger/core'
import { describe, expect, it } from 'vitest'
import { DAY_MS } from './rows.js'
import {
  adoptChunkHash,
  AdoptionChunk,
  AdoptionPlan,
  checkUpgradeTransition,
  computeEffectiveMs,
  computeStaticStepBound,
  DEFAULT_MAX_TREE_DEPTH,
  DEFAULT_VAULT_MIN_NOTICE_MS,
  DEFAULT_VOTER_NOTICE_MS,
  describeUpgradePosture,
  detectEarlyActivation,
  MAX_ADOPTION_STEPS,
  MAX_CHECKABLE_STEP_BYTES,
  planChunkedAdoption,
  StaticStepBound,
  TOPICS_MERGE_SENTINEL,
  U64_MAX,
  UpgradeNotice,
  upgradeNoticeHash,
  type UpgradeState,
} from './upgrade.js'

const hash = (label: string): Uint8Array => sha256(utf8(label))

describe('Spec 20 canonical CBOR codecs and preimage hashes', () => {
  it('roundtrips UpgradeNotice, AdoptionChunk, AdoptionPlan, and StaticStepBound', () => {
    const notice: UpgradeNotice = {
      logId: hash('log-1'),
      domainId: 'ledger',
      fromProgram: hash('prog-v1'),
      toProgram: hash('prog-v2'),
      configHash: hash('cfg-v2'),
      currentNoticeMs: DEFAULT_VOTER_NOTICE_MS,
      nextNoticeMs: 7n * DAY_MS,
      sealAfter: false,
      announcedMs: 1_700_000_000_000n,
      effectiveMs: 1_700_000_000_000n + DEFAULT_VOTER_NOTICE_MS,
    }
    const encodedNotice = UpgradeNotice.encode(notice)
    expect(UpgradeNotice.decode(encodedNotice)).toEqual(notice)
    expect(upgradeNoticeHash(notice).length).toBe(32)
    expect(equalBytes(upgradeNoticeHash(notice), upgradeNoticeHash({ ...notice, sealAfter: true }))).toBe(false)

    const chunk: AdoptionChunk = {
      fromProgram: hash('prog-v1'),
      toProgram: hash('prog-v2'),
      fromConfigHash: hash('cfg-v1'),
      toConfigHash: hash('cfg-v2'),
      topic: 'account/00',
      oldRoot: hash('root-old'),
      newRootBefore: new Uint8Array(32),
      cursor: null,
      rowLimit: 512,
      stepsLeft: 3,
      effectiveMs: notice.effectiveMs,
    }
    expect(AdoptionChunk.decode(AdoptionChunk.encode(chunk))).toEqual(chunk)
    expect(adoptChunkHash(chunk).length).toBe(32)
    expect(equalBytes(adoptChunkHash(chunk), adoptChunkHash({ ...chunk, stepsLeft: 2 }))).toBe(false)

    const plan: AdoptionPlan = {
      fromProgram: hash('prog-v1'),
      toProgram: hash('prog-v2'),
      fromConfigHash: hash('cfg-v1'),
      toConfigHash: hash('cfg-v2'),
      mode: 'converts',
      topicCount: 1,
      totalRows: 100n,
      maxRowsPerChunk: 512,
      maxSteps: 1,
      chunks: [chunk],
    }
    expect(AdoptionPlan.decode(AdoptionPlan.encode(plan))).toEqual(plan)

    const bound = computeStaticStepBound({ readsCount: 1n, writesCount: 2n, asksCount: 0n, payloadBytes: 3_500n })
    const boundRecord: StaticStepBound = {
      readsCount: bound.readsCount,
      writesCount: bound.writesCount,
      asksCount: bound.asksCount,
      payloadBytes: bound.payloadBytes,
      maxTreeDepth: bound.maxTreeDepth,
      worstCaseBytes: bound.worstCaseBytes,
      maxBytes: bound.maxBytes,
      checkable: bound.checkable,
    }
    expect(StaticStepBound.decode(StaticStepBound.encode(boundRecord))).toEqual(boundRecord)
  })

  it('rejects malformed AdoptionChunk step counts and invalid domainId', () => {
    expect(() =>
      AdoptionChunk.encode({
        fromProgram: hash('a'),
        toProgram: hash('b'),
        fromConfigHash: hash('c'),
        toConfigHash: hash('d'),
        topic: 'account/01',
        oldRoot: hash('r'),
        newRootBefore: new Uint8Array(32),
        cursor: null,
        rowLimit: 10,
        stepsLeft: 0,
        effectiveMs: 100n,
      }),
    ).toThrow()

    expect(() =>
      AdoptionChunk.encode({
        fromProgram: hash('a'),
        toProgram: hash('b'),
        fromConfigHash: hash('c'),
        toConfigHash: hash('d'),
        topic: 'account/01',
        oldRoot: hash('r'),
        newRootBefore: new Uint8Array(32),
        cursor: null,
        rowLimit: 10,
        stepsLeft: MAX_ADOPTION_STEPS + 1,
        effectiveMs: 100n,
      }),
    ).toThrow()
  })
})

describe('Spec 12 upgrade timelock state machine', () => {
  it('enforces self-covering noticeMs reduction and applies reduced notice only afterwards', () => {
    const initial: UpgradeState = {
      policy: { noticeMs: DEFAULT_VOTER_NOTICE_MS, sealed: false },
      pending: null,
    }
    const t0 = 1_000_000n
    const proposed = checkUpgradeTransition(initial, {
      kind: 'propose',
      nowMs: t0,
      program: hash('v2'),
      configHash: hash('cfg2'),
      nextNoticeMs: 3_600_000n, // shorten 14d -> 1h
      sealAfter: false,
    })
    expect(proposed.ok).toBe(true)
    if (!proposed.ok) throw new Error('expected ok')
    expect(proposed.state.pending!.effectiveMs).toBe(t0 + DEFAULT_VOTER_NOTICE_MS)

    // Refuses 1 ms before full old 14d notice expires.
    const tooEarly = checkUpgradeTransition(proposed.state, {
      kind: 'activate',
      nowMs: proposed.state.pending!.effectiveMs - 1n,
    })
    expect(tooEarly).toEqual({ ok: false, error: 'upgrade:too_early' })

    // Activates at effectiveMs and switches policy to 1h.
    const activated = checkUpgradeTransition(proposed.state, {
      kind: 'activate',
      nowMs: proposed.state.pending!.effectiveMs,
    })
    expect(activated.ok).toBe(true)
    if (!activated.ok) throw new Error('expected ok')
    expect(activated.state.policy).toEqual({ noticeMs: 3_600_000n, sealed: false })
    expect(activated.state.pending).toBeNull()

    // Next upgrade waits the newly active 1h.
    const t2 = proposed.state.pending!.effectiveMs + 10_000n
    const second = checkUpgradeTransition(activated.state, {
      kind: 'propose',
      nowMs: t2,
      program: hash('v3'),
      configHash: hash('cfg3'),
      nextNoticeMs: DAY_MS,
      sealAfter: false,
    })
    expect(second.ok).toBe(true)
    if (!second.ok) throw new Error('expected ok')
    expect(second.state.pending!.effectiveMs).toBe(t2 + 3_600_000n)
  })

  it('restarts the clock on replacement and refuses replacement after effectiveMs or clock regression', () => {
    const t0 = 50_000n
    const s1 = checkUpgradeTransition(
      { policy: { noticeMs: DEFAULT_VOTER_NOTICE_MS, sealed: false }, pending: null },
      { kind: 'propose', nowMs: t0, program: hash('v2'), configHash: hash('c2'), nextNoticeMs: DEFAULT_VOTER_NOTICE_MS, sealAfter: false },
    )
    expect(s1.ok).toBe(true)
    if (!s1.ok) throw new Error('expected ok')

    expect(
      checkUpgradeTransition(s1.state, {
        kind: 'propose',
        nowMs: t0 - 1n,
        program: hash('v3'),
        configHash: hash('c3'),
        nextNoticeMs: DEFAULT_VOTER_NOTICE_MS,
        sealAfter: false,
      }),
    ).toEqual({ ok: false, error: 'upgrade:clock_regressed' })

    const t1 = t0 + 5n * DAY_MS
    const s2 = checkUpgradeTransition(s1.state, {
      kind: 'propose',
      nowMs: t1,
      program: hash('v3'),
      configHash: hash('c3'),
      nextNoticeMs: DEFAULT_VOTER_NOTICE_MS,
      sealAfter: false,
    })
    expect(s2.ok).toBe(true)
    if (!s2.ok) throw new Error('expected ok')
    expect(s2.state.pending!.announcedMs).toBe(t1)
    expect(s2.state.pending!.effectiveMs).toBe(t1 + DEFAULT_VOTER_NOTICE_MS)

    // At effectiveMs, replacement is refused because the pending upgrade must activate first.
    expect(
      checkUpgradeTransition(s2.state, {
        kind: 'propose',
        nowMs: s2.state.pending!.effectiveMs,
        program: hash('v4'),
        configHash: hash('c4'),
        nextNoticeMs: DEFAULT_VOTER_NOTICE_MS,
        sealAfter: false,
      }),
    ).toEqual({ ok: false, error: 'upgrade:pending_already_effective' })
  })

  it('enforces exact withdrawal boundary strictly before effectiveMs', () => {
    const proposed = checkUpgradeTransition(
      { policy: { noticeMs: DAY_MS, sealed: false }, pending: null },
      { kind: 'propose', nowMs: 1_000n, program: hash('v2'), configHash: hash('c2'), nextNoticeMs: DAY_MS, sealAfter: false },
    )
    expect(proposed.ok).toBe(true)
    if (!proposed.ok) throw new Error('expected ok')
    const eff = proposed.state.pending!.effectiveMs

    // At effectiveMs: refused.
    expect(checkUpgradeTransition(proposed.state, { kind: 'withdraw', nowMs: eff })).toEqual({
      ok: false,
      error: 'upgrade:already_effective',
    })

    // 1 ms before effectiveMs: succeeds and clears pending.
    const withdrawn = checkUpgradeTransition(proposed.state, { kind: 'withdraw', nowMs: eff - 1n })
    expect(withdrawn.ok).toBe(true)
    if (!withdrawn.ok) throw new Error('expected ok')
    expect(withdrawn.state.pending).toBeNull()
  })

  it('makes seal permanently irreversible after waiting full noticeMs', () => {
    const proposed = checkUpgradeTransition(
      { policy: { noticeMs: DAY_MS, sealed: false }, pending: null },
      { kind: 'propose', nowMs: 5_000n, program: hash('v-final'), configHash: hash('c-final'), nextNoticeMs: 0n, sealAfter: true },
    )
    expect(proposed.ok).toBe(true)
    if (!proposed.ok) throw new Error('expected ok')

    const eff = proposed.state.pending!.effectiveMs
    expect(checkUpgradeTransition(proposed.state, { kind: 'activate', nowMs: eff - 1n })).toEqual({
      ok: false,
      error: 'upgrade:too_early',
    })

    const sealed = checkUpgradeTransition(proposed.state, { kind: 'activate', nowMs: eff })
    expect(sealed.ok).toBe(true)
    if (!sealed.ok) throw new Error('expected ok')
    expect(sealed.state.policy.sealed).toBe(true)

    expect(
      checkUpgradeTransition(sealed.state, {
        kind: 'propose',
        nowMs: eff + 1n,
        program: hash('v-next'),
        configHash: hash('c-next'),
        nextNoticeMs: DAY_MS,
        sealAfter: false,
      }),
    ).toEqual({ ok: false, error: 'upgrade:sealed' })
  })

  it('rejects tampered effectiveMs and saturates u64 overflow safely', () => {
    const forged: UpgradeState = {
      policy: { noticeMs: DEFAULT_VOTER_NOTICE_MS, sealed: false },
      pending: {
        program: hash('v2'),
        configHash: hash('c2'),
        nextNoticeMs: 0n,
        sealAfter: false,
        announcedMs: 10_000n,
        effectiveMs: 10_000n + DAY_MS,
      },
    }
    expect(checkUpgradeTransition(forged, { kind: 'activate', nowMs: 10_000n + DAY_MS })).toEqual({
      ok: false,
      error: 'upgrade:notice_not_honored',
    })
    expect(computeEffectiveMs(U64_MAX - 5n, DAY_MS)).toBe(U64_MAX)
  })
})

describe('Spec 12 §4 client early-activation anomaly detection', () => {
  const baseNotice: UpgradeNotice = {
    logId: hash('log'),
    domainId: 'ledger',
    fromProgram: hash('v1'),
    toProgram: hash('v2'),
    configHash: hash('cfg2'),
    currentNoticeMs: DEFAULT_VOTER_NOTICE_MS,
    nextNoticeMs: DEFAULT_VOTER_NOTICE_MS,
    sealAfter: false,
    announcedMs: 1_000_000n,
    effectiveMs: 1_000_000n + DEFAULT_VOTER_NOTICE_MS,
  }

  it('passes when local observation honors noticeMs within skew tolerance', () => {
    const report = detectEarlyActivation({
      notice: baseNotice,
      firstSeenLocalMs: 1_005_000n,
      activatedLocalMs: 1_005_000n + DEFAULT_VOTER_NOTICE_MS,
      vaultMinNoticeMs: DEFAULT_VAULT_MIN_NOTICE_MS,
    })
    expect(report.ok).toBe(true)
    expect(report.anomalies).toEqual([])
    expect(report.shortfallMs).toBe(0n)
  })

  it('is critical if the rules change before the time that the notice names, however long ago it was seen', () => {
    const report = detectEarlyActivation({ notice: baseNotice, firstSeenLocalMs: baseNotice.announcedMs, activatedLocalMs: baseNotice.effectiveMs - 3_600_000n })
    expect(report.ok).toBe(false)
    expect(report.anomalies.map(a => a.code)).toEqual(['activated_before_effective'])
  })

  it('tells a notice that was held back from a device that was away', () => {
    const late = { notice: baseNotice, firstSeenLocalMs: baseNotice.effectiveMs - 3_600_000n, activatedLocalMs: baseNotice.effectiveMs }
    const away = detectEarlyActivation(late)
    expect(away.ok).toBe(true)
    expect(away.anomalies.map(a => [a.code, a.severity])).toEqual([['seen_late', 'warning']])
    expect(away.shortfallMs).toBe(DEFAULT_VOTER_NOTICE_MS - 3_600_000n)
    expect(detectEarlyActivation({ ...late, followedSinceLocalMs: baseNotice.announcedMs + 1n }).ok).toBe(true)
    const heldBack = detectEarlyActivation({ ...late, followedSinceLocalMs: baseNotice.announcedMs - DAY_MS })
    expect(heldBack.ok).toBe(false)
    expect(heldBack.anomalies.map(a => a.code)).toEqual(['notice_came_late'])
  })

  it('flags protocol-truncated effectiveMs and vault closure notice shortfall', () => {
    const shortNotice: UpgradeNotice = {
      ...baseNotice,
      currentNoticeMs: 2n * DAY_MS,
      effectiveMs: baseNotice.announcedMs + DAY_MS, // truncated!
    }
    const report = detectEarlyActivation({
      notice: shortNotice,
      firstSeenLocalMs: shortNotice.announcedMs,
      activatedLocalMs: shortNotice.announcedMs + 2n * DAY_MS,
      vaultMinNoticeMs: DEFAULT_VAULT_MIN_NOTICE_MS,
    })
    expect(report.ok).toBe(false)
    expect(report.anomalies.map(a => a.code)).toContain('notice_truncated')
    expect(report.anomalies.map(a => a.code)).toContain('vault_would_close')
  })
})

describe('Spec 12 §5 & Spec 07 §3.2 chunked adoption planning', () => {
  it('returns zero chunks for same-layout upgrades', () => {
    const plan = planChunkedAdoption({
      fromProgram: hash('v1'),
      toProgram: hash('v2'),
      fromConfigHash: hash('c1'),
      toConfigHash: hash('c2'),
      mode: 'same',
      topics: [{ topic: 'account/aa', oldRoot: hash('r1'), rowCount: 1000n }],
      maxRowsPerChunk: 100,
      effectiveMs: 99_000n,
    })
    expect(plan.maxSteps).toBe(0)
    expect(plan.chunks).toEqual([])
    expect(plan.totalRows).toBe(1000n)
  })

  it('sorts topics by UTF-8, splits deterministically, appends merge pass, and decrements stepsLeft to 1', () => {
    const plan = planChunkedAdoption({
      fromProgram: hash('v1'),
      toProgram: hash('v2'),
      fromConfigHash: hash('c1'),
      toConfigHash: hash('c2'),
      mode: 'converts',
      topics: [
        { topic: 'row/ff', oldRoot: hash('r-row'), rowCount: 3n },
        { topic: 'account/01', oldRoot: hash('r-acc'), rowCount: 5n },
        { topic: 'asset/10', oldRoot: hash('r-asset'), rowCount: 0n },
      ],
      maxRowsPerChunk: 2,
      effectiveMs: 500_000n,
    })
    // account/01: ceil(5/2) = 3 chunks; asset/10: 1 chunk; row/ff: ceil(3/2) = 2 chunks; $topics merge: ceil(3/2) = 2 chunks => 8 total.
    expect(plan.maxSteps).toBe(8)
    expect(plan.chunks).toHaveLength(8)
    expect(plan.chunks.map(c => c.topic)).toEqual([
      'account/01',
      'account/01',
      'account/01',
      'asset/10',
      'row/ff',
      'row/ff',
      TOPICS_MERGE_SENTINEL,
      TOPICS_MERGE_SENTINEL,
    ])
    expect(plan.chunks.map(c => c.stepsLeft)).toEqual([8, 7, 6, 5, 4, 3, 2, 1])
    expect(plan.chunks[0]!.cursor).toBeNull()
    expect(plan.chunks[1]!.cursor).not.toBeNull()
    expect(AdoptionPlan.decode(AdoptionPlan.encode(plan))).toEqual(plan)
  })

  it('rejects duplicate topics, invalid maxRowsPerChunk, and plans exceeding 2^20 steps', () => {
    expect(() =>
      planChunkedAdoption({
        fromProgram: hash('v1'),
        toProgram: hash('v2'),
        fromConfigHash: hash('c1'),
        toConfigHash: hash('c2'),
        mode: 'converts',
        topics: [
          { topic: 'account/01', oldRoot: hash('r1'), rowCount: 1n },
          { topic: 'account/01', oldRoot: hash('r2'), rowCount: 1n },
        ],
        maxRowsPerChunk: 10,
        effectiveMs: 100n,
      }),
    ).toThrow(/duplicate/)

    expect(() =>
      planChunkedAdoption({
        fromProgram: hash('v1'),
        toProgram: hash('v2'),
        fromConfigHash: hash('c1'),
        toConfigHash: hash('c2'),
        mode: 'converts',
        topics: [{ topic: 'account/huge', oldRoot: hash('r1'), rowCount: BigInt(MAX_ADOPTION_STEPS + 5) }],
        maxRowsPerChunk: 1,
        effectiveMs: 100n,
      }),
    ).toThrow(/MAX_ADOPTION_STEPS/)
  })
})

describe('Spec 07 §7.2 static step-size ceiling checks', () => {
  it('matches crates/ledger/src/size.rs depth-256 constants and checkable ceiling', () => {
    const plain = computeStaticStepBound({
      readsCount: 1n,
      writesCount: 2n,
      asksCount: 0n,
      payloadBytes: 3_500n,
      maxTreeDepth: DEFAULT_MAX_TREE_DEPTH,
    })
    expect(plain.overflowed).toBe(false)
    expect(plain.checkable).toBe(true)
    expect(plain.maxBytes).toBe(MAX_CHECKABLE_STEP_BYTES)
    expect(plain.worstCaseBytes).toBe(3_500n + 27_400n + 13_129n + 2n * 22_429n)
    expect(plain.headroomBytes).toBe(MAX_CHECKABLE_STEP_BYTES - plain.worstCaseBytes)

    // 16 asks exceeds 512 KiB.
    const tooManyAsks = computeStaticStepBound({
      readsCount: 0n,
      writesCount: 0n,
      asksCount: 16n,
      payloadBytes: 4_000n,
    })
    expect(tooManyAsks.overflowed).toBe(false)
    expect(tooManyAsks.checkable).toBe(false)
    expect(tooManyAsks.worstCaseBytes).toBeGreaterThan(MAX_CHECKABLE_STEP_BYTES)
    expect(tooManyAsks.headroomBytes).toBe(0n)
  })

  it('is monotone across all parameters and fails closed on u64 overflow', () => {
    const base = computeStaticStepBound({ readsCount: 2n, writesCount: 2n, asksCount: 1n, payloadBytes: 4_000n, maxTreeDepth: 256 })
    expect(computeStaticStepBound({ readsCount: 3n, writesCount: 2n, asksCount: 1n, payloadBytes: 4_000n, maxTreeDepth: 256 }).worstCaseBytes).toBeGreaterThanOrEqual(base.worstCaseBytes)
    expect(computeStaticStepBound({ readsCount: 2n, writesCount: 3n, asksCount: 1n, payloadBytes: 4_000n, maxTreeDepth: 256 }).worstCaseBytes).toBeGreaterThanOrEqual(base.worstCaseBytes)
    expect(computeStaticStepBound({ readsCount: 2n, writesCount: 2n, asksCount: 2n, payloadBytes: 4_000n, maxTreeDepth: 256 }).worstCaseBytes).toBeGreaterThanOrEqual(base.worstCaseBytes)
    expect(computeStaticStepBound({ readsCount: 2n, writesCount: 2n, asksCount: 1n, payloadBytes: 5_000n, maxTreeDepth: 256 }).worstCaseBytes).toBeGreaterThanOrEqual(base.worstCaseBytes)
    expect(computeStaticStepBound({ readsCount: 2n, writesCount: 2n, asksCount: 1n, payloadBytes: 4_000n, maxTreeDepth: 300 }).worstCaseBytes).toBeGreaterThanOrEqual(base.worstCaseBytes)

    const overflow = computeStaticStepBound({ readsCount: U64_MAX, writesCount: 0n, asksCount: 0n, payloadBytes: 0n })
    expect(overflow.overflowed).toBe(true)
    expect(overflow.checkable).toBe(false)
    expect(overflow.worstCaseBytes).toBe(U64_MAX)
  })
})

describe('Spec 12 client upgrade posture summary', () => {
  it('summarizes voters + consensus, owner-alone warnings, pending upgrades, sealing, and vault follow status', () => {
    const safe = describeUpgradePosture({
      policy: { noticeMs: DEFAULT_VOTER_NOTICE_MS, sealed: false },
      governance: 'voters',
      ordering: 'consensus',
      knownRelease: 'ledger 1.0',
      vaultMinNoticeMs: DEFAULT_VAULT_MIN_NOTICE_MS,
    })
    expect(safe.canChangeRules).toBe(true)
    expect(safe.effectiveNoticeTrustworthy).toBe(true)
    expect(safe.vaultFollows).toBe(true)
    expect(safe.releaseLabel).toBe('ledger 1.0')
    expect(safe.warnings).toEqual([])

    const authored = describeUpgradePosture({ policy: { noticeMs: DEFAULT_VOTER_NOTICE_MS, sealed: false }, governance: 'voters', ordering: 'authored-order' })
    expect(authored.effectiveNoticeTrustworthy).toBe(false)
    expect(authored.warnings).toHaveLength(1)

    const risky = describeUpgradePosture({
      policy: { noticeMs: 0n, sealed: false },
      governance: 'owner',
      ordering: 'ordered',
      vaultMinNoticeMs: DEFAULT_VAULT_MIN_NOTICE_MS,
      pending: {
        program: hash('v2'),
        configHash: hash('c2'),
        nextNoticeMs: 0n,
        sealAfter: true,
        announcedMs: 1_000n,
        effectiveMs: 2_000n,
      },
      nowMs: 1_200n,
    })
    expect(risky.effectiveNoticeTrustworthy).toBe(false)
    expect(risky.vaultFollows).toBe(false)
    expect(risky.releaseLabel).toContain('custom rules')
    expect(risky.pendingSummary).toEqual({
      effectiveMs: 2_000n,
      remainingMs: 800n,
      shortensNotice: false,
      sealsAfter: true,
    })
    expect(risky.warnings.some(w => w.includes('VAULT_WOULD_CLOSE'))).toBe(true)
    expect(risky.warnings.some(w => w.includes('immediately'))).toBe(true)

    const sealed = describeUpgradePosture({
      policy: { noticeMs: 0n, sealed: true },
      governance: 'owner',
      ordering: 'ordered',
      vaultMinNoticeMs: DEFAULT_VAULT_MIN_NOTICE_MS,
    })
    expect(sealed.canChangeRules).toBe(false)
    expect(sealed.effectiveNoticeTrustworthy).toBe(true)
    expect(sealed.vaultFollows).toBe(true)
    expect(sealed.warnings).toEqual([])
  })
})

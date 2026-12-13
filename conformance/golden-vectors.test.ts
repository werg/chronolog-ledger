import { describe, it, expect } from 'vitest'
import { createHash } from 'node:crypto'
import { execFileSync } from 'node:child_process'
import { resolve, dirname } from 'node:path'
import { fileURLToPath } from 'node:url'
import {
  sha256,
  toHex,
  equalBytes,
  principalId,
  resourceId,
  sigPayload,
  txId,
  agreementDigest,
  committeeConfigHash,
  settlementCommitPreimage,
  executionAttestationPreimage,
  encodeLedgerCbor,
  decodeLedgerCbor,
  encodeIntentBody,
  encodeEscrowDatum,
  encodeEscrowRedeemer,
  encodeOutboxRecord,
  encodeSignedBilateralAgreement,
  executionFrontierHash,
  inputFrontierHash,
  domainStateRoot,
  ledgerTopicDigest,
  exportId,
  exportPayloadDigest,
  verifySettlementQC,
  verifyCertifiedExport,
  POLICY_BFT_PREFIX,
  POLICY_BFT_COMMITTEE_ATTESTED,
  StateTable,
  record,
  bytes,
  text,
  uint,
  nil,
  bool,
  array,
  toCbor,
  u256ToBytes,
  FoldInterruptedError,
  type IntentBody,
  type TransitionIntent,
  type ProposedObject,
  type VersionedObject,
  type ObjectRef,
  type OwnershipGuard,
  type SignedBilateralAgreement,
  type BilateralAgreementCore,
  type EscrowRedeemer,
  type CommitteeConfig,
  type SettlementQC,
  type ResourceDescriptor,
  type VerifiedNotaryCut,
  type CertifiedExport,
  type DomainHeader,
  type ClaimBundle,
  type ClosedPolicyContext,
  type ClosedVerifiedClaim,
  type DependencySlot,
} from '@chronolog-ledger/core'
import {
  escrow_v1,
  ESCROW_V1_REF,
  checkProgram,
  staticMaxSteps,
  LedgerState,
  DomainFoldEngine,
  MultiDomainLog,
  executeTransition,
  materializeOutputs,
  orderAuthoredFacts,
  commitBatch,
  checkpointDigest,
  type FoldConfig,
  type SettlementBatch,
  type SettlementFact,
  type AuthoritySnapshot,
  type BatchContext,
} from '@chronolog-ledger/crl-ref'

const __dirname = dirname(fileURLToPath(import.meta.url))
const ORACLE_BIN = resolve(__dirname, '../formal/lean/.lake/build/bin/crl-oracle')

function runLeanOracle(args: string[]): Record<string, any>[] {
  const out = execFileSync(ORACLE_BIN, args, { encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 })
  return out
    .trim()
    .split('\n')
    .filter(Boolean)
    .map(line => JSON.parse(line))
}

const leanVectors = new Map<string, Record<string, any>>()
for (const row of runLeanOracle(['all-vectors'])) {
  leanVectors.set(row.id, row)
}

const repeated = (n: number, b: number) => new Uint8Array(n).fill(b)
const fixed = (b: number) => repeated(32, b)
const key = (b: number) => repeated(1952, b)

// Deterministic fixture signature matching formal/lean/Oracle/Main.lean
function fixtureSign(pk: Uint8Array, msg: Uint8Array): Uint8Array {
  const combined = new Uint8Array(pk.length + msg.length)
  combined.set(pk, 0)
  combined.set(msg, pk.length)
  const sig = new Uint8Array(3309)
  sig.set(sha256(combined), 0)
  return sig
}
const fixtureVerify = (pk: Uint8Array, msg: Uint8Array, sig: Uint8Array): boolean =>
  pk.length === 1952 && sig.length === 3309 && equalBytes(fixtureSign(pk, msg), sig)

const LOG_ID = fixed(1)
const CONTRACT_HASH = fixed(21)
const ALICE_PK = key(1)
const BOB_PK = key(2)
const ALICE = principalId(ALICE_PK)
const BOB = principalId(BOB_PK)
const USD = resourceId(LOG_ID, 'escrow', ALICE, fixed(9))
const ALICE_REF: ObjectRef = { objectId: fixed(12), version: 0n }
const AGREEMENT_REF: ObjectRef = { objectId: fixed(13), version: 0n }
const SHARED_ESCROW: OwnershipGuard = {
  kind: 'sharedByPredicate',
  domainId: 'escrow',
  predicateRef: ESCROW_V1_REF,
  paramsDigest: fixed(11),
}

function makeAgreement(deadlineMs = 500n): SignedBilateralAgreement {
  const core: BilateralAgreementCore = {
    documentDigest: sha256(new TextEncoder().encode('doc_v1')),
    documentRef: null,
    buyer: ALICE,
    seller: BOB,
    arbiter: null,
    targetLogId: LOG_ID,
    targetDomainId: 'escrow',
    authorityHeight: 1n,
    resourceId: USD,
    amount: 100n,
    deadlineMs,
  }
  const digest = agreementDigest(core)
  return {
    core,
    agreementDigest: digest,
    buyerSig: fixtureSign(ALICE_PK, digest),
    sellerSig: fixtureSign(BOB_PK, digest),
  }
}

function makeAuthority(height = 1n, includeAlice = true): AuthoritySnapshot {
  const keys = new Map<string, Uint8Array>()
  if (includeAlice) keys.set(toHex(ALICE), ALICE_PK)
  keys.set(toHex(BOB), BOB_PK)
  return {
    authorityHeight: height,
    authorityStatementHash: fixed(height === 1n ? 14 : 44),
    authorityRoot: fixed(height === 1n ? 15 : 45),
    authorityTimeMs: height * 100n,
    authorityAssurance: 'local-replay',
    keys,
  }
}

function makeGenesis(a: SignedBilateralAgreement): LedgerState {
  const cash: VersionedObject = {
    objectId: ALICE_REF.objectId,
    version: ALICE_REF.version,
    domainId: 'escrow',
    ownership: { kind: 'ownedByPrincipal', principalId: ALICE },
    resources: [{ resourceId: USD, fungibleAmount: 100n }],
    datum: encodeLedgerCbor(nil),
    capability: null,
    provenance: { originLogId: LOG_ID, originDomainId: 'escrow', createdTxId: fixed(0) },
  }
  const agView = record({
    agreementDigest: bytes(a.agreementDigest),
    amount: bytes(u256ToBytes(a.core.amount)),
    arbiter: a.core.arbiter ? array([uint(1n), bytes(a.core.arbiter)]) : nil,
    buyer: bytes(a.core.buyer),
    deadlineMs: uint(a.core.deadlineMs),
    domainIdHash: bytes(sha256(new TextEncoder().encode(a.core.targetDomainId))),
    logId: bytes(a.core.targetLogId),
    resourceId: bytes(a.core.resourceId),
    seller: bytes(a.core.seller),
    signedByBuyer: bool(true),
    signedBySeller: bool(true),
  })
  const ag: VersionedObject = {
    objectId: AGREEMENT_REF.objectId,
    version: AGREEMENT_REF.version,
    domainId: 'escrow',
    ownership: { kind: 'immutable' },
    resources: [],
    datum: encodeLedgerCbor(agView),
    capability: null,
    provenance: { originLogId: LOG_ID, originDomainId: 'escrow', createdTxId: fixed(0) },
  }
  const desc: ResourceDescriptor = {
    resourceId: USD,
    kind: 'fungible',
    displayDecimals: 2,
    supplyPolicy: 'capped',
    maxSupply: 1000000n,
    policyPredicateRef: null,
    originLogId: LOG_ID,
    originDomainId: 'escrow',
    issuerPrincipalId: ALICE,
    salt: fixed(9),
    metadataDigest: fixed(8),
  }
  return new LedgerState({
    logId: LOG_ID,
    domainId: 'escrow',
    paramsRoot: null,
    objects: [cash, ag],
    resources: [desc],
  })
}

function makeFoldConfig(authorities: AuthoritySnapshot[]): FoldConfig {
  const authMap = new Map<bigint, AuthoritySnapshot>()
  for (const au of authorities) authMap.set(au.authorityHeight, au)
  return {
    contractHash: CONTRACT_HASH,
    epoch: 1n,
    perStatementMaxFuel: 120000n,
    maxLinkLagMs: 10000n,
    verifySignature: fixtureVerify,
    programs: new Map([[toHex(ESCROW_V1_REF[1]), escrow_v1]]),
    authorityAt: (h: bigint) => authMap.get(h),
  }
}

function signIntent(body: IntentBody): TransitionIntent {
  const id = txId(body)
  const msg = sigPayload(body.logId, body.domainId, id)
  const signatures = body.requiredSigners.map(p =>
    fixtureSign(equalBytes(p, ALICE) ? ALICE_PK : BOB_PK, msg),
  )
  return { body, signatures }
}

function makeTransfer(withReceipt = false, authorityHeight = 1n, commandId: Uint8Array | null = null): TransitionIntent {
  const outs: ProposedObject[] = [
    {
      identity: { kind: 'fresh' },
      ownership: { kind: 'ownedByPrincipal', principalId: BOB },
      resources: [{ resourceId: USD, fungibleAmount: 70n }],
      datum: encodeLedgerCbor(nil),
      capability: null,
    },
    {
      identity: { kind: 'successor', inputIndex: 0 },
      ownership: { kind: 'ownedByPrincipal', principalId: ALICE },
      resources: [{ resourceId: USD, fungibleAmount: 30n }],
      datum: encodeLedgerCbor(nil),
      capability: null,
    },
  ]
  if (withReceipt) {
    outs.push({
      identity: { kind: 'fresh' },
      ownership: { kind: 'immutable' },
      resources: [],
      datum: encodeLedgerCbor(
        record({ payment: record({ kind: text('outputOrdinal'), index: uint(0n) }) }),
      ),
      capability: null,
    })
  }
  const body: IntentBody = {
    logId: LOG_ID,
    domainId: 'escrow',
    authorityHeight,
    commandId,
    requiredSigners: [ALICE],
    consumedInputs: [ALICE_REF],
    readOnlyRefs: [],
    proposedOutputs: outs,
    resourceDeltas: [],
    redeemersByTarget: [],
    declaredBounds: {
      maxFuel: 0n,
      maxOutputs: 32,
      maxDatumBytes: 4096,
      validFromHeight: null,
      validUntilHeight: null,
    },
  }
  return signIntent(body)
}

function makeFund(a: SignedBilateralAgreement, input: ObjectRef = ALICE_REF): TransitionIntent {
  const escrowDatum = {
    agreementDigest: a.agreementDigest,
    buyer: a.core.buyer,
    seller: a.core.seller,
    arbiter: a.core.arbiter,
    resourceId: a.core.resourceId,
    amount: a.core.amount,
    deadlineMs: a.core.deadlineMs,
  }
  const body: IntentBody = {
    logId: LOG_ID,
    domainId: 'escrow',
    authorityHeight: 1n,
    commandId: null,
    requiredSigners: [ALICE],
    consumedInputs: [input],
    readOnlyRefs: [{ kind: 'object', objectRef: AGREEMENT_REF }],
    proposedOutputs: [
      {
        identity: { kind: 'fresh' },
        ownership: SHARED_ESCROW,
        resources: [{ resourceId: USD, fungibleAmount: 100n }],
        datum: encodeLedgerCbor(encodeEscrowDatum(escrowDatum)),
        capability: null,
      },
    ],
    resourceDeltas: [],
    redeemersByTarget: [
      {
        target: { kind: 'output', index: 0 },
        redeemer: encodeLedgerCbor(encodeEscrowRedeemer({ kind: 'Init' })),
        fuelLimit: 20000n,
      },
    ],
    declaredBounds: {
      maxFuel: 20000n,
      maxOutputs: 32,
      maxDatumBytes: 4096,
      validFromHeight: null,
      validUntilHeight: null,
    },
  }
  return signIntent(body)
}

function makeSpend(
  input: ObjectRef,
  redeemer: EscrowRedeemer,
  payee: OwnershipGuard,
  opts: { seller?: boolean; second?: ObjectRef } = {},
): TransitionIntent {
  const inputs = opts.second ? [input, opts.second] : [input]
  inputs.sort((a, b) => toHex(a.objectId).localeCompare(toHex(b.objectId)))
  const outs: ProposedObject[] = [
    {
      identity: { kind: 'fresh' },
      ownership: payee,
      resources: [{ resourceId: USD, fungibleAmount: 100n }],
      datum: encodeLedgerCbor(nil),
      capability: null,
    },
  ]
  if (opts.second) {
    outs.push({
      identity: { kind: 'fresh' },
      ownership: { kind: 'ownedByPrincipal', principalId: fixed(99) },
      resources: [{ resourceId: USD, fungibleAmount: 100n }],
      datum: encodeLedgerCbor(nil),
      capability: null,
    })
  }
  const rBytes = encodeLedgerCbor(encodeEscrowRedeemer(redeemer))
  const redeemers: IntentBody['redeemersByTarget'] = inputs.map((_, i) => ({
    target: { kind: 'input', index: i },
    redeemer: rBytes,
    fuelLimit: 20000n,
  }))
  if (payee.kind === 'sharedByPredicate') {
    redeemers.push({
      target: { kind: 'output', index: 0 },
      redeemer: encodeLedgerCbor(encodeEscrowRedeemer({ kind: 'Init' })),
      fuelLimit: 20000n,
    })
  }
  const body: IntentBody = {
    logId: LOG_ID,
    domainId: 'escrow',
    authorityHeight: 1n,
    commandId: null,
    requiredSigners: [opts.seller ? BOB : ALICE],
    consumedInputs: inputs,
    readOnlyRefs: [],
    proposedOutputs: outs,
    resourceDeltas: [],
    redeemersByTarget: redeemers,
    declaredBounds: {
      maxFuel: 20000n * BigInt(redeemers.length),
      maxOutputs: 32,
      maxDatumBytes: 4096,
      validFromHeight: null,
      validUntilHeight: null,
    },
  }
  return signIntent(body)
}

function makeFact(
  intent: TransitionIntent,
  authorTime: bigint,
  agreements?: readonly SignedBilateralAgreement[],
): SettlementFact {
  const raw = encodeLedgerCbor(
    array([encodeIntentBody(intent.body), array(intent.signatures.map(s => bytes(s)))]),
  )
  return {
    factId: sha256(raw),
    principalId: intent.body.requiredSigners[0]!,
    authorTime,
    payload: raw,
    intent,
    agreements,
  }
}

function makeBatch(
  height: bigint,
  effectiveTimeMs: bigint,
  predecessorHash: Uint8Array | null,
  authorityCut: AuthoritySnapshot,
  orderedFacts: SettlementFact[],
  stmtSeed: number,
): SettlementBatch {
  return commitBatch({
    kind: 'settlement-batch',
    logId: LOG_ID,
    domainId: 'escrow',
    contractHash: CONTRACT_HASH,
    epoch: 1n,
    height,
    statementHash: fixed(stmtSeed),
    predecessorHash,
    effectiveTimeMs,
    authoredThroughMs: null,
    authorityCut,
    dependencies: {},
    orderedFacts,
    inputCommitment: fixed(0),
  }) as SettlementBatch
}

describe('Phase 0 — 18 Golden Conformance Vectors (TS ↔ Lean 4 Parity)', () => {
  it('SHA-256 matches Node crypto & Strict Ledger CBOR rejects floats/non-canonical encodings', () => {
    for (const msg of ['', 'abc', 'chronolog/principal/v1', 'a'.repeat(1000)]) {
      const b = new TextEncoder().encode(msg)
      const expected = createHash('sha256').update(b).digest('hex')
      expect(toHex(sha256(b))).toBe(expected)
    }
    expect(() => decodeLedgerCbor(new Uint8Array([0xfb, 0x3f, 0xf0, 0, 0, 0, 0, 0, 0]))).toThrow()
    expect(() => decodeLedgerCbor(new Uint8Array([0x9f, 0xff]))).toThrow()
    expect(() => decodeLedgerCbor(new Uint8Array([0x18, 0x05]))).toThrow()
    const bounds = checkProgram(escrow_v1)
    expect(bounds.maxSteps).toBeGreaterThan(0n)
    expect(staticMaxSteps(escrow_v1)).toBe(bounds.maxSteps)
  })

  it('GV-01: Principal derivation matches Lean 4 oracle bit-for-bit', () => {
    const lean = leanVectors.get('GV-01')!
    expect(toHex(ALICE)).toBe(lean.principalId)
    expect(ALICE.length).toBe(32)
  })

  it('GV-02: Canonical IntentBody CBOR, txId, sigPayload & materialized ObjectIds match Lean 4 bit-for-bit', () => {
    const lean = leanVectors.get('GV-02')!
    const tx = makeTransfer(true)
    const cbor = encodeLedgerCbor(encodeIntentBody(tx.body))
    const id = txId(tx.body)
    const sp = sigPayload(tx.body.logId, tx.body.domainId, id)
    const outs = materializeOutputs(tx.body, id)

    expect(toHex(cbor)).toBe(lean.cbor)
    expect(toHex(id)).toBe(lean.txId)
    expect(toHex(sp)).toBe(lean.sigPayload)
    expect(outs.map(o => toHex(o.objectId))).toEqual(lean.objectIds)
    expect(outs.map(o => o.version.toString())).toEqual(lean.versions)
  })

  it('GV-03: Authored-CRDT deterministic tie ordering matches Lean 4 bit-for-bit', () => {
    const lean = leanVectors.get('GV-03')!
    const ordered = orderAuthoredFacts([
      { factId: fixed(2), effectiveTimeMs: 100n, principalId: ALICE },
      { factId: fixed(1), effectiveTimeMs: 100n, principalId: BOB },
    ])
    expect(ordered.map(f => toHex(f.factId))).toEqual(lean.order)
    expect(ordered.map(f => toHex(f.principalId))).toEqual(lean.principalIds)
  })

  it('GV-04: Settled permutation executes exact committed order & rejects permuted batch', () => {
    const lean = leanVectors.get('GV-04')!
    const a = makeAgreement(500n)
    const auth1 = makeAuthority(1n)
    const fLater = makeFact(makeTransfer(false, 1n, fixed(91)), 500n)
    const fEarlier = makeFact(makeTransfer(false, 1n, fixed(92)), 100n)
    const batch = makeBatch(1n, 200n, null, auth1, [fLater, fEarlier], 22)

    const engine = new DomainFoldEngine(makeGenesis(a), makeFoldConfig([auth1]))
    const res = engine.foldBatch(batch)
    expect(res.outcomes.map(o => (o.ok ? 'accepted' : o.code))).toEqual(lean.outcomes)

    const badBatch: SettlementBatch = { ...batch, orderedFacts: [fEarlier, fLater] }
    const engine2 = new DomainFoldEngine(makeGenesis(a), makeFoldConfig([auth1]))
    expect(() => engine2.foldBatch(badBatch)).toThrow(/INPUT_COMMITMENT_MISMATCH/)
  })

  it('GV-05: Late authored transfer accepted at committed batch effectiveTimeMs', () => {
    const lean = leanVectors.get('GV-05')!
    const a = makeAgreement(500n)
    const auth1 = makeAuthority(1n)
    const engine = new DomainFoldEngine(makeGenesis(a), makeFoldConfig([auth1]))
    engine.foldBatch(makeBatch(1n, 200n, null, auth1, [], 22))
    const b2 = makeBatch(2n, 300n, fixed(22), auth1, [makeFact(makeTransfer(false), 100n)], 23)
    const res = engine.foldBatch(b2)
    expect(res.outcomes.map(o => (o.ok ? 'accepted' : o.code))).toEqual(lean.outcomes)
    expect(res.inputFrontier.effectiveTimeMs).toBe(300n)
  })

  it('GV-06: Authority revocation pinned per height (replay accepted, h=2 rejects Alice, withdrawal forbidden)', () => {
    const lean = leanVectors.get('GV-06')!
    const a = makeAgreement(500n)
    const auth1 = makeAuthority(1n, true)
    const auth2 = makeAuthority(2n, false)
    const engine = new DomainFoldEngine(makeGenesis(a), makeFoldConfig([auth1, auth2]))
    const r1 = engine.foldBatch(makeBatch(1n, 200n, null, auth1, [makeFact(makeTransfer(false, 1n), 100n)], 22))
    expect(r1.outcomes.map(o => (o.ok ? 'accepted' : o.code))).toEqual(lean.first)
    expect(() => engine.withdraw(fixed(99))).toThrow(/RETROACTIVE_WITHDRAWAL_FORBIDDEN/)

    const r2 = engine.foldBatch(makeBatch(2n, 300n, fixed(22), auth2, [makeFact(makeTransfer(false, 2n), 250n)], 23))
    expect(r2.outcomes.map(o => (o.ok ? 'accepted' : o.code))).toEqual(lean.second)
  })

  it('GV-07 & GV-08: Valid U256 transfer & duplicate consumption match Lean 4 roots bit-for-bit', () => {
    const lean7 = leanVectors.get('GV-07')!
    const lean8 = leanVectors.get('GV-08')!
    const a = makeAgreement(500n)
    const auth1 = makeAuthority(1n)
    const state = makeGenesis(a)
    const tx = makeTransfer(false)
    const ctx: BatchContext = {
      ...makeFoldConfig([auth1]),
      height: 1n,
      batchIndex: 0,
      factId: fixed(16),
      effectiveTimeMs: 200n,
      authorityCut: auth1,
      authority: auth1,
      remainingStatementFuel: 120000n,
      orderingMode: 'settled-sequence',
    }
    const r1 = executeTransition(state, tx, ctx)
    expect(r1.ok).toBe(true)
    if (!r1.ok) throw new Error(r1.code)
    expect(toHex(r1.state.ledgerTopicState[0]!)).toBe(lean7.objectsRoot)
    expect(toHex(r1.state.ledgerTopicState[1]!)).toBe(lean7.consumedRoot)

    const r2 = executeTransition(r1.state, tx, { ...ctx, height: 2n, factId: fixed(17) })
    expect(r2.ok).toBe(false)
    if (r2.ok) throw new Error('expected rejected')
    expect(r2.code).toBe(lean8.code)
    expect(toHex(r2.state.ledgerTopicState[0]!)).toBe(toHex(r1.state.ledgerTopicState[0]!))
  })

  it('GV-09, GV-10, GV-11, GV-12, GV-13: Escrow Init, Release, Two-Escrows-One-Payout, Locked Payout & Deadline Boundaries', () => {
    const a = makeAgreement(500n)
    const auth1 = makeAuthority(1n)
    const baseCtx: BatchContext = {
      ...makeFoldConfig([auth1]),
      height: 1n,
      batchIndex: 0,
      factId: fixed(16),
      effectiveTimeMs: 200n,
      authorityCut: auth1,
      authority: auth1,
      remainingStatementFuel: 120000n,
      orderingMode: 'settled-sequence',
      agreements: [a],
    }

    // GV-09: Init
    const initTx = makeFund(a)
    const funded = executeTransition(makeGenesis(a), initTx, baseCtx)
    expect(funded.ok).toBe(true)
    if (!funded.ok) throw new Error(funded.code)
    const out0 = materializeOutputs(initTx.body)[0]!
    const escrowRef: ObjectRef = { objectId: out0.objectId, version: out0.version }

    // GV-10: Authorized Release at t = 300 < 500
    const relTx = makeSpend(escrowRef, { kind: 'Release', agreementSignedByBoth: false }, { kind: 'ownedByPrincipal', principalId: BOB })
    const released = executeTransition(funded.state, relTx, { ...baseCtx, height: 2n, effectiveTimeMs: 300n, factId: fixed(17) })
    expect(released.ok).toBe(true)
    if (!released.ok) throw new Error(released.code)
    expect(released.effects.map(o => o.effectKind)).toEqual(['escrow.released'])
    expect(leanVectors.get('GV-10')!.accepted).toBe(true)

    // GV-11: Two escrows, one payout -> REJECTED (double-satisfaction closed!)
    const preDouble = funded.state.fork()
    const escrowObj = preDouble.objects.get(toHex(escrowRef.objectId))!
    const secondRef: ObjectRef = { objectId: fixed(50), version: 0n }
    preDouble.objects.set(toHex(secondRef.objectId), { ...escrowObj, objectId: secondRef.objectId, version: 0n })
    preDouble.supply.set(toHex(USD), { resourceId: USD, totalMinted: 200n, totalBurned: 0n, circulating: 200n })
    const doubleTx = makeSpend(escrowRef, { kind: 'Release', agreementSignedByBoth: false }, { kind: 'ownedByPrincipal', principalId: BOB }, { second: secondRef })
    const doubleRes = executeTransition(preDouble, doubleTx, { ...baseCtx, height: 2n, effectiveTimeMs: 300n, factId: fixed(17) })
    expect(doubleRes.ok).toBe(false)
    expect(leanVectors.get('GV-11')!.accepted).toBe(false)

    // GV-12: Locked beneficiary output -> REJECTED!
    for (const badGuard of [
      { kind: 'ownedByPredicate', predicateRef: ['cas', fixed(7)] as const, paramsDigest: fixed(8), checkOnInit: false } as OwnershipGuard,
      SHARED_ESCROW,
      { kind: 'immutable' } as OwnershipGuard,
    ]) {
      const lockedTx = makeSpend(escrowRef, { kind: 'Release', agreementSignedByBoth: false }, badGuard)
      const lockedRes = executeTransition(funded.state, lockedTx, { ...baseCtx, height: 2n, effectiveTimeMs: 300n, factId: fixed(17) })
      expect(lockedRes.ok).toBe(false)
    }
    expect(leanVectors.get('GV-12')!.accepted).toBe(false)

    // GV-13: Timeout refund boundary at 499, 500, 501
    for (const now of [499n, 500n, 501n]) {
      const rRel = executeTransition(
        funded.state,
        makeSpend(escrowRef, { kind: 'Release', agreementSignedByBoth: false }, { kind: 'ownedByPrincipal', principalId: BOB }),
        { ...baseCtx, height: 2n, effectiveTimeMs: now, factId: fixed(17) },
      )
      const rRef = executeTransition(
        funded.state,
        makeSpend(escrowRef, { kind: 'Refund' }, { kind: 'ownedByPrincipal', principalId: ALICE }),
        { ...baseCtx, height: 2n, effectiveTimeMs: now, factId: fixed(17) },
      )
      expect(rRel.ok).toBe(now < 500n)
      expect(rRef.ok).toBe(now >= 500n)
    }
    const lean13 = leanVectors.get('GV-13')!.cases as any[]
    expect(lean13.map((c: any) => [c.time, c.release.accepted, c.refund.accepted])).toEqual([
      [499, true, false],
      [500, false, true],
      [501, false, true],
    ])
  })

  it('GV-14 & GV-15: Missing CAS dependency interrupts cleanly & mid-batch resume matches uninterrupted fold', () => {
    const a = makeAgreement(500n)
    const auth1 = makeAuthority(1n)
    const facts: SettlementFact[] = []
    let curInput = ALICE_REF
    for (let i = 0; i < 3; i++) {
      const fTx = makeFund(a, curInput)
      const o0 = materializeOutputs(fTx.body)[0]!
      const eRef: ObjectRef = { objectId: o0.objectId, version: o0.version }
      const rTx = makeSpend(eRef, { kind: 'Refund' }, { kind: 'ownedByPrincipal', principalId: ALICE }, { seller: true })
      const o1 = materializeOutputs(rTx.body)[0]!
      curInput = { objectId: o1.objectId, version: o1.version }
      facts.push(makeFact(fTx, BigInt(100 + i * 2), [a]))
      facts.push(makeFact(rTx, BigInt(101 + i * 2), [a]))
    }

    const batch = makeBatch(1n, 200n, null, auth1, facts, 22)

    const cleanEngine = new DomainFoldEngine(makeGenesis(a), makeFoldConfig([auth1]))
    const cleanRes = cleanEngine.foldBatch(batch)
    expect(cleanRes.outcomes.every(o => o.ok)).toBe(true)

    // GV-14: missing fact 0 raises FoldInterruptedError without committing
    const faultySingle = new DomainFoldEngine(makeGenesis(a), makeFoldConfig([auth1]))
    faultySingle.cas.injectMissing(facts[0]!.factId)
    expect(() => faultySingle.foldBatch(batch)).toThrow(FoldInterruptedError)
    expect(faultySingle.settledHeight).toBe(0n)

    // GV-15: missing fact 3 interrupts mid-batch, then resumes to bit-identical ExecutionFrontier & fuel
    const faultyMid = new DomainFoldEngine(makeGenesis(a), makeFoldConfig([auth1]))
    faultyMid.cas.injectMissing(facts[3]!.factId)
    let caught: FoldInterruptedError | null = null
    try {
      faultyMid.foldBatch(batch)
    } catch (e) {
      if (e instanceof FoldInterruptedError) caught = e
      else throw e
    }
    expect(caught).not.toBeNull()
    expect(caught!.cursor!.batchOffset).toBe(3)
    expect(faultyMid.settledHeight).toBe(0n)

    faultyMid.cas.hydrate(facts[3]!.factId)
    const resumedRes = faultyMid.resumeBatch(batch, caught!.cursor!)
    expect(toHex(executionFrontierHash(resumedRes.executionFrontier))).toBe(
      toHex(executionFrontierHash(cleanRes.executionFrontier)),
    )
    expect(resumedRes.executionFrontier.statementFuelUsed).toBe(cleanRes.executionFrontier.statementFuelUsed)
    expect(leanVectors.get('GV-15')!.matchesUninterrupted).toBe(true)
  })

  it('GV-16: Late offline collaborative edit changes collab root while leaving escrow root bit-for-bit unchanged', () => {
    const a = makeAgreement(500n)
    const auth1 = makeAuthority(1n)
    const multi = new MultiDomainLog(LOG_ID)
    multi.addLedger(new DomainFoldEngine(makeGenesis(a), makeFoldConfig([auth1])))

    const collabCut1: VerifiedNotaryCut = {
      kind: 'notary-cut',
      logId: LOG_ID,
      domainId: 'collab',
      notaryId: ALICE,
      receiptWatermarkMs: 150n,
      authoredThroughMs: null,
      statementHash: fixed(71),
      predecessorHash: null,
      authorityCut: auth1,
      dependencies: {},
      orderedFacts: [{ factId: fixed(61), principalId: ALICE, authorTime: 100n, payload: new TextEncoder().encode('doc_v1') }],
    }
    multi.fold(collabCut1)
    multi.fold(makeBatch(1n, 200n, null, auth1, [makeFact(makeFund(a), 150n, [a])], 22))
    const collabBefore = toHex(multi.domainStateRoot('collab'))
    const escrowBefore = toHex(multi.domainStateRoot('escrow'))

    const collabCut2: VerifiedNotaryCut = {
      kind: 'notary-cut',
      logId: LOG_ID,
      domainId: 'collab',
      notaryId: ALICE,
      receiptWatermarkMs: 250n,
      authoredThroughMs: null,
      statementHash: fixed(72),
      predecessorHash: fixed(71),
      authorityCut: auth1,
      dependencies: {},
      orderedFacts: [{ factId: fixed(62), principalId: BOB, authorTime: 50n, payload: new TextEncoder().encode('doc_v0_backdated') }],
    }
    multi.fold(collabCut2)
    expect(toHex(multi.domainStateRoot('collab'))).not.toBe(collabBefore)
    expect(toHex(multi.domainStateRoot('escrow'))).toBe(escrowBefore)
    expect(leanVectors.get('GV-16')!.executionUnchanged).toBe(true)
  })

  it('GV-17: Checkpoint continuation matches full genesis replay bit-for-bit', () => {
    const a = makeAgreement(500n)
    const auth1 = makeAuthority(1n)
    const initTx = makeFund(a)
    const o0 = materializeOutputs(initTx.body)[0]!
    const eRef: ObjectRef = { objectId: o0.objectId, version: o0.version }
    const relTx = makeSpend(eRef, { kind: 'Release', agreementSignedByBoth: false }, { kind: 'ownedByPrincipal', principalId: BOB })

    const b1 = makeBatch(1n, 200n, null, auth1, [makeFact(initTx, 100n, [a])], 22)
    const b2 = makeBatch(2n, 300n, fixed(22), auth1, [makeFact(relTx, 250n, [a])], 23)

    const cfg = makeFoldConfig([auth1])
    const full = new DomainFoldEngine(makeGenesis(a), cfg)
    full.foldBatch(b1)
    const ckpt = full.exportCheckpoint()
    const fullFinal = full.foldBatch(b2)

    const booted = DomainFoldEngine.fromCheckpoint(ckpt, cfg, checkpointDigest(ckpt.header))
    expect(booted.computation).toBe('checkpoint-trusted')
    const ckptFinal = booted.foldBatch(b2)
    expect(toHex(executionFrontierHash(ckptFinal.executionFrontier))).toBe(
      toHex(executionFrontierHash(fullFinal.executionFrontier)),
    )
    expect(leanVectors.get('GV-17')!.matchesReplay).toBe(true)
  })

  it('GV-18 & [4, 1, 1, 1] Weighted BFT QC: Rejects unrelated execution root & enforces weighted thresholds', () => {
    const lean18 = leanVectors.get('GV-18')!
    expect(lean18.code).toBe('export:unauthenticated_execution_root')

    const keys = [key(11), key(12), key(13), key(14)]
    const committee: CommitteeConfig = {
      members: [
        { principalId: principalId(keys[0]!), pubKey: keys[0]!, weight: 4n },
        { principalId: principalId(keys[1]!), pubKey: keys[1]!, weight: 1n },
        { principalId: principalId(keys[2]!), pubKey: keys[2]!, weight: 1n },
        { principalId: principalId(keys[3]!), pubKey: keys[3]!, weight: 1n },
      ],
    }
    const cfgHash = committeeConfigHash(committee)
    const signable = {
      kind: 'commit' as const,
      logId: LOG_ID,
      domainId: 'escrow',
      contractHash: CONTRACT_HASH,
      epoch: 1n,
      height: 1n,
      committeeConfigHash: cfgHash,
      statementHash: fixed(22),
      inputFrontierHash: fixed(23),
      predecessorHash: null,
    }
    const digest = settlementCommitPreimage(signable)
    const ctx = {
      logId: LOG_ID,
      domainId: 'escrow',
      contractHash: CONTRACT_HASH,
      epoch: 1n,
      height: 1n,
      verifySignature: fixtureVerify,
    }
    const qcOf = (bitmap: number, signerIndices: number[]): SettlementQC => ({
      format: 'chronolog-settlement-qc/v1',
      qcKind: 'commit',
      committeeConfigHash: cfgHash,
      signerBitmap: new Uint8Array([bitmap]),
      signatures: signerIndices.map(i => fixtureSign(keys[i]!, digest)),
    })

    expect(verifySettlementQC(signable, qcOf(0x0e, [1, 2, 3]), committee, ctx).ok).toBe(false)
    expect(verifySettlementQC(signable, qcOf(0x01, [0]), committee, ctx).ok).toBe(false)
    expect(verifySettlementQC(signable, qcOf(0x03, [0, 1]), committee, ctx).ok).toBe(true)
    expect(verifySettlementQC(signable, qcOf(0x13, [0, 1]), committee, ctx).ok).toBe(false)

    const leanQc = runLeanOracle(['weighted-qc'])[0]!
    expect(leanQc.bitmaps['0e'].accepted).toBe(false)
    expect(leanQc.bitmaps['01'].accepted).toBe(false)
    expect(leanQc.bitmaps['03'].accepted).toBe(true)
    expect(leanQc.bitmaps['13'].accepted).toBe(false)

    // Full TypeScript verifyCertifiedExport GV-18:
    // Build a real released escrow outbox record + valid input QC, then verify:
    // (1) Forged execution root R_fake without replay or ExecutionQC -> export:unauthenticated_execution_root
    // (2) Valid Option A independent replay -> accepted (local-replay), forged R_fake still rejected
    // (3) Valid Option B ExecutionQC -> accepted under POLICY_BFT_COMMITTEE_ATTESTED, rejected under POLICY_BFT_PREFIX
    const a = makeAgreement(500n)
    const auth1 = makeAuthority(1n)
    const initTx = makeFund(a)
    const o0 = materializeOutputs(initTx.body)[0]!
    const eRef: ObjectRef = { objectId: o0.objectId, version: o0.version }
    const relTx = makeSpend(eRef, { kind: 'Release', agreementSignedByBoth: false }, { kind: 'ownedByPrincipal', principalId: BOB })
    const b1 = makeBatch(1n, 200n, null, auth1, [makeFact(initTx, 100n, [a])], 22)
    const b2 = makeBatch(2n, 300n, fixed(22), auth1, [makeFact(relTx, 250n, [a])], 23)

    const eng = new DomainFoldEngine(makeGenesis(a), makeFoldConfig([auth1]))
    eng.foldBatch(b1)
    const r2 = eng.foldBatch(b2)
    const outboxRec = [...eng.state.outbox.values()][0]!
    expect(outboxRec.effectKind).toBe('escrow.released')

    const outboxTable = eng.state.outboxTable
    const lts = eng.state.ledgerTopicState
    const topicTable = eng.state.topicsTable
    const domainHeader: DomainHeader = eng.state.domainHeader
    const payloadVal = decodeLedgerCbor(outboxRec.payload)
    const core = {
      format: 'chronolog-certified-export/v1' as const,
      sourceLogId: LOG_ID,
      sourceDomainId: 'escrow',
      sourceTopic: 'ledger',
      sourceTable: 'outbox' as const,
      stateKey: outboxRec.effectId,
      claimType: 'escrow-released',
      documentDigest: null,
      documentRef: null,
      payloadDigest: exportPayloadDigest(payloadVal),
      targetAudience: null,
      expiresAtMs: null,
      singleUse: false,
    }
    const expId = exportId(core)
    const inputF = r2.inputFrontier
    const execF = r2.executionFrontier
    const commitSignable = {
      logId: inputF.logId,
      domainId: inputF.domainId,
      contractHash: inputF.contractHash,
      epoch: inputF.epoch,
      height: inputF.height,
      committeeConfigHash: cfgHash,
      statementHash: inputF.statementHash,
      inputFrontierHash: inputFrontierHash(inputF),
      predecessorHash: inputF.predecessorHash,
    }
    const commitDigest = settlementCommitPreimage(commitSignable)
    const commitQcCbor = encodeLedgerCbor(toCbor({
      format: 'chronolog-settlement-qc/v1',
      qcKind: 'commit',
      committeeConfigHash: cfgHash,
      signerBitmap: new Uint8Array([0x03]),
      signatures: [0, 1].map(i => fixtureSign(keys[i]!, commitDigest)),
    }))

    const authSlot: DependencySlot = {
      slotId: 'authority',
      relation: 'authority',
      required: true,
      expectedLogId: LOG_ID,
      expectedDomainId: 'authority',
      commitment: auth1.authorityRoot,
    }
    const authInputF = {
      ...inputF,
      domainId: 'authority',
      height: auth1.authorityHeight,
      statementHash: auth1.authorityStatementHash,
      predecessorHash: null,
    }
    const authExecF = {
      ...execF,
      domainId: 'authority',
      inputFrontierHash: inputFrontierHash(authInputF),
      domainStateRoot: auth1.authorityRoot,
    }
    const authBundle: ClaimBundle = {
      schema: 'chronolog-claim-bundle/v1-draft',
      subject: {
        logId: LOG_ID,
        domainId: 'authority',
        contractHash: CONTRACT_HASH,
        epoch: 1n,
        programHash: fixed(30),
        configHash: fixed(31),
        bindingSealed: true,
        authorityHeight: auth1.authorityHeight,
        authorityRoot: auth1.authorityRoot,
        stateOrValueRef: { kind: 'domain-state', domainStateRoot: auth1.authorityRoot, claimedOutputDigest: auth1.authorityRoot },
      },
      coverage: authInputF,
      execution: authExecF,
      artifacts: {
        certifiedFrontier: {
          inputFrontier: authInputF,
          inputCert: { kind: 'committee-quorum', statementCbor: encodeLedgerCbor(bytes(authInputF.statementHash)), quorumCertCbor: commitQcCbor },
        },
      },
      requiredDependencies: [],
      dependencyCommitments: [],
    }
    const authFact = {
      kind: 'local-replay' as const,
      binding: {
        logId: LOG_ID,
        domainId: 'authority',
        contractHash: CONTRACT_HASH,
        epoch: 1n,
        programHash: fixed(30),
        configHash: fixed(31),
        inputFrontierHash: inputFrontierHash(authInputF),
        executionFrontierHash: executionFrontierHash(authExecF),
        claimedOutputDigest: auth1.authorityRoot,
        dependencyCommitmentsDigest: sha256(encodeLedgerCbor(array([]))),
      },
      replayBasis: 'genesis' as const,
      runtimeProfile: 'wasm-pure' as const,
      fuelConsumed: authExecF.statementFuelUsed,
    }
    const authClaim: ClosedVerifiedClaim = {
      bundle: authBundle,
      bundleDigest: fixed(99),
      inputFrontierHash: inputFrontierHash(authInputF),
      executionFrontierHash: executionFrontierHash(authExecF),
      verifiedComputation: authFact,
      computationFacts: new Set([authFact]),
      contradicted: null,
      verifiedDisclosure: { kind: 'public' },
      portableAvailabilityFacts: new Set([{ kind: 'claim-witness-complete', witnessDigest: fixed(98) }]),
      verifiedDependencies: new Map(),
      verifiedOrdering: {
        mode: 'settled-sequence',
        contractHash: CONTRACT_HASH,
        epoch: 1n,
        height: auth1.authorityHeight,
        statementHash: auth1.authorityStatementHash,
        authorityHeight: auth1.authorityHeight,
        authorityRoot: auth1.authorityRoot,
        recoveryFence: 0n,
        protectCertifiedPrefix: true,
        closedEnvironment: true,
        stability: 'prefix',
        halted: false,
        faultModel: { kind: 'tendermint-bft', quorumWeight: 5n, totalWeight: 7n },
      },
    }

    const makeBundle = (ef: typeof execF, execCert: ClaimBundle['artifacts']['certifiedFrontier']['execution'] extends infer E ? E extends { executionCert: infer C } ? C : never : never): ClaimBundle => ({
      schema: 'chronolog-claim-bundle/v1-draft',
      subject: {
        logId: LOG_ID,
        domainId: 'escrow',
        contractHash: CONTRACT_HASH,
        epoch: 1n,
        programHash: fixed(30),
        configHash: fixed(31),
        bindingSealed: true,
        authorityHeight: auth1.authorityHeight,
        authorityRoot: auth1.authorityRoot,
        stateOrValueRef: {
          kind: 'certified-export',
          exportId: expId,
          claimedOutputDigest: core.payloadDigest,
          domainStateRoot: ef.domainStateRoot,
        },
      },
      coverage: inputF,
      execution: ef,
      artifacts: {
        certifiedFrontier: {
          inputFrontier: inputF,
          inputCert: { kind: 'committee-quorum', statementCbor: encodeLedgerCbor(bytes(inputF.statementHash)), quorumCertCbor: commitQcCbor },
          execution: {
            executedInputFrontier: inputF,
            executedInputCert: { kind: 'committee-quorum', statementCbor: encodeLedgerCbor(bytes(inputF.statementHash)), quorumCertCbor: commitQcCbor },
            executionFrontier: ef,
            executionCert: execCert,
          },
        },
      },
      requiredDependencies: [authSlot],
      dependencyCommitments: [authSlot.commitment],
    })

    const policyCtx: ClosedPolicyContext = {
      expectedSubject: { logId: LOG_ID, domainId: 'escrow', contractHash: CONTRACT_HASH, programHash: fixed(30), configHash: fixed(31) },
      committedTimeMs: 300n,
      committedHeight: 2n,
      maxDependencyDepth: 8,
      trustAnchors: {
        recognizedLogs: new Map([
          [toHex(LOG_ID), { logId: LOG_ID, pinnedAuthorityRoot: auth1.authorityRoot, pinnedCommitteeKeys: committee.members.map(m => m.pubKey) }],
        ]),
        qualifiedProofBackends: new Map(),
      },
    }

    const baseEnv = {
      committee,
      contractHash: CONTRACT_HASH,
      epoch: 1n,
      programHash: fixed(30),
      configHash: fixed(31),
      genesisRoot: fixed(32),
      verifySignature: fixtureVerify,
      verifiedDependencies: new Map([['authority', { slot: authSlot, status: 'verified' as const, claim: authClaim }]]),
      targetLogId: LOG_ID,
      targetDomainId: 'target',
      closedEnvironment: true as const,
      policyContext: policyCtx,
    }

    const opening = {
      domainHeader,
      ledgerTopicState: lts,
      topicProof: topicTable.prove(new TextEncoder().encode('ledger')),
      stateProof: outboxTable.prove(outboxRec.effectId),
    }

    // (1) Forged / unauthenticated execution root R_fake without replay or ExecutionQC
    const fakeHeader: DomainHeader = { ...domainHeader, paramsRoot: fixed(250) }
    const fakeExecF = { ...execF, domainStateRoot: domainStateRoot(fakeHeader) }
    const fakeExport: CertifiedExport = {
      core,
      exportId: expId,
      payload: outboxRec.payload,
      opening: { ...opening, domainHeader: fakeHeader },
      claimBundle: makeBundle(fakeExecF, { kind: 'none' }),
    }
    const rFake = verifyCertifiedExport(fakeExport, POLICY_BFT_PREFIX, baseEnv)
    expect(rFake.ok).toBe(false)
    if (!rFake.ok) expect(rFake.code).toBe('export:unauthenticated_execution_root')

    // (2) Option A: independent replay rejects R_fake and accepts authentic executionFrontier
    const rFakeReplay = verifyCertifiedExport(fakeExport, POLICY_BFT_PREFIX, {
      ...baseEnv,
      replay: () => ({ executionFrontier: execF, computation: 'local-replay', genesisRoot: fixed(32) }),
    })
    expect(rFakeReplay.ok).toBe(false)
    if (!rFakeReplay.ok) expect(rFakeReplay.code).toBe('export:unauthenticated_execution_root')

    const realExportNoExecQc: CertifiedExport = {
      core,
      exportId: expId,
      payload: outboxRec.payload,
      opening,
      claimBundle: makeBundle(execF, { kind: 'none' }),
    }
    const rOptionA = verifyCertifiedExport(realExportNoExecQc, POLICY_BFT_PREFIX, {
      ...baseEnv,
      replay: () => ({ executionFrontier: execF, computation: 'local-replay', genesisRoot: fixed(32) }),
    })
    if (!rOptionA.ok) throw new Error(`rOptionA failed: ${rOptionA.code}`)
    expect(rOptionA.computation).toBe('local-replay')

    // (3) Option B: explicit ExecutionQC accepted under POLICY_BFT_COMMITTEE_ATTESTED, rejected under POLICY_BFT_PREFIX
    const execDigest = executionAttestationPreimage({
      logId: inputF.logId,
      domainId: inputF.domainId,
      contractHash: inputF.contractHash,
      epoch: inputF.epoch,
      committeeConfigHash: cfgHash,
      atInputHeight: inputF.height,
      signedAtHeight: inputF.height,
      executedInputFrontierHash: execF.inputFrontierHash,
      executionFrontierHash: executionFrontierHash(execF),
      domainStateRoot: execF.domainStateRoot,
    })
    const execQcCbor = encodeLedgerCbor(toCbor({
      format: 'chronolog-settlement-qc/v1',
      qcKind: 'execution',
      committeeConfigHash: cfgHash,
      signerBitmap: new Uint8Array([0x03]),
      signatures: [0, 1].map(i => fixtureSign(keys[i]!, execDigest)),
    }))
    const realExportWithExecQc: CertifiedExport = {
      core,
      exportId: expId,
      payload: outboxRec.payload,
      opening,
      claimBundle: makeBundle(execF, {
        kind: 'committee-exec-cert',
        atInputHeight: inputF.height,
        signedAtHeight: inputF.height,
        quorumCertCbor: execQcCbor,
      }),
    }
    const rOptionBRejected = verifyCertifiedExport(realExportWithExecQc, POLICY_BFT_PREFIX, baseEnv)
    expect(rOptionBRejected.ok).toBe(false)
    if (!rOptionBRejected.ok) expect(rOptionBRejected.code).toBe('export:unauthenticated_execution_root')

    const rOptionB = verifyCertifiedExport(realExportWithExecQc, POLICY_BFT_COMMITTEE_ATTESTED, baseEnv)
    if (!rOptionB.ok) throw new Error(`rOptionB failed: ${rOptionB.code}`)
    expect(rOptionB.computation).toBe('committee-attested')
  })
})

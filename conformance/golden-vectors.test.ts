import { describe, it, expect } from 'vitest'
import { createHash } from 'node:crypto'
import { execFileSync } from 'node:child_process'
import { resolve, dirname } from 'node:path'
import { fileURLToPath } from 'node:url'
import {
  sha256,
  toHex,
  utf8,
  principalId,
  sigPayload,
  txId,
  committeeConfigHash,
  settlementCommitPreimage,
  executionAttestationPreimage,
  encodeLedgerCbor,
  decodeLedgerCbor,
  encodeIntentBody,
  executionFrontierHash,
  inputFrontierHash,
  exportId,
  exportPayloadDigest,
  verifySettlementQC,
  verifyCertifiedExport,
  verifyInputQC,
  evaluateLocalAcceptancePolicy,
  POLICY_FINAL_PREFIX,
  POLICY_COMMITTEE_ATTESTED,
  bytes,
  array,
  toCbor,
  type ObjectRef,
  type OwnershipGuard,
  type CommitteeConfig,
  type SettlementQC,
  type CertifiedExport,
  type ClaimBundle,
  type ClosedPolicyContext,
  type ClosedVerifiedClaim,
  type DependencySlot,
  type ExecutionFrontier,
  type FinalCutInput,
  verifyFinalCuts,
  certificateRefBytes,
  type VersionedObject,
  type AcceptancePolicy,
  type LocalObservations,
  type VerifiedClaim,
} from '@chronolog-ledger/core'
import { checkProgram, staticMaxSteps } from '@chronolog-ledger/crl-ref'
import { escrow_v1 } from '@chronolog-ledger/ledger-program'
import {
  executeTransition,
  ledgerStateRoot,
  materializeOutputs,
  type BatchContext,
  type LedgerState,
  type TransitionResult,
} from '@chronolog-ledger/ledger-program'
import {
  fixed,
  key,
  fixtureSign,
  fixtureVerify,
  LOG_ID,
  CONTRACT_HASH,
  ALICE,
  ALICE_REF,
  AGREEMENT_REF,
  BOB,
  USD,
  SHARED_ESCROW,
  batchContext,
  makeAgreement,
  makeAuthority,
  makeGenesis,
  makeTransfer,
  makeFund,
  makeSpend,
  signIntent,
} from './ledger-fixtures.js'
import { ContentAddressedStore, MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { hexToBytes, proveProllyLookup } from '@chronolog/peer-session'
import { readFinalityCertificate } from '@chronolog-ledger/core/finality'
import { certify, finalLog } from './finality-fixture.js'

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

const outcome = (r: TransitionResult) => (r.ok ? 'accepted' : r.code)
const rootOf = (s: LedgerState) => toHex(ledgerStateRoot(s))
function accepted(r: TransitionResult): LedgerState {
  if (!r.ok) throw new Error(r.code)
  return r.state
}

// Authored order (GV-03) is Chronolog's: a page log orders its facts and the ledger consumes that
// order. GV-04, GV-05 (settled batches), GV-14, GV-15 (CAS interruption and resume of a batch fold),
// GV-16 (collaborative domain) and GV-17 (ledger checkpoint) tested removed shapes; Chronolog's own
// suites cover ordering, CAS and checkpoints. The oracle no longer builds GV-17 and still prints the
// others; nothing here reads them. IDs are never reused.
describe('Golden conformance vectors (TS ↔ Lean 4 parity)', () => {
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

  it('GV-06: A key withdrawn at the configured authority cut refuses its signer; the binding\'s revocation does too', () => {
    const lean = leanVectors.get('GV-06')!
    const first = executeTransition(makeGenesis(makeAgreement()), makeTransfer(false, 1n), batchContext())
    expect([outcome(first)]).toEqual(lean.first)
    // The oracle's attempt: spend Alice's successor (version 1, 30 USD) to Bob, pinned to authority cut 2
    const body = structuredClone(makeTransfer(false, 2n).body)
    body.consumedInputs = [{ ...ALICE_REF, version: 1n }]
    body.proposedOutputs = [{ ...body.proposedOutputs[0]!, resources: [{ resourceId: USD, fungibleAmount: 30n }] }]
    const attempt = signIntent(body)
    const at2 = (authority: BatchContext['authority']) =>
      executeTransition(accepted(first), attempt, batchContext({ effectiveTimeMs: 300n, factId: fixed(17), authority }))
    const withdrawn = at2(makeAuthority(2n, false))
    expect([outcome(withdrawn)]).toEqual(lean.second)
    expect(withdrawn).toMatchObject({ ok: false, stage: 2 })
    // Nearest neighbours: the key present is accepted, the same key revoked by the binding is refused
    expect(outcome(at2(makeAuthority(2n, true)))).toBe('accepted')
    expect(at2({ ...makeAuthority(2n, true), revokedPrincipals: new Set([toHex(ALICE)]) })).toMatchObject({ ok: false, code: 'auth:revoked', stage: 2 })
    expect(outcome(at2(makeAuthority(1n, true)))).toBe('auth:authority_cut_mismatch')
  })

  it('GV-07 & GV-08: Valid U256 transfer & duplicate consumption match Lean 4 roots bit-for-bit', () => {
    const lean7 = leanVectors.get('GV-07')!
    const lean8 = leanVectors.get('GV-08')!
    const state = makeGenesis(makeAgreement(500n))
    const tx = makeTransfer(false)
    const ctx = batchContext()
    const r1 = executeTransition(state, tx, ctx)
    expect(r1.ok).toBe(true)
    if (!r1.ok) throw new Error(r1.code)
    expect(r1.fuelUsed).toBe(BigInt(lean7.fuel))
    // The ledger's state commitment: the tables root of the one prolly tree, as Lean computes it
    expect(rootOf(r1.state)).toBe(lean7.tablesRoot)

    const r2 = executeTransition(r1.state, tx, { ...ctx, factId: fixed(17) })
    expect(r2.ok).toBe(false)
    if (r2.ok) throw new Error('expected rejected')
    expect(r2.code).toBe(lean8.code)
    expect(r2.state).toBe(r1.state)
    expect([rootOf(r1.state), rootOf(r2.state)]).toEqual([lean8.before, lean8.tablesRoot])
  })

  it('GV-09, GV-10, GV-11, GV-12, GV-13: Escrow Init, Release, Two-Escrows-One-Payout, Locked Payout & Deadline Boundaries', () => {
    const a = makeAgreement(500n)
    const baseCtx = batchContext({ agreements: [a] })
    const next = { ...baseCtx, effectiveTimeMs: 300n, factId: fixed(17) }
    const toBob: OwnershipGuard = { kind: 'ownedByPrincipal', principalId: BOB }
    const release = { kind: 'Release', agreementSignedByBoth: false } as const

    // GV-09: Init
    const initTx = makeFund(a)
    const funded = executeTransition(makeGenesis(a), initTx, baseCtx)
    expect(outcome(funded)).toBe(leanVectors.get('GV-09')!.code)
    if (!funded.ok) throw new Error(funded.code)
    expect(rootOf(funded.state)).toBe(leanVectors.get('GV-09')!.tablesRoot)
    const out0 = materializeOutputs(initTx.body)[0]!
    const escrowRef: ObjectRef = { objectId: out0.objectId, version: out0.version }
    // The escrow guard names escrow_v1's CAS reference, which the oracle computes from its own
    // escrow_v1 tree: equal transaction ids and escrow object ids pin the two programs byte for byte.
    expect({ txId: toHex(txId(initTx.body)), objectId: toHex(out0.objectId), agreementDigest: toHex(a.agreementDigest) })
      .toEqual({ txId: leanVectors.get('GV-09')!.txId, objectId: leanVectors.get('GV-09')!.objectId,
        agreementDigest: leanVectors.get('GV-09')!.agreementDigest })

    // GV-10: Authorized Release at t = 300 < 500, with its payout effect intention
    const released = executeTransition(funded.state, makeSpend(escrowRef, release, toBob), next)
    expect(outcome(released)).toBe(leanVectors.get('GV-10')!.code)
    if (!released.ok) throw new Error(released.code)
    expect([rootOf(funded.state), rootOf(released.state)])
      .toEqual([leanVectors.get('GV-10')!.before, leanVectors.get('GV-10')!.tablesRoot])
    expect(released.effects.map(e => e.topic)).toEqual(leanVectors.get('GV-10')!.effects)
    expect(released.effects[0]!.payload).toMatchObject({ kind: 'escrow.released', beneficiary: toHex(BOB), amount: '100' })

    // GV-11: Two escrows, one payout -> REJECTED (double-satisfaction closed)
    const preDouble = funded.state.fork()
    const escrowObj = preDouble.objects.get(toHex(escrowRef.objectId))!
    const secondRef: ObjectRef = { objectId: fixed(50), version: 0n }
    preDouble.objects.set(toHex(secondRef.objectId), { ...escrowObj, objectId: secondRef.objectId, version: 0n })
    preDouble.supply.set(toHex(USD), { resourceId: USD, totalMinted: 200n, totalBurned: 0n, circulating: 200n })
    const doubleRes = executeTransition(preDouble, makeSpend(escrowRef, release, toBob, { second: secondRef }), next)
    expect(outcome(doubleRes)).toBe(leanVectors.get('GV-11')!.code)
    expect(leanVectors.get('GV-11')!.accepted).toBe(false)
    expect([rootOf(preDouble), rootOf(doubleRes.state)]).toEqual([leanVectors.get('GV-11')!.before, leanVectors.get('GV-11')!.tablesRoot])
    // Statement fuel, refusals included: a refused predicate charges the steps it ran (spec 04 stage 5)
    expect([funded, released, doubleRes].map(r => r.fuelUsed))
      .toEqual(['GV-09', 'GV-10', 'GV-11'].map(id => BigInt(leanVectors.get(id)!.fuel)))

    // GV-12: Locked beneficiary output -> REJECTED
    for (const badGuard of [
      { kind: 'ownedByPredicate', predicateRef: ['cas', fixed(7)] as const, paramsDigest: fixed(8), checkOnInit: false } as OwnershipGuard,
      SHARED_ESCROW,
      { kind: 'immutable' } as OwnershipGuard,
    ]) {
      const lockedRes = executeTransition(funded.state, makeSpend(escrowRef, release, badGuard), next)
      expect(outcome(lockedRes)).toBe(leanVectors.get('GV-12')!.code)
      expect(lockedRes.fuelUsed).toBe(BigInt(leanVectors.get('GV-12')!.fuel))
      expect(rootOf(lockedRes.state)).toBe(leanVectors.get('GV-12')!.tablesRoot)
    }

    // GV-13: Timeout refund boundary at 499, 500, 501
    const lean13 = leanVectors.get('GV-13')!.cases as any[]
    expect(lean13.map((c: any) => [c.time, c.release.accepted, c.refund.accepted])).toEqual([
      [499, true, false],
      [500, false, true],
      [501, false, true],
    ])
    for (const c of lean13) {
      const at = { ...next, effectiveTimeMs: BigInt(c.time) }
      const rRel = executeTransition(funded.state, makeSpend(escrowRef, release, toBob), at)
      const rRef = executeTransition(funded.state, makeSpend(escrowRef, { kind: 'Refund' }, { kind: 'ownedByPrincipal', principalId: ALICE }), at)
      expect([c.time, outcome(rRel), outcome(rRef), rRel.fuelUsed, rRef.fuelUsed])
        .toEqual([c.time, c.release.code, c.refund.code, BigInt(c.release.fuel), BigInt(c.refund.fuel)])
      expect([rootOf(rRel.state), rootOf(rRef.state)]).toEqual([c.release.tablesRoot, c.refund.tablesRoot])
    }
  })

  it('GV-18 & [4, 1, 1, 1] Weighted BFT QC: Rejects unrelated execution root & enforces weighted thresholds', async () => {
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
      finalThroughMs: 1n,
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
      throughMs: 1n,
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
    // A well-signed commit QC over another final cut does not certify this one
    const laterCut = { ...signable, finalThroughMs: 2n }
    const laterQc: SettlementQC = { ...qcOf(0x03, [0, 1]), signatures: [0, 1].map(i => fixtureSign(keys[i]!, settlementCommitPreimage(laterCut))) }
    expect(verifySettlementQC(laterCut, laterQc, committee, { ...ctx, throughMs: 2n }).ok).toBe(true)
    expect(verifySettlementQC(laterCut, laterQc, committee, ctx)).toEqual({ ok: false, code: 'qc:context_mismatch' })

    const leanQc = runLeanOracle(['weighted-qc'])[0]!
    expect(leanQc.bitmaps['0e'].accepted).toBe(false)
    expect(leanQc.bitmaps['01'].accepted).toBe(false)
    expect(leanQc.bitmaps['03'].accepted).toBe(true)
    expect(leanQc.bitmaps['13'].accepted).toBe(false)

    // The bft-qc export verifier (evidence only): an objects-table export, as the oracle's GV-18
    // builds one, over the ledger tables the kernel produced for GV-09 and GV-10. The frontiers and
    // domain header are the evidence layer's own records; a page log's finality is Chronolog's.
    // (1) Forged execution root without replay or ExecutionQC -> export:unauthenticated_execution_root
    // (2) Independent replay -> accepted (local-replay); forged root still rejected
    // (3) ExecutionQC -> accepted under POLICY_COMMITTEE_ATTESTED, rejected under POLICY_FINAL_PREFIX
    const a = makeAgreement(500n)
    const initTx = makeFund(a)
    const o0 = materializeOutputs(initTx.body)[0]!
    const eRef: ObjectRef = { objectId: o0.objectId, version: o0.version }
    const relTx = makeSpend(eRef, { kind: 'Release', agreementSignedByBoth: false }, { kind: 'ownedByPrincipal', principalId: BOB })
    const funded = accepted(executeTransition(makeGenesis(a), initTx, batchContext({ agreements: [a] })))
    const released = executeTransition(funded, relTx, batchContext({ agreements: [a], effectiveTimeMs: 300n, factId: fixed(17) }))
    if (!released.ok) throw new Error(released.code)

    // The source log's final cuts: Chronolog finality certificates for its escrow domain and, nested,
    // its authority domain, verified from the CAS that holds them
    const { genesis, replica } = await finalLog()
    const cas = new ContentAddressedStore({ store: new MemoryBytesStore() })
    const { certificate } = await certify(genesis, replica, cas)
    const authorityCertificate = await readFinalityCertificate(cas, certificate.authority!)
    const SRC = hexToBytes(genesis.logId)
    const cutMs = (c: typeof certificate) => c.cut.lane === 'authored-order' ? BigInt(c.cut.finalThroughMs) : -1n
    const T = cutMs(certificate)
    const auth1 = { authorityCutMs: cutMs(authorityCertificate), authorityRoot: fixed(15) }
    const payload = toCbor({ agreementDigest: a.agreementDigest, beneficiary: BOB })
    const stateKey = fixed(40)
    const core = {
      format: 'chronolog-certified-export/v1' as const,
      sourceLogId: SRC,
      sourceDomainId: 'escrow',
      sourceTopic: 'ledger',
      sourceTable: 'objects' as const,
      stateKey,
      claimType: 'escrow-released',
      documentDigest: a.core.documentDigest,
      documentRef: null,
      payloadDigest: exportPayloadDigest(payload),
      targetAudience: null,
      expiresAtMs: null,
      singleUse: false,
    }
    const expId = exportId(core)
    // The exported record: an immutable object whose datum names the export
    const state = released.state.fork()
    const exported: VersionedObject = {
      objectId: stateKey, version: 0n, domainId: 'escrow', ownership: { kind: 'immutable' }, resources: [], capability: null,
      datum: encodeLedgerCbor(toCbor({ exportId: expId })),
      provenance: { originLogId: LOG_ID, originDomainId: 'escrow', createdTxId: released.txId },
    }
    state.objects.set(toHex(stateKey), exported)
    // The oracle's GV-18 source state is GV-10's; the export adds its record object to the tables
    expect(rootOf(released.state)).toBe(lean18.actualRoot)
    const tablesRoot = ledgerStateRoot(state)
    const inputF: FinalCutInput = {
      kind: 'final-cut', logId: SRC, domainId: 'escrow', orderingMode: 'authored-crdt', contractHash: CONTRACT_HASH,
      certificate, authorityLink: auth1, dependencies: {}, closedEnvironment: true,
    }
    const execF: ExecutionFrontier = {
      inputFrontierHash: inputFrontierHash(inputF), domainStateRoot: tablesRoot, statementFuelUsed: released.fuelUsed,
    }
    const commitSignable = {
      logId: inputF.logId,
      domainId: inputF.domainId,
      contractHash: CONTRACT_HASH,
      finalThroughMs: T,
      committeeConfigHash: cfgHash,
      statementHash: certificateRefBytes(certificate),
      inputFrontierHash: inputFrontierHash(inputF),
      predecessorHash: null,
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
      expectedLogId: SRC,
      expectedDomainId: 'authority',
      commitment: auth1.authorityRoot,
    }
    const authInputF: FinalCutInput = { ...inputF, domainId: 'authority', certificate: authorityCertificate }
    const finalCuts = await verifyFinalCuts([inputF, authInputF], cas)
    const authExecF = {
      ...execF,
      inputFrontierHash: inputFrontierHash(authInputF),
      domainStateRoot: auth1.authorityRoot,
    }
    const authBundle: ClaimBundle = {
      schema: 'chronolog-claim-bundle/v1-draft',
      subject: {
        logId: SRC,
        domainId: 'authority',
        contractHash: CONTRACT_HASH,
        programHash: fixed(30),
        configHash: fixed(31),
        bindingSealed: true,
        authorityCutMs: auth1.authorityCutMs,
        authorityRoot: auth1.authorityRoot,
        stateOrValueRef: { kind: 'domain-state', domainStateRoot: auth1.authorityRoot, claimedOutputDigest: auth1.authorityRoot },
      },
      coverage: authInputF,
      execution: authExecF,
      artifacts: {
        certifiedFrontier: {
          inputFrontier: authInputF,
          inputCert: { kind: 'committee-quorum', statementCbor: encodeLedgerCbor(bytes(certificateRefBytes(authorityCertificate))), quorumCertCbor: commitQcCbor },
        },
      },
      requiredDependencies: [],
      dependencyCommitments: [],
    }
    const authFact = {
      kind: 'local-replay' as const,
      binding: {
        logId: SRC,
        domainId: 'authority',
        contractHash: CONTRACT_HASH,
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
        mode: 'authored-crdt',
        contractHash: CONTRACT_HASH,
        throughMs: auth1.authorityCutMs,
        statementHash: certificateRefBytes(authorityCertificate),
        authorityCutMs: auth1.authorityCutMs,
        authorityRoot: auth1.authorityRoot,
        closedEnvironment: true,
        stability: 'prefix',
        halted: false,
        faultModel: { kind: 'bft-qc', committeeConfigHash: committeeConfigHash(committee), quorumWeight: 5n, totalWeight: 7n },
      },
    }

    const makeBundle = (ef: ExecutionFrontier, execCert: ClaimBundle['artifacts']['certifiedFrontier']['execution'] extends infer E ? E extends { executionCert: infer C } ? C : never : never): ClaimBundle => ({
      schema: 'chronolog-claim-bundle/v1-draft',
      subject: {
        logId: SRC,
        domainId: 'escrow',
        contractHash: CONTRACT_HASH,
        programHash: fixed(30),
        configHash: fixed(31),
        bindingSealed: true,
        authorityCutMs: auth1.authorityCutMs,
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
          inputCert: { kind: 'committee-quorum', statementCbor: encodeLedgerCbor(bytes(certificateRefBytes(certificate))), quorumCertCbor: commitQcCbor },
          execution: {
            executedInputFrontier: inputF,
            executedInputCert: { kind: 'committee-quorum', statementCbor: encodeLedgerCbor(bytes(certificateRefBytes(certificate))), quorumCertCbor: commitQcCbor },
            executionFrontier: ef,
            executionCert: execCert,
          },
        },
      },
      requiredDependencies: [authSlot],
      dependencyCommitments: [authSlot.commitment],
    })

    const policyCtx: ClosedPolicyContext = {
      expectedSubject: { logId: SRC, domainId: 'escrow', contractHash: CONTRACT_HASH, programHash: fixed(30), configHash: fixed(31) },
      committedTimeMs: T,
      maxDependencyDepth: 8,
      trustAnchors: {
        recognizedLogs: new Map([
          [toHex(SRC), { logId: SRC, pinnedAuthorityRoot: auth1.authorityRoot, pinnedCommitteeKeys: committee.members.map(m => m.pubKey) }],
        ]),
        qualifiedProofBackends: new Map(),
      },
    }

    const baseEnv = {
      committee,
      finalCuts,
      contractHash: CONTRACT_HASH,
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

    // A Chronolog prolly proof of the record's entry under the tables root
    const tablesCas = (state.backend as unknown as { cas: ContentAddressedStore }).cas
    const opening = { stateProof: await proveProllyLookup(tablesCas, toHex(tablesRoot), utf8('objects/' + toHex(stateKey))) }
    const replay = () => ({ executionFrontier: execF, computation: 'local-replay' as const, genesisRoot: fixed(32) })

    // (1) Forged / unauthenticated execution root R_fake without replay or ExecutionQC
    const fakeExecF = { ...execF, domainStateRoot: ledgerStateRoot(released.state) }
    const fakeExport: CertifiedExport = {
      core,
      exportId: expId,
      payload: encodeLedgerCbor(payload),
      opening,
      claimBundle: makeBundle(fakeExecF, { kind: 'none' }),
    }
    const rFake = verifyCertifiedExport(fakeExport, POLICY_FINAL_PREFIX, baseEnv)
    expect(rFake).toMatchObject({ ok: false, code: lean18.code })

    // (2) Option A: independent replay rejects R_fake and accepts the authentic execution frontier
    expect(verifyCertifiedExport(fakeExport, POLICY_FINAL_PREFIX, { ...baseEnv, replay }))
      .toMatchObject({ ok: false, code: 'export:unauthenticated_execution_root' })
    const realExportNoExecQc: CertifiedExport = {
      core,
      exportId: expId,
      payload: encodeLedgerCbor(payload),
      opening,
      claimBundle: makeBundle(execF, { kind: 'none' }),
    }
    const rOptionA = verifyCertifiedExport(realExportNoExecQc, POLICY_FINAL_PREFIX, { ...baseEnv, replay })
    if (!rOptionA.ok) throw new Error(`rOptionA failed: ${rOptionA.code}`)
    expect(rOptionA.computation).toBe('local-replay')
    // A final cut whose certificate Chronolog's verifier did not accept is refused
    expect(verifyCertifiedExport(realExportNoExecQc, POLICY_FINAL_PREFIX, { ...baseEnv, replay, finalCuts: new Map() }))
      .toMatchObject({ ok: false, code: 'export:invalid_claim_bundle' })
    // A checkpoint header binds the tables root to the source topic's state, or the opening is refused
    const withHeader = (tables: string): CertifiedExport => ({ ...realExportNoExecQc,
      opening: { ...opening, checkpointHeader: JSON.stringify({ state: { topics: [['ledger', 'h', { tables }]] } }) } })
    expect(verifyCertifiedExport(withHeader('cas:sha256-' + toHex(tablesRoot)), POLICY_FINAL_PREFIX, { ...baseEnv, replay }))
      .toMatchObject({ ok: true })
    expect(verifyCertifiedExport(withHeader('cas:sha256-' + '00'.repeat(32)), POLICY_FINAL_PREFIX, { ...baseEnv, replay }))
      .toMatchObject({ ok: false, code: 'export:bad_opening_chain' })
    // A proof of another entry does not open the record
    const otherProof = await proveProllyLookup(tablesCas, toHex(tablesRoot), utf8('objects/' + toHex(AGREEMENT_REF.objectId)))
    expect(verifyCertifiedExport({ ...realExportNoExecQc, opening: { stateProof: otherProof } }, POLICY_FINAL_PREFIX, { ...baseEnv, replay }))
      .toMatchObject({ ok: false, code: 'export:bad_prolly_proof' })
    // An absence proof opens nothing
    const absent = await proveProllyLookup(tablesCas, toHex(tablesRoot), utf8('objects/' + '11'.repeat(32)))
    expect(absent.kind).toBe('absence')
    expect(verifyCertifiedExport({ ...realExportNoExecQc, opening: { stateProof: absent } }, POLICY_FINAL_PREFIX, { ...baseEnv, replay }))
      .toMatchObject({ ok: false, code: 'export:wrong_proof_kind' })
    // A record the verifier's own check refuses is not bound to the core (another core naming another
    // object fails earlier, at the claim bundle that commits to the core)
    expect(verifyCertifiedExport(realExportNoExecQc, POLICY_FINAL_PREFIX, { ...baseEnv, replay, checkRecord: () => false }))
      .toMatchObject({ ok: false, code: 'export:core_binding_mismatch' })
    // The oracle's GV-18 opening cases, rebuilt here: GV-10's tables plus one entry at
    // objects/<stateKey>, authenticated by local replay of the execution frontier over that tree.
    // Lean opens with the full tree's entries, the kernel with a prolly proof; the codes agree except
    // `absent`, where the kernel's proof says absence (export:wrong_proof_kind) and Lean's full-tree
    // opening has no proof kind (export:bad_prolly_proof, the kernel's code for an inclusion proof of
    // another key, asserted above).
    // The record is the same object on both sides except its exportId: the kernel's core names the
    // finality fixture's source log, the oracle's names its own log, so only the txId it was
    // created by is compared, not the tree root.
    expect(toHex(released.txId)).toBe(lean18.openingTxId)
    const openingCode = async (record: VersionedObject | null) => {
      const s = released.state.fork()
      if (record) s.objects.set(toHex(stateKey), record)
      const root = ledgerStateRoot(s)
      const ef = { ...execF, domainStateRoot: root }
      const proofCas = (s.backend as unknown as { cas: ContentAddressedStore }).cas
      const stateProof = await proveProllyLookup(proofCas, toHex(root), utf8('objects/' + toHex(stateKey)))
      const r = verifyCertifiedExport({ core, exportId: expId, payload: encodeLedgerCbor(payload), opening: { stateProof },
        claimBundle: makeBundle(ef, { kind: 'none' }) }, POLICY_FINAL_PREFIX,
      { ...baseEnv, replay: () => ({ executionFrontier: ef, computation: 'local-replay' as const, genesisRoot: fixed(32) }) })
      return r.ok ? 'accepted' : r.code
    }
    const openings = lean18.openings as Record<string, string>
    expect(await openingCode(exported)).toBe(openings.honest)
    expect(await openingCode({ ...exported, domainId: 'other' })).toBe(openings.domain)
    expect(await openingCode({ ...exported, objectId: fixed(41) })).toBe(openings.object)
    expect(await openingCode({ ...exported, datum: encodeLedgerCbor(toCbor({})) })).toBe(openings['no-export-id'])
    expect(openings).toEqual({ honest: 'accepted', domain: 'export:core_binding_mismatch', object: 'export:core_binding_mismatch',
      'no-export-id': 'export:core_binding_mismatch', absent: 'export:bad_prolly_proof' })
    expect(await openingCode(null)).toBe('export:wrong_proof_kind')
    const agreementCore = { ...realExportNoExecQc.core, stateKey: AGREEMENT_REF.objectId }
    expect(verifyCertifiedExport({ ...realExportNoExecQc, core: agreementCore, exportId: exportId(agreementCore),
      opening: { stateProof: otherProof } }, POLICY_FINAL_PREFIX, { ...baseEnv, replay }))
      .toMatchObject({ ok: false, code: 'export:invalid_claim_bundle' })
    expect(verifyCertifiedExport(realExportNoExecQc, POLICY_FINAL_PREFIX, baseEnv))
      .toMatchObject({ ok: false, code: 'export:unauthenticated_execution_root' })

    // (3) Option B: explicit ExecutionQC accepted under POLICY_COMMITTEE_ATTESTED, rejected under POLICY_FINAL_PREFIX
    const execDigest = executionAttestationPreimage({
      logId: inputF.logId,
      domainId: inputF.domainId,
      contractHash: CONTRACT_HASH,
      committeeConfigHash: cfgHash,
      executedThroughMs: T,
      executedInputFrontierHash: execF.inputFrontierHash,
      executionFrontierHash: executionFrontierHash(execF),
      domainStateRoot: execF.domainStateRoot,
    })
    const execQc = (bitmap: number, signers: number[]) => encodeLedgerCbor(toCbor({
      format: 'chronolog-settlement-qc/v1',
      qcKind: 'execution',
      committeeConfigHash: cfgHash,
      signerBitmap: new Uint8Array([bitmap]),
      signatures: signers.map(i => fixtureSign(keys[i]!, execDigest)),
    }))
    const withExecQc = (quorumCertCbor: Uint8Array): CertifiedExport => ({
      core,
      exportId: expId,
      payload: encodeLedgerCbor(payload),
      opening,
      claimBundle: makeBundle(execF, {
        kind: 'committee-exec-cert',
        executedThroughMs: T,
        quorumCertCbor,
      }),
    })
    expect(verifyCertifiedExport(withExecQc(execQc(0x03, [0, 1])), POLICY_FINAL_PREFIX, baseEnv))
      .toMatchObject({ ok: false, code: 'export:unauthenticated_execution_root' })
    const rOptionB = verifyCertifiedExport(withExecQc(execQc(0x03, [0, 1])), POLICY_COMMITTEE_ATTESTED, baseEnv)
    if (!rOptionB.ok) throw new Error(`rOptionB failed: ${rOptionB.code}`)
    expect(rOptionB.computation).toBe('committee-attested')
    // Weight 3 of 7 attests nothing
    expect(verifyCertifiedExport(withExecQc(execQc(0x0e, [1, 2, 3])), POLICY_COMMITTEE_ATTESTED, baseEnv))
      .toMatchObject({ ok: false, code: 'export:unauthenticated_execution_root' })
    // The QCs bind cuts: an execution cert (and its QC) over another executed cut attests nothing,
    // and an input without a contract has nothing for a commit QC to certify
    const otherCut = withExecQc(execQc(0x03, [0, 1]))
    const otherExecution = otherCut.claimBundle.artifacts.certifiedFrontier.execution!
    expect(verifyCertifiedExport({ ...otherCut, claimBundle: { ...otherCut.claimBundle, artifacts: { certifiedFrontier: {
      ...otherCut.claimBundle.artifacts.certifiedFrontier,
      execution: { ...otherExecution, executionCert: { kind: 'committee-exec-cert', executedThroughMs: T - 1n, quorumCertCbor: encodeLedgerCbor(toCbor({
        format: 'chronolog-settlement-qc/v1', qcKind: 'execution', committeeConfigHash: cfgHash, signerBitmap: new Uint8Array([0x03]),
        signatures: [0, 1].map(i => fixtureSign(keys[i]!, executionAttestationPreimage({ logId: inputF.logId, domainId: inputF.domainId,
          contractHash: CONTRACT_HASH, committeeConfigHash: cfgHash, executedThroughMs: T - 1n,
          executedInputFrontierHash: execF.inputFrontierHash, executionFrontierHash: executionFrontierHash(execF), domainStateRoot: execF.domainStateRoot }))),
      })) } },
    } } } }, POLICY_COMMITTEE_ATTESTED, baseEnv)).toMatchObject({ ok: false, code: 'export:unauthenticated_execution_root' })
    const uncut = { ...inputF, contractHash: null }
    expect(verifyInputQC(uncut, commitQcCbor, committee, fixtureVerify)).toEqual({ ok: false, code: 'qc:context_mismatch' })
    expect(verifyInputQC(inputF, commitQcCbor, committee, fixtureVerify)).toMatchObject({ ok: true })

    // Local freshness compares final cuts: the observed cut may lead the claim's (T) by at most
    // maxCutLagMs; a local halt refuses outright
    const localEnv = (observedThroughMs: bigint, localHalt: LocalObservations['localHalt'] = null) => ({
      ...baseEnv, replay, closedEnvironment: false as const,
      policyContext: { expectedSubject: policyCtx.expectedSubject, trustAnchors: policyCtx.trustAnchors, verifierClockMs: 400n, maxDependencyDepth: 8 },
      observations: {
        availabilityFacts: new Set([{ kind: 'history-complete' as const, verifiedCasClosure: true as const }]), availabilityDiagnostic: { kind: 'complete' as const }, localHalt,
        freshness: { freshnessSource: 'observed-frontier-sync' as const, verifiedAtClockMs: 400n, frontierObservedAtMs: 390n,
          observedFrontierHash: fixed(60), observedThroughMs },
      },
    })
    const fresh: AcceptancePolicy = { kind: 'requireFreshWithin', maxAgeMs: 50n, maxCutLagMs: 100n }
    expect(verifyCertifiedExport(realExportNoExecQc, fresh, localEnv(T + 100n))).toMatchObject({ ok: true, computation: 'local-replay' })
    expect(verifyCertifiedExport(realExportNoExecQc, fresh, localEnv(T + 101n))).toMatchObject({ ok: false, code: 'export:policy_rejected' })
    const claimWith = (env: ReturnType<typeof localEnv>, admit: AcceptancePolicy) => {
      const r = verifyCertifiedExport(realExportNoExecQc, admit, env)
      if (!r.ok) throw new Error(r.code)
      return r.claim as VerifiedClaim
    }
    const local401 = localEnv(T + 101n)
    expect(evaluateLocalAcceptancePolicy(fresh, claimWith(local401, { kind: 'allOf', policies: [] }), local401.policyContext))
      .toMatchObject({ status: 'pending', unmetObligations: [{ code: 'CUT_LAG_EXCEEDED' }] })
    const halted = localEnv(T + 100n, { reason: 'equivocation', detectedAtMs: 350n })
    expect(verifyCertifiedExport(realExportNoExecQc, fresh, halted)).toMatchObject({ ok: false, code: 'export:policy_rejected' })
    expect(evaluateLocalAcceptancePolicy(fresh, claimWith(halted, { kind: 'requireOrdering', allowHalted: true }), halted.policyContext))
      .toMatchObject({ status: 'rejected', unmetObligations: [{ code: 'ORDERING_HALTED' }] })
  })
})

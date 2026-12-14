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
  domainStateRoot,
  ledgerTopicDigest,
  exportId,
  exportPayloadDigest,
  verifySettlementQC,
  verifyCertifiedExport,
  POLICY_FINAL_PREFIX,
  POLICY_COMMITTEE_ATTESTED,
  StateTable,
  bytes,
  array,
  toCbor,
  type ObjectRef,
  type OwnershipGuard,
  type CommitteeConfig,
  type SettlementQC,
  type CertifiedExport,
  type DomainHeader,
  type ClaimBundle,
  type ClosedPolicyContext,
  type ClosedVerifiedClaim,
  type DependencySlot,
  type ExecutionFrontier,
  type SettlementBatchInput,
  type CommittedAuthorityLink,
  type VersionedObject,
} from '@chronolog-ledger/core'
import { checkProgram, staticMaxSteps } from '@chronolog-ledger/crl-ref'
import { escrow_v1 } from '@chronolog-ledger/ledger-program'
import {
  executeTransition,
  ledgerTables,
  ledgerTopicState,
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
function accepted(r: TransitionResult): LedgerState {
  if (!r.ok) throw new Error(r.code)
  return r.state
}

// Authored order (GV-03) is Chronolog's: a page log orders its facts and the ledger consumes that
// order. GV-04, GV-05 (settled batches), GV-14, GV-15 (CAS interruption and resume of a batch fold),
// GV-16 (collaborative domain) and GV-17 (ledger checkpoint) tested removed shapes; Chronolog's own
// suites cover ordering, CAS and checkpoints. The oracle still prints them; nothing here reads them.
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

  it('GV-06: A key withdrawn at the configured authority height refuses its signer; the binding\'s revocation does too', () => {
    const lean = leanVectors.get('GV-06')!
    const first = executeTransition(makeGenesis(makeAgreement()), makeTransfer(false, 1n), batchContext())
    expect([outcome(first)]).toEqual(lean.first)
    // The oracle's attempt: spend Alice's successor (version 1, 30 USD) to Bob, pinned to authority height 2
    const body = structuredClone(makeTransfer(false, 2n).body)
    body.consumedInputs = [{ ...ALICE_REF, version: 1n }]
    body.proposedOutputs = [{ ...body.proposedOutputs[0]!, resources: [{ resourceId: USD, fungibleAmount: 30n }] }]
    const attempt = signIntent(body)
    const at2 = (authority: BatchContext['authority']) =>
      executeTransition(accepted(first), attempt, batchContext({ height: 2n, effectiveTimeMs: 300n, factId: fixed(17), authority }))
    const withdrawn = at2(makeAuthority(2n, false))
    expect([outcome(withdrawn)]).toEqual(lean.second)
    expect(withdrawn).toMatchObject({ ok: false, stage: 2 })
    // Nearest neighbours: the key present is accepted, the same key revoked by the binding is refused
    expect(outcome(at2(makeAuthority(2n, true)))).toBe('accepted')
    expect(at2({ ...makeAuthority(2n, true), revokedPrincipals: new Set([toHex(ALICE)]) })).toMatchObject({ ok: false, code: 'auth:revoked', stage: 2 })
    expect(outcome(at2(makeAuthority(1n, true)))).toBe('auth:authority_height_mismatch')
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
    const roots1 = ledgerTopicState(r1.state)
    expect(toHex(roots1[0]!)).toBe(lean7.objectsRoot)
    expect(toHex(roots1[1]!)).toBe(lean7.consumedRoot)

    const r2 = executeTransition(r1.state, tx, { ...ctx, height: 2n, factId: fixed(17) })
    expect(r2.ok).toBe(false)
    if (r2.ok) throw new Error('expected rejected')
    expect(r2.code).toBe(lean8.code)
    expect(r2.state).toBe(r1.state)
    const roots2 = ledgerTopicState(r2.state)
    expect(toHex(roots2[0]!)).toBe(lean8.objectsRoot)
    expect(toHex(roots2[1]!)).toBe(lean8.consumedRoot)
  })

  it('GV-09, GV-10, GV-11, GV-12, GV-13: Escrow Init, Release, Two-Escrows-One-Payout, Locked Payout & Deadline Boundaries', () => {
    const a = makeAgreement(500n)
    const baseCtx = batchContext({ agreements: [a] })
    const next = { ...baseCtx, height: 2n, effectiveTimeMs: 300n, factId: fixed(17) }
    const toBob: OwnershipGuard = { kind: 'ownedByPrincipal', principalId: BOB }
    const release = { kind: 'Release', agreementSignedByBoth: false } as const

    // GV-09: Init
    const initTx = makeFund(a)
    const funded = executeTransition(makeGenesis(a), initTx, baseCtx)
    expect(outcome(funded)).toBe(leanVectors.get('GV-09')!.code)
    if (!funded.ok) throw new Error(funded.code)
    const out0 = materializeOutputs(initTx.body)[0]!
    const escrowRef: ObjectRef = { objectId: out0.objectId, version: out0.version }

    // GV-10: Authorized Release at t = 300 < 500, with its payout effect intention
    const released = executeTransition(funded.state, makeSpend(escrowRef, release, toBob), next)
    expect(outcome(released)).toBe(leanVectors.get('GV-10')!.code)
    if (!released.ok) throw new Error(released.code)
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

    // GV-12: Locked beneficiary output -> REJECTED
    for (const badGuard of [
      { kind: 'ownedByPredicate', predicateRef: ['cas', fixed(7)] as const, paramsDigest: fixed(8), checkOnInit: false } as OwnershipGuard,
      SHARED_ESCROW,
      { kind: 'immutable' } as OwnershipGuard,
    ]) {
      const lockedRes = executeTransition(funded.state, makeSpend(escrowRef, release, badGuard), next)
      expect(outcome(lockedRes)).toBe(leanVectors.get('GV-12')!.code)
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
      expect([c.time, outcome(rRel), outcome(rRef)]).toEqual([c.time, c.release.code, c.refund.code])
    }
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
    const released = executeTransition(funded, relTx, batchContext({ agreements: [a], height: 2n, effectiveTimeMs: 300n, factId: fixed(17) }))
    if (!released.ok) throw new Error(released.code)

    const auth1: CommittedAuthorityLink = { authorityHeight: 1n, authorityStatementHash: fixed(14), authorityRoot: fixed(15) }
    const payload = toCbor({ agreementDigest: a.agreementDigest, beneficiary: BOB })
    const stateKey = fixed(40)
    const core = {
      format: 'chronolog-certified-export/v1' as const,
      sourceLogId: LOG_ID,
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
    const lts = ledgerTopicState(state)
    const topicTable = new StateTable('domain/topics/v1').set(utf8('ledger'), encodeLedgerCbor(bytes(ledgerTopicDigest(lts))))
    const domainHeader: DomainHeader = {
      logId: LOG_ID, domainId: 'escrow', paramsRoot: null, topicsRoot: topicTable.root, prefixBindingsRoot: null,
      headsRoot: null, sealsRoot: null, requestRoot: null, receiptsRoot: null,
    }
    const inputF: SettlementBatchInput = {
      kind: 'settlement-batch', logId: LOG_ID, domainId: 'escrow', orderingMode: 'settled-sequence', contractHash: CONTRACT_HASH,
      epoch: 1n, height: 2n, statementHash: fixed(23), predecessorHash: fixed(22), inputCommitment: fixed(0),
      factCount: 1n, effectiveTimeMs: 300n, throughMs: null, authorityLink: auth1, dependencies: {}, closedEnvironment: true,
    }
    const execF: ExecutionFrontier = {
      inputFrontierHash: inputFrontierHash(inputF), domainStateRoot: domainStateRoot(domainHeader), statementFuelUsed: released.fuelUsed,
    }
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
        faultModel: { kind: 'bft-qc', committeeConfigHash: committeeConfigHash(committee), quorumWeight: 5n, totalWeight: 7n },
      },
    }

    const makeBundle = (ef: ExecutionFrontier, execCert: ClaimBundle['artifacts']['certifiedFrontier']['execution'] extends infer E ? E extends { executionCert: infer C } ? C : never : never): ClaimBundle => ({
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
      topicProof: topicTable.prove(utf8('ledger')),
      stateProof: ledgerTables(state).objects.prove(stateKey),
    }
    const replay = () => ({ executionFrontier: execF, computation: 'local-replay' as const, genesisRoot: fixed(32) })

    // (1) Forged / unauthenticated execution root R_fake without replay or ExecutionQC
    const fakeHeader: DomainHeader = { ...domainHeader, paramsRoot: fixed(250) }
    const fakeExecF = { ...execF, domainStateRoot: domainStateRoot(fakeHeader) }
    const fakeExport: CertifiedExport = {
      core,
      exportId: expId,
      payload: encodeLedgerCbor(payload),
      opening: { ...opening, domainHeader: fakeHeader },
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
    expect(verifyCertifiedExport(realExportNoExecQc, POLICY_FINAL_PREFIX, baseEnv))
      .toMatchObject({ ok: false, code: 'export:unauthenticated_execution_root' })

    // (3) Option B: explicit ExecutionQC accepted under POLICY_COMMITTEE_ATTESTED, rejected under POLICY_FINAL_PREFIX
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
        atInputHeight: inputF.height,
        signedAtHeight: inputF.height,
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
  })
})

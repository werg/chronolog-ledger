import { afterEach, describe, expect, it } from 'vitest'
import { createHash } from 'node:crypto'
import {
  array, bytes, certificateRefBytes, committeeConfigHash, decodeLedgerCbor, encodeIntentBody, encodeLedgerCbor, encodeSignedStatement,
  encodeVersionedObject, evaluateLocalAcceptancePolicy, executionAttestationPreimage, executionFrontierHash, exportId, exportPayloadDigest,
  inputFrontierHash, POLICY_COMMITTEE_ATTESTED, POLICY_FINAL_PREFIX, principalId, settlementCommitPreimage, sha256, sigPayload, statementDigest,
  toCbor, toHex, planId, txId, utf8, verifyCertifiedExport, verifyFinalCuts, verifyInputQC, verifySettlementQC,
  type AcceptancePolicy, type CertifiedExport, type ClaimBundle, type ClosedPolicyContext, type ClosedVerifiedClaim, type CommitteeConfig,
  type DependencySlot, type ExecutionFrontier, type FinalCutInput, type IntentBody, type LocalObservations, type OwnershipGuard, type SettlementQC,
  type VerifiedClaim, type VersionedObject,
} from '@chronolog-ledger/core'
import { checkProgram, encodeProgram, staticMaxSteps } from '@chronolog-ledger/crl-ref'
import {
  buildIntent, checkedVault, escrow, ESCROW_AGREEMENT, ESCROW_REF, hold, HOLD_REF, motion, MOTION_REF, NOTES_REF, offer, OFFER_REF, office, OFFICE_REF, order, ORDER_REF, person, PERSON_REF, posts,
  signIntent, treasury, TREASURY_REF, vault, VAULT_REF, vesting, VESTING_REF, type IntentPlan, type NewOutput,
} from '@chronolog-ledger/kit'
import { owned } from '@chronolog-ledger/kit/testing'
import { executeTransition, ledgerStateRoot, materializeOutputs } from '@chronolog-ledger/ledger-program'
import { ContentAddressedStore, MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { hexToBytes, proveProllyLookup, readFinalityCertificate } from '@chronolog/peer-session'
import { certify, finalLog } from './finality-fixture.js'
import {
  alice, asLean, bob, dave, encode, fixed, fixtureSign, fixtureVerify, kernelRows, kernelStep, key, leanRequest, leanRows, LEDGER, named, oracle,
  reducerRows, Scenario, SIGNERS,
} from './ledger-fixtures.js'
import { escrowDeal, gate, lockAndRelease, world } from './ledger-scenarios.js'

const LOG_ID = LEDGER.logId
/** The settlement contract the oracle's GV-18 names. */
const CONTRACT_HASH = fixed(21)

/** A scenario's rows, the same in Lean, in the kernel with either evaluator and in the Node reducer, and as written. */
function decided(s: Scenario) {
  const rows = kernelRows(s), brief = rows.map(({ code, root }) => ({ code, root }))
  expect(named(s, rows.map(({ code }) => ({ code })))).toEqual(named(s, s.steps.map(x => ({ code: x.expected }))))
  expect(named(s, kernelRows(s, 'wasm'))).toEqual(named(s, rows))
  for (const predicates of ['reference', 'wasm'] as const) expect(named(s, reducerRows(s, predicates))).toEqual(named(s, brief))
  expect(named(s, leanRows([s])[0]!)).toEqual(named(s, rows.map(asLean)))
  return rows
}
interface LeanTx { cbor: string; txId: string; planId: string; sigPayload: string; requestKey: string | null; objectIds: string[]; versions: string[]; objects: string[] }
/** The kernel's bytes and ids of a transition body, compared with Lean's. */
function sameTx(body: IntentBody) {
  const cbor = encodeLedgerCbor(encodeIntentBody(body)), id = txId(body), outputs = materializeOutputs(body, id)
  const [lean] = oracle(['tx'], [cbor]) as [LeanTx]
  expect({ cbor: toHex(cbor), txId: toHex(id), planId: toHex(planId(body)), sigPayload: toHex(sigPayload(body.logId, body.domainId, id)), objectIds: outputs.map(o => toHex(o.objectId)),
    versions: outputs.map(o => o.version.toString()), objects: outputs.map(o => toHex(encodeLedgerCbor(encodeVersionedObject(o)))) })
    .toEqual({ cbor: lean.cbor, txId: lean.txId, planId: lean.planId, sigPayload: lean.sigPayload, objectIds: lean.objectIds, versions: lean.versions, objects: lean.objects })
  return { id, outputs }
}

/** GV-07: Alice's 100 to 70 for Bob and 30 for herself, under the object she had. */
const w = world()
const transfer: IntentPlan = { signers: [alice.principalId], inputs: [{ object: w.money }],
  outputs: [{ ownership: owned(bob), resources: [w.cash(70n)] }, { ownership: owned(alice), successorOf: w.money, resources: [w.cash(30n)] }] }

// Authored order (GV-03) is Chronolog's: a page log orders its facts and the ledger consumes that
// order. GV-04, GV-05 (settled batches), GV-14, GV-15 (CAS interruption and resume of a batch fold),
// GV-16 (collaborative domain) and GV-17 (ledger checkpoint) tested removed shapes; Chronolog's own
// suites cover ordering, CAS and checkpoints. IDs are never reused.
// These tests compute without a pause; vitest's worker answers its host only when the event loop turns
afterEach(() => new Promise<void>(done => { setImmediate(done) }))

describe('Golden conformance vectors (TS ↔ Lean 4 parity)', () => {
  it('SHA-256 matches Node crypto & Strict Ledger CBOR rejects floats/non-canonical encodings', () => {
    for (const msg of ['', 'abc', 'chronolog/principal/v1', 'a'.repeat(1000)]) {
      const b = new TextEncoder().encode(msg)
      expect(toHex(sha256(b))).toBe(createHash('sha256').update(b).digest('hex'))
    }
    expect(() => decodeLedgerCbor(new Uint8Array([0xfb, 0x3f, 0xf0, 0, 0, 0, 0, 0, 0]))).toThrow()
    expect(() => decodeLedgerCbor(new Uint8Array([0x9f, 0xff]))).toThrow()
    expect(() => decodeLedgerCbor(new Uint8Array([0x18, 0x05]))).toThrow()
    const bounds = checkProgram(escrow)
    expect(bounds.maxSteps).toBeGreaterThan(0n)
    expect(staticMaxSteps(escrow)).toBe(bounds.maxSteps)
  })

  it('GV-01: a principal is the hash of its public key', () => {
    for (const s of SIGNERS) expect(oracle(['principal', toHex(s.publicKey)])).toEqual([{ principalId: toHex(s.principalId) }])
    expect(alice.principalId).toEqual(sha256(Uint8Array.from([...utf8('chronolog/principal/v1'), ...alice.publicKey])))
  })

  it('GV-02: the body\'s canonical bytes, transaction id, signed payload and materialized outputs', () => {
    const body = buildIntent(LEDGER, { ...transfer, outputs: [...transfer.outputs!, { ownership: { kind: 'immutable' }, datum: encode({ outputOrdinal: 0 }) }] })
    const { outputs } = sameTx(body)
    expect(outputs.map(o => [o.version, toHex(o.objectId) === toHex(w.money.objectId)])).toEqual([[0n, false], [1n, true], [0n, false]])
  })

  it('GV-06: a key withdrawn at a later authority cut refuses its signer, and so does a revocation', () => {
    const s = new Scenario('GV-06', w.genesis), [, rest] = s.run('at the first cut', transfer) as [VersionedObject, VersionedObject]
    const spend: IntentPlan = { signers: [alice.principalId], inputs: [{ object: rest }], outputs: [{ ownership: owned(bob), resources: [w.cash(30n)] }] }
    const later = { edit: (b: IntentBody) => { b.authorityCutMs = 2n }, binding: { cut: 2n } }
    s.run('at a later cut without the key', spend, 'auth:unknown_principal@2', { ...later, keys: SIGNERS.slice(1).map(x => x.publicKey) })
    s.run('at a later cut that revoked her', spend, 'auth:revoked@2', { ...later, binding: { cut: 2n, revoked: [alice.principalId] } })
    s.run('naming the first cut', spend, 'auth:authority_cut_mismatch@2', { binding: { cut: 2n } })
    s.run('at a later cut with the key', spend, 'accepted', later)
    decided(s)
  })

  it('GV-07 & GV-08: a transfer, then another of the same input and the same one again', () => {
    const s = new Scenario('GV-07', w.genesis)
    sameTx(buildIntent(LEDGER, transfer))
    s.run('GV-07', transfer)
    s.run('GV-08 another transfer of the input', { ...transfer, outputs: [{ ownership: owned(bob), resources: [w.cash(100n)] }] }, 'object:already_consumed@3')
    s.run('GV-08 the same transfer', transfer, 'intent:duplicate_already_committed@1')
    const [first, other, again] = decided(s)
    expect([other!.root, again!.root]).toEqual([first!.root, first!.root])
  })

  it('GV-09 & GV-10: the escrow program and its agreement, a lock and a release', () => {
    expect(oracle(['escrow-ref'])).toEqual([{ ref: toHex(ESCROW_REF[1]), program: toHex(encodeProgram(escrow)), agreementType: toHex(ESCROW_AGREEMENT) }])
    // So are the other programs the Lean library proves something about
    for (const [name, ref, program] of [['vault', VAULT_REF, vault], ['vesting', VESTING_REF, vesting], ['treasury', TREASURY_REF, treasury], ['motion', MOTION_REF, motion],
      ['offer', OFFER_REF, offer], ['order', ORDER_REF, order], ['office', OFFICE_REF, office],
      ['hold', HOLD_REF, hold], ['person', PERSON_REF, person]] as const) {
      expect(oracle([name + '-ref']), name).toEqual([{ ref: toHex(ref[1]), program: toHex(encodeProgram(program)) }])
    }
    // And those of posts and checked vaults, which name others (CheckedProofs.lean)
    expect(oracle(['checked-refs', toHex(NOTES_REF[1])])).toEqual([{ posts: toHex(encodeProgram(posts)), checkedVault: toHex(encodeProgram(checkedVault)) }])
    const { s, lock, box, agreement, settle } = lockAndRelease()
    expect(oracle(['statement'], [encodeLedgerCbor(encodeSignedStatement(agreement))])).toEqual([{ digest: toHex(statementDigest(agreement.core)) }])
    expect(sameTx(buildIntent(LEDGER, lock)).outputs[0]!.objectId).toEqual(box.objectId)
    sameTx(buildIntent(LEDGER, settle(box, 'Release', alice)))
    const [locked, released] = decided(s)
    expect(locked!.effects).toEqual([])
    expect(released!.effects).toMatchObject([{ topic: 'ledger.consumed', payload: { objectId: toHex(box.objectId), version: '0', predicate: toHex(ESCROW_REF[1]),
      outputs: [{ owner: toHex(bob.principalId), resources: [{ resourceId: toHex(w.usd.resourceId), quantity: '100', units: [] }] }] } }])
  })

  it('GV-11, GV-12 & GV-13: two escrows and one payout, a payout nobody can spend, and the deadline', () => {
    const { deal, lock, settle } = escrowDeal({ deadlineMs: 500n }), s = new Scenario('GV-11', w.genesis)
    s.now = 200n
    const [one] = s.run('locked', lock) as [VersionedObject]
    // 45 minted and the 5 of `locked` make `more` another 100
    const [two] = s.run('a second one', { ...lock, inputs: [{ object: w.more }, { object: w.locked, redeemer: encode(1n) }], refs: [w.mint],
      deltas: [{ entry: w.cash(45n), direction: 'mint', capability: w.mint }] }) as [VersionedObject]
    s.now = 300n
    const to = (who: typeof bob, allocatedTo?: VersionedObject): NewOutput =>
      ({ ownership: owned(who), resources: [w.cash(100n)], ...(allocatedTo ? { allocatedTo } : {}) })
    const both = (...outputs: NewOutput[]): IntentPlan => ({ signers: [alice.principalId], inputs: [one, two].map(o => settle(o, 'Release', alice).inputs![0]!), outputs })
    const wrong = 'predicate:rejected(1008)@5'
    for (const [name, mine, theirs] of [['the payout to the first', one, undefined], ['the payout to the second', two, undefined], ['one each', one, two],
      ['one each, crossed', two, one], ['both to the first', one, one], ['both to the second', two, two], ['none', undefined, undefined]] as const)
      s.run('GV-11 one payout, allocated: ' + name, both(to(bob, mine), to(dave, theirs)), wrong)
    const paid = s.branch('a payout for each')
    paid.run('GV-11 two payouts', both(to(bob, one), to(bob, two)))
    const shared: OwnershipGuard = { kind: 'sharedByPredicate', domainId: LEDGER.domainId, predicateRef: ESCROW_REF, paramsDigest: ESCROW_AGREEMENT }
    for (const [name, ownership] of [['a predicate', { ...gate, checkOnInit: false }], ['a shared predicate', shared], ['nobody', { kind: 'immutable' }]] as const)
      s.run('GV-12 a payout owned by ' + name, settle(one, 'Release', alice, { ownership, datum: one.datum, ...(name === 'a shared predicate' ? { redeemer: lock.outputs![0]!.redeemer! } : {}) }), wrong)
    for (const [time, release, refund] of [[499n, null, 1007], [500n, 1005, null], [501n, 1005, null]] as const)
      for (const [how, code] of [['Release', release], ['Refund', refund]] as const) {
        const at = s.branch(`GV-13 ${how} at ${time}`)
        at.run('decided', settle(one, how, alice), code === null ? 'accepted' : `predicate:rejected(${code})@5`, { time })
        decided(at)
      }
    decided(s)
    decided(paid)
  })

  it('GV-18 & [4, 1, 1, 1] Weighted BFT QC: Rejects unrelated execution root & enforces weighted thresholds', async () => {
    const { s: scenario, deal, agreement } = lockAndRelease()
    const [lean18] = oracle(['export-check'], [leanRequest(scenario)]) as [{ code: string; actualRoot: string; txId: string; openings: Record<string, string> }]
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
    // What a transition's codec refuses first, for whoever holds a certificate that was never encoded
    const good = qcOf(0x03, [0, 1])
    expect(verifySettlementQC(signable, { ...good, format: 'chronolog-settlement-qc/v2' as never }, committee, ctx)).toEqual({ ok: false, code: 'qc:invalid_config' })
    expect(verifySettlementQC(signable, { ...good, signatures: [good.signatures[0]!, good.signatures[1]!.slice(1)] }, committee, ctx)).toEqual({ ok: false, code: 'qc:invalid_sig_length' })

    const leanQc = (oracle(['weighted-qc']) as [{ bitmaps: Record<string, { accepted: boolean }> }])[0]
    expect(leanQc.bitmaps['0e']!.accepted).toBe(false)
    expect(leanQc.bitmaps['01']!.accepted).toBe(false)
    expect(leanQc.bitmaps['03']!.accepted).toBe(true)
    expect(leanQc.bitmaps['13']!.accepted).toBe(false)

    // The bft-qc export verifier (evidence only): an objects-table export, as the oracle's GV-18
    // builds one, over the ledger tables the kernel produced for GV-09 and GV-10. The frontiers and
    // domain header are the evidence layer's own records; a page log's finality is Chronolog's.
    // (1) Forged execution root without replay or ExecutionQC -> export:unauthenticated_execution_root
    // (2) Independent replay -> accepted (local-replay); forged root still rejected
    // (3) ExecutionQC -> accepted under POLICY_COMMITTEE_ATTESTED, rejected under POLICY_FINAL_PREFIX
    const [lockStep, releaseStep] = scenario.steps
    const locked = kernelStep(scenario.start(), lockStep!).result
    if (!locked.ok) throw new Error(locked.code)
    const released = kernelStep(locked.state, releaseStep!).result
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
    const payload = toCbor({ agreementDigest: statementDigest(agreement.core), beneficiary: bob.principalId })
    const stateKey = fixed(40)
    const core = {
      format: 'chronolog-certified-export/v1' as const,
      sourceLogId: SRC,
      sourceDomainId: 'escrow',
      sourceTopic: 'ledger',
      sourceTable: 'objects' as const,
      stateKey,
      claimType: 'escrow-released',
      documentDigest: deal.documentDigest,
      documentRef: null,
      payloadDigest: exportPayloadDigest(payload),
      targetAudience: null,
      expiresAtMs: null,
      singleUse: true,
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
    expect(toHex(ledgerStateRoot(released.state))).toBe(lean18.actualRoot)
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
    const otherProof = await proveProllyLookup(tablesCas, toHex(tablesRoot), utf8('objects/' + toHex(w.note.objectId)))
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
    expect(toHex(released.txId)).toBe(lean18.txId)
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
    const openings = lean18.openings
    expect(await openingCode(exported)).toBe(openings.honest)
    expect(await openingCode({ ...exported, domainId: 'other' })).toBe(openings.domain)
    expect(await openingCode({ ...exported, objectId: fixed(41) })).toBe(openings.object)
    expect(await openingCode({ ...exported, datum: encodeLedgerCbor(toCbor({})) })).toBe(openings['no-export-id'])
    expect(openings).toEqual({ honest: 'accepted', domain: 'export:core_binding_mismatch', object: 'export:core_binding_mismatch',
      'no-export-id': 'export:core_binding_mismatch', absent: 'export:bad_prolly_proof' })
    expect(await openingCode(null)).toBe('export:wrong_proof_kind')
    const agreementCore = { ...realExportNoExecQc.core, stateKey: w.note.objectId }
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

import { describe, expect, it, vi } from 'vitest'
import {
  asRecord, compareBytes, decodeLedgerCbor, encodeLedgerCbor, equalBytes, evaluateLocalAcceptancePolicy,
  expectTag, FoldInterruptedError, inputFrontierHash, isVerifiedClaim, POLICY_FINAL_CHECKPOINT_TRUSTED,
  POLICY_COMMITTEE_ATTESTED, POLICY_FINAL_PREFIX, POLICY_COLLAB_CONVERGED, POLICY_DRAFT_LOCAL,
  domainDeclarationHash, finalityVerifierRef, notaryPolicy, verifyMLDSA65Sync, type AnchorPolicy, POLICY_PARANOID_REPLAY, POLICY_SETTLED_EFFECT, sha256, toCbor, toHex, utf8, verifyCertifiedExport,
  type DomainDeclaration, type IntentBody, type LocalPolicyContext, type VerifiedFact,
} from '@chronolog-ledger/core'
import { decodeEscrowDatum, programRef, UnitTy, type Program } from '@chronolog-ledger/crl-ref'
import {
  authorEdit, collaborativeDeclaration, DurableEffectStore, LedgerEffectDispatcher, ledgerDeclaration, ledgerFact,
  ledgerProgramSeal, LedgerWorkspaceSession, CRL_INTERPRETER_ENTRY, type EffectSnapshot,
} from '@chronolog-ledger/runtime'
import {
  alice, AnchorBoard, anchorAndSync, bob, carolEnvironment, cash, COLLAB_SLACK_MS, collabPolicy, committee, draftPurchase,
  escrowIntent, funded, key, ledgerOptions, logId, outputRef, owners, quorum, registry, release, runEscrowDemo,
  signCheckpoint, signedFact, sync, usd, workspaceWithAuthority,
} from './escrow-demo.js'

const context: LocalPolicyContext = {
  expectedSubject: { logId, domainId: 'escrow' }, maxDependencyDepth: 8, verifierClockMs: 400n,
  trustAnchors: { recognizedLogs: new Map(), qualifiedProofBackends: new Map() },
}
type Funding = ReturnType<typeof funded>
function settle({ workspace, cut }: Funding, facts: readonly VerifiedFact[], time = 300n) {
  return workspace.foldBatch(workspace.prepareBatch('escrow', facts, time, cut), quorum)
}
function pay(f: Funding, body = escrowIntent(f.agreement, f.escrow, release), time = 300n) {
  return settle(f, [signedFact(body, f.agreement)], time).outcomes[0]!
}

describe('Sharpest Minimal Core', () => {
  it.each(['Release', 'Refund'] as const)('settles %s, verifies both offline paths and restores once', async branch => {
    const run = await runEscrowDemo(branch)
    const { before, after, view, agreement, escrow, effect, restored } = run
    const beneficiary = branch === 'Release' ? bob : alice
    expect(before.documentDigest('collab')).toEqual(agreement.core.documentDigest)
    expect(after.documentDigest('collab')).not.toEqual(agreement.core.documentDigest)
    expect(after.domainStateRoot('collab')).not.toEqual(before.domainStateRoot('collab'))
    expect(after.executionFrontier('escrow')).toEqual(before.executionFrontier('escrow'))
    expect(after.domainStateRoot('escrow')).toEqual(before.domainStateRoot('escrow'))
    const locked = after.ledgerState('escrow').read(escrow, false)
    expect(decodeEscrowDatum(locked.datum).agreementDigest).toEqual(agreement.agreementDigest)
    const state = view.ledgerState('escrow')
    expect(() => state.read(escrow, true)).toThrow('object:already_consumed')
    expect([...state.objects.values()]).toMatchObject([{ ownership: { kind: 'ownedByPrincipal', principalId: beneficiary },
      capability: null, resources: [{ resourceId: usd, fungibleAmount: 100n }] }])
    expect(state.supply.get(toHex(usd))?.circulating).toBe(100n)
    expect(state.ledgerTopicState[6]).not.toBeNull()
    expect(effect.effectKind).toBe(branch === 'Release' ? 'escrow.released' : 'escrow.refunded')
    expect(effect.effectiveTimeMs).toBe(branch === 'Release' ? 300n : 500n)
    const fields = asRecord(decodeLedgerCbor(effect.payload))
    expect(expectTag(fields.agreementDigest, 'bytes').value).toEqual(agreement.agreementDigest)
    expect(expectTag(fields.beneficiary, 'bytes').value).toEqual(beneficiary)
    expect(restored.readView().outbox('escrow')).toEqual([effect])
    expect(restored.readView().executionFrontier('escrow')).toEqual(view.executionFrontier('escrow'))
    expect(run.delivered).toEqual([toHex(effect.effectId)])
    expect(run.optionA).toBe('local-replay')
    expect(run.optionB).toBe('committee-attested')
    const env = carolEnvironment(run.registryQC)
    expect(verifyCertifiedExport(run.replayExport, POLICY_FINAL_PREFIX, env)).toMatchObject({
      ok: false, code: 'export:unauthenticated_execution_root',
    })
    expect(verifyCertifiedExport(run.attestedExport, POLICY_FINAL_PREFIX, env).ok).toBe(false)
    expect(verifyCertifiedExport(run.forged, POLICY_COMMITTEE_ATTESTED, env)).toMatchObject({
      ok: false, code: 'export:unauthenticated_execution_root',
    })
    expect(verifyCertifiedExport(run.forged, POLICY_FINAL_PREFIX, carolEnvironment(run.registryQC, run.history)).ok).toBe(false)
    const tampered = structuredClone(run.attestedExport)
    tampered.opening.stateProof.valueBytes!.fill(0)
    expect(verifyCertifiedExport(tampered, POLICY_COMMITTEE_ATTESTED, env).ok).toBe(false)
  })

  it('EV-12 keeps branded evidence, subjects and policies independent across domains', () => {
    const { workspace, peer } = funded()
    const view = workspace.readView()
    expect(view).not.toHaveProperty('evidence')
    expect(peer.readView().evidenceForDomain('escrow')).toBeUndefined()
    expect(view.satisfiesDomain('unknown', POLICY_DRAFT_LOCAL).status).toBe('pending')
    expect(view.satisfiesDomain('collab', POLICY_COLLAB_CONVERGED).status).toBe('accepted')
    expect(view.satisfiesDomain('collab', POLICY_SETTLED_EFFECT).status).toBe('rejected')
    expect(view.satisfiesDomain('escrow', POLICY_SETTLED_EFFECT).status).toBe('accepted')
    expect(view.satisfiesDomain('escrow', POLICY_FINAL_PREFIX).status).toBe('accepted')
    expect(view.satisfiesDomain('collab', POLICY_DRAFT_LOCAL, context).status).toBe('rejected')
    const claim = view.evidenceForDomain('escrow')!
    expect(isVerifiedClaim(claim)).toBe(true)
    expect(claim.verifiedDependencies.get('authority')?.claim?.bundle.subject.domainId).toBe('authority')
    expect(view.evidenceForDomain('collab')!.verifiedOrdering.stability).toBe('prefix')
    claim.bundle.subject.authorityRoot.fill(0)
    expect(evaluateLocalAcceptancePolicy(POLICY_SETTLED_EFFECT, claim, context).status).toBe('accepted')
    expect(evaluateLocalAcceptancePolicy(POLICY_SETTLED_EFFECT, structuredClone(claim), context).status).toBe('rejected')
  })

  it('keeps local clocks out of portable claims and preserves sealed authority bindings', () => {
    const f = funded()
    const claims = [1n, 99999n].map(time => {
      const { workspace } = workspaceWithAuthority(quorum, true, () => time)
      workspace.addLedgerDomain(ledgerOptions(), f.workspace.exportHistory('escrow'))
      return workspace.readView().evidenceForDomain('escrow')!
    })
    expect(claims[0]!.localObservations.freshness).not.toEqual(claims[1]!.localObservations.freshness)
    expect(claims[0]!.bundleDigest).toEqual(claims[1]!.bundleDigest)
    const seal = ledgerProgramSeal(ledgerOptions())
    expect(() => f.workspace.advanceAuthority({ height: 2n, effectiveTimeMs: 200n,
      sealPrograms: [{ ...seal, programHash: sha256(utf8('replacement')) }] }, quorum)).toThrow('BINDING_ALREADY_SEALED')
    expect(f.workspace.authorityAt(2n)).toBeUndefined()
  })

  it('follows each domain only as the authority domain declares it, and fails closed otherwise', () => {
    // Declared: the collaborative domain under owner anchors and the escrow domain under its BFT committee.
    const f = funded()
    const declared = f.workspace.authorityAt(1n)!
    expect(declared.authorityHeight).toBe(1n)
    // A declaration is immutable once sealed; re-stating it unchanged is accepted.
    const collab = collaborativeDeclaration('collab', collabPolicy)
    expect(() => f.workspace.advanceAuthority({ height: 2n, effectiveTimeMs: 200n,
      declareDomains: [{ ...collab, finality: { kind: 'anchor-quorum', policy: notaryPolicy(toHex(key(9))) as AnchorPolicy } }] }, quorum))
      .toThrow('DECLARATION_ALREADY_SEALED')
    expect(f.workspace.authorityAt(2n)).toBeUndefined()
    expect(() => f.workspace.advanceAuthority({ height: 2n, effectiveTimeMs: 200n,
      declareDomains: [{ ...collab, lane: 'eventual' as never, domainId: 'other' }] }, quorum)).toThrow('DECLARATION_INVALID:lane')
    f.workspace.advanceAuthority({ height: 2n, effectiveTimeMs: 200n, declareDomains: [collab] }, quorum)

    const zkVerifier = { registry: 'proof' as const, name: 'test-zk', ref: sha256(utf8('zk verifier')), profile: 'test' }
    const replica = (declareDomains: DomainDeclaration[], registryEntries = [CRL_INTERPRETER_ENTRY, zkVerifier]) => {
      const workspace = new LedgerWorkspaceSession({ logId, authorityCommittee: committee, verifySignature: verifyMLDSA65Sync })
      workspace.advanceAuthority({ ...registry, sealPrograms: [ledgerProgramSeal(ledgerOptions())], registryEntries,
        declareDomains }, quorum)
      return workspace
    }
    // Undeclared domains are not followed.
    expect(() => replica([]).addCollaborativeDomain('collab')).toThrow('DOMAIN_UNDECLARED')
    expect(() => replica([]).addLedgerDomain(ledgerOptions())).toThrow('DOMAIN_UNDECLARED')
    // Anchors decide a time cut, so they cannot finalize a settled sequence, and batch verifiers need one.
    expect(() => replica([{ ...collab, lane: 'settled-sequence' }])).toThrow('DECLARATION_INVALID:lane')
    const escrow = ledgerDeclaration(ledgerOptions())
    expect(() => replica([{ ...escrow, lane: 'authored-order' }])).toThrow('DECLARATION_INVALID:lane')
    // The lane and the verifier must match what the replica is asked to run.
    expect(() => replica([escrow]).addCollaborativeDomain('escrow')).toThrow('LANE_MISMATCH')
    expect(() => replica([collaborativeDeclaration('escrow', collabPolicy)]).addLedgerDomain(ledgerOptions()))
      .toThrow('LANE_MISMATCH')
    const other = { ...committee, members: committee.members.slice(1) }
    expect(() => replica([{ ...escrow, finality: { kind: 'bft-qc', committee: other } }])
      .addLedgerDomain(ledgerOptions())).toThrow('DECLARATION_MISMATCH')
    // Interpreters are named through the log's registry; the name must resolve to the pinned CRL interpreter.
    expect(() => replica([escrow], [])).toThrow('DECLARATION_INVALID:unregistered')
    const otherCrl = { ...CRL_INTERPRETER_ENTRY, ref: sha256(utf8('other interpreter')) }
    expect(() => replica([escrow], [otherCrl]).addLedgerDomain(ledgerOptions())).toThrow('INTERPRETER_UNSUPPORTED')
    expect(() => f.workspace.advanceAuthority({ height: 3n, effectiveTimeMs: 300n, registryEntries: [otherCrl] }, quorum))
      .toThrow('REGISTRY_ENTRY_SEALED')
    // A verifier this replica does not implement (zk validity here) fails closed rather than trusting the domain.
    const zk: DomainDeclaration = { ...escrow, proofVerifiers: ['test-zk'],
      finality: { kind: 'zk-validity', proofVerifier: 'test-zk', relationId: sha256(utf8('r')) } }
    expect(() => replica([{ ...zk, proofVerifiers: [] }])).toThrow('DECLARATION_INVALID:proofVerifiers')
    expect(() => replica([zk]).addLedgerDomain(ledgerOptions())).toThrow('FINALITY_VERIFIER_UNSUPPORTED')
    // The declaration commits into the authority root, so a different verifier gives a different root.
    expect(replica([escrow]).authorityAt(1n)!.authorityRoot).not.toEqual(replica([zk]).authorityAt(1n)!.authorityRoot)
    expect(domainDeclarationHash(escrow)).not.toEqual(domainDeclarationHash(zk))
    expect(finalityVerifierRef(escrow.finality)).not.toEqual(finalityVerifierRef(zk.finality))
  })

  it('orders ties by fact ID alone, deduplicates edits and refuses late edits under owner anchors', () => {
    const board = new AnchorBoard()
    const { workspace, cut } = workspaceWithAuthority(quorum, true, undefined, board)
    const peer = workspaceWithAuthority(quorum, true, undefined, board).workspace
    const facts = [alice, bob, alice].map((p, i) => authorEdit(logId, 'collab', p, 110n, utf8(String(i))))
    board.anchor(facts, 200n)
    sync(workspace, cut, [...facts, facts[1]!])
    sync(peer, cut, [...facts].reverse())
    const view = workspace.readView()
    expect(workspace.finalThroughMs('collab')).toBe(190n)
    expect(view.domainStateRoot('collab')).toEqual(peer.readView().domainStateRoot('collab'))
    const ordered = facts.sort((a, b) => compareBytes(a.factId, b.factId))
    expect(view.document('collab')).toEqual(encodeLedgerCbor(toCbor(ordered.map(f => f.payload))))
    // Authored at 115 but first listed at 210, after both owners' windows closed: refused as late.
    const late = authorEdit(logId, 'collab', alice, 115n, utf8('late'))
    expect(anchorAndSync(workspace, cut, [late], 210n)).not.toBeNull()
    expect(workspace.editStatus('collab', late.factId)).toBe('refused')
    expect(workspace.readView().document('collab')).toEqual(view.document('collab'))
    // A peer handing over truncated chains would move the cut back; the replica refuses.
    const truncated = board.statements().filter(st => st.seq === 0)
    expect(() => sync(workspace, cut, [], truncated)).toThrow('FINAL_CUT_REGRESSION')
    expect(workspace.finalThroughMs('collab')).toBe(200n)
  })

  it('needs every owner the policy names; a forged or foreign anchor is rejected', () => {
    const board = new AnchorBoard()
    const { workspace, cut } = workspaceWithAuthority(quorum, true, undefined, board)
    const edit = authorEdit(logId, 'collab', bob, 120n, utf8('Bob alone'))
    board.anchor([edit], 140n, [owners[0]!])
    sync(workspace, cut, [edit])
    expect(workspace.editStatus('collab', edit.factId)).toBe('undecided')
    expect(workspace.finalThroughMs('collab')).toBe(119n)
    expect(workspace.readView().document('collab')).toEqual(encodeLedgerCbor(toCbor([])))
    const forged = board.statements().map(st => ({ ...st, atMs: st.atMs + 1 }))
    expect(() => sync(workspace, cut, [], forged)).toThrow('anchor:invalid')
    const outsider = new AnchorBoard()
    outsider.anchor([edit], 140n, [committee.members[0]!.pubKey])
    expect(() => sync(workspace, cut, [], outsider.statements())).toThrow('anchor:unknown_signer')
    board.anchor([edit], 141n, [owners[1]!])
    expect(sync(workspace, cut, [edit])).not.toBeNull()
    expect(workspace.editStatus('collab', edit.factId)).toBe('accepted')
  })

  it('runs the same domain under a notary policy, where the notary is just one signer', () => {
    const host = committee.members[0]!.pubKey
    const board = new AnchorBoard()
    const { workspace, cut } = workspaceWithAuthority(quorum, true, undefined, board, notaryPolicy(toHex(host), { slackMs: COLLAB_SLACK_MS }) as AnchorPolicy)
    const edit = authorEdit(logId, 'collab', alice, 120n, utf8('notarized'))
    board.anchor([edit], 140n)
    expect(() => sync(workspace, cut, [edit])).toThrow('anchor:unknown_signer')
    const hostBoard = new AnchorBoard()
    hostBoard.anchor([edit], 140n, [host])
    expect(sync(workspace, cut, [edit], hostBoard.statements())).not.toBeNull()
    expect(workspace.editStatus('collab', edit.factId)).toBe('accepted')
    expect(workspace.readView().evidenceForDomain('collab')?.verifiedOrdering.faultModel)
      .toMatchObject({ kind: 'anchor-quorum', quorumWeight: 1n, totalWeight: 1n })
    // A reader can demand more than one accepting signer, which a notary-final cut never meets.
    const atLeastTwo = { kind: 'requireOrdering', minAnchorQuorum: 2n } as const
    expect(workspace.readView().satisfiesDomain('collab', atLeastTwo)).toMatchObject({ status: 'rejected',
      unmetObligations: [{ code: 'FAULT_MODEL_MISMATCH' }] })
    expect(workspace.readView().satisfiesDomain('collab', { ...atLeastTwo, minAnchorQuorum: 1n }).status)
      .toBe('accepted')
  })

  it('authenticates immutable authority heights, revocation and stale links', () => {
    const f = funded()
    const { workspace, cut, agreement, escrow } = f
    const old = workspace.readView()
    const snapshot = workspace.authorityAt(1n)!
    snapshot.keys.get(toHex(alice))!.fill(0)
    const second = workspace.advanceAuthority({ height: 2n, effectiveTimeMs: 210n, revokePrincipals: [alice] }, quorum)
    expect(workspace.authorityAt(1n)!.revokedPrincipals?.has(toHex(alice))).toBe(false)
    expect(workspace.readView().executionFrontier('escrow')).toEqual(old.executionFrontier('escrow'))
    expect(() => workspace.advanceAuthority({ height: 2n, effectiveTimeMs: 211n }, quorum)).toThrow('AUTHORITY_CHAIN')
    const bad = { ...cut, authorityRoot: new Uint8Array(32) }
    expect(() => workspace.foldBatch(workspace.prepareBatch('escrow', [], 250n, bad), quorum)).toThrow('AUTHORITY_EXECUTION_ROOT')
    expect(() => settle(f, [], 1101n)).toThrow('STATEMENT_LINK_STALE')
    const body = escrowIntent(agreement, escrow, release)
    body.authorityHeight = 2n
    const batch = workspace.prepareBatch('escrow', [signedFact(body, agreement)], 300n, second)
    expect(workspace.foldBatch(batch, quorum).outcomes[0]?.code).toBe('auth:revoked')
    expect(() => settle(f, [], 301n)).toThrow('STATEMENT_AUTHORITY_REGRESSION')
    expect(old.satisfiesDomain('escrow', POLICY_FINAL_PREFIX).status).toBe('accepted')
  })
})

describe('linear transitions and atomic batches', () => {
  it('rejects altered agreement signatures and leaves the genesis object live', () => {
    const { workspace, agreement, cut } = draftPurchase()
    workspace.addLedgerDomain(ledgerOptions())
    agreement.sellerSig.fill(0)
    const init = escrowIntent(agreement, cash(0), { kind: 'Init' })
    const batch = workspace.prepareBatch('escrow', [signedFact(init, agreement)], 200n, cut)
    expect(workspace.foldBatch(batch, quorum).outcomes[0]?.code).toBe('escrow:agreement_unverified')
    expect(workspace.readView().ledgerState('escrow').read(cash(0), true)).toBeDefined()
  })

  it('rolls back conservation failures, locked or wrong payouts, unauthorized and mistimed spends', () => {
    const f = funded()
    const original = f.workspace.readView().domainStateRoot('escrow')
    const spend = () => escrowIntent(f.agreement, f.escrow, release)
    const invalid = spend()
    invalid.proposedOutputs[0]!.resources[0]!.fungibleAmount = 101n
    expect(pay(f, invalid).code).toBe('conservation:fungible_mismatch')
    const locked = spend()
    locked.proposedOutputs[0]!.ownership = { kind: 'ownedByPredicate', predicateRef: ['cas', sha256(bob)],
      paramsDigest: bob, checkOnInit: false }
    expect(pay(f, locked).code).toBe('escrow:encumbered_payout_rejected')
    const wrong = spend()
    wrong.proposedOutputs[0]!.ownership = { kind: 'ownedByPrincipal', principalId: alice }
    expect(pay(f, wrong).code).toBe('escrow:encumbered_payout_rejected')
    const unauthorized = spend()
    unauthorized.requiredSigners = [bob]
    expect(pay(f, unauthorized).code).toBe('escrow:release_unauthorized')
    expect(pay(f, escrowIntent(f.agreement, f.escrow, { kind: 'Refund' }), 499n).code)
      .toBe('escrow:refund_unauthorized_or_early')
    expect(pay(f, spend(), 500n).code).toBe('escrow:expired')
    expect(f.workspace.readView().domainStateRoot('escrow')).toEqual(original)
    expect(f.workspace.readView().outbox('escrow')).toHaveLength(0)
  })

  it('rejects two escrows sharing a payout even when a diversion balances the transaction', () => {
    const f = funded(ledgerOptions(2))
    const init = escrowIntent(f.agreement, cash(1), { kind: 'Init' })
    expect(pay(f, init).ok).toBe(true)
    const combined = escrowIntent(f.agreement, f.escrow, release)
    combined.consumedInputs.push(outputRef(init))
    combined.consumedInputs.sort((a, b) => compareBytes(a.objectId, b.objectId))
    combined.proposedOutputs.push({ ...combined.proposedOutputs[0]!,
      ownership: { kind: 'ownedByPrincipal', principalId: alice } })
    combined.redeemersByTarget.push({ ...combined.redeemersByTarget[0]!, target: { kind: 'input', index: 1 } })
    combined.declaredBounds.maxFuel = 40000n
    expect(pay(f, combined).code).toBe('escrow:restricted_shape_violation')
    expect(f.workspace.readView().ledgerState('escrow').objects.size).toBe(2)
  })

  it('preserves sequence, unique consumption and remaining fuel through a mid-batch interruption', () => {
    const f = funded(), clean = funded()
    const { workspace, agreement, escrow, cut } = f
    const spend = escrowIntent(agreement, escrow, release)
    const facts = [signedFact(spend, agreement, 299n), signedFact(spend, agreement, 1n)]
    const expected = settle(clean, facts)
    const batch = workspace.prepareBatch('escrow', facts, 300n, cut)
    const old = workspace.readView()
    workspace.cas('escrow').injectMissing(facts[1]!.factId)
    expect(() => workspace.foldBatch(batch, quorum)).toThrow(FoldInterruptedError)
    const cursor = workspace.interruptionCursor('escrow')!
    expect(cursor.batchOffset).toBe(1)
    expect(cursor.statementFuelUsed).toBe(expected.outcomes[0]!.fuelUsed)
    expect(cursor.remainingStatementFuel + cursor.statementFuelUsed).toBe(120000n)
    const interrupted = workspace.readView()
    expect(interrupted.executionFrontier('escrow')).toEqual(old.executionFrontier('escrow'))
    expect(interrupted.outbox('escrow')).toHaveLength(0)
    const cf = interrupted.certifiedFrontier('escrow')!
    expect(cf.inputFrontier).toMatchObject({ height: 2n })
    expect(cf.execution?.executedInputFrontier).toMatchObject({ height: 1n })
    expect(cf.execution?.tipAncestry?.toInputFrontierHash).toEqual(inputFrontierHash(cf.inputFrontier))
    expect(() => workspace.resumeBatch({ ...cursor, remainingStatementFuel: 120000n })).toThrow('BATCH_CURSOR_MISMATCH')
    workspace.cas('escrow').hydrate(facts[1]!.factId)
    const resumed = workspace.resumeBatch(cursor)
    expect(resumed).toEqual(expected)
    expect(resumed.outcomes[1]?.code).toBe('object:already_consumed')
    expect(workspace.readView().outbox('escrow')).toHaveLength(1)
    expect(workspace.replayFromGenesis('escrow').executionFrontier).toEqual(expected.executionFrontier)
  })

  it('does not reset a statement fuel budget for each fact', () => {
    const { workspace, cut } = workspaceWithAuthority()
    workspace.addLedgerDomain({ ...ledgerOptions(), perStatementMaxFuel: 1n })
    const facts = [1n, 2n].map(authorTime => ledgerFact({ authorTime, principalId: alice }))
    const result = workspace.foldBatch(workspace.prepareBatch('escrow', facts, 200n, cut), quorum)
    expect(result.executionFrontier.statementFuelUsed).toBe(0n)
    const body: IntentBody = { logId, domainId: 'escrow', authorityHeight: 1n, requiredSigners: [],
      consumedInputs: [], readOnlyRefs: [], proposedOutputs: [], resourceDeltas: [], commandId: null,
      redeemersByTarget: [], declaredBounds: { maxFuel: 0n, maxDatumBytes: 0, maxOutputs: 0,
        validFromHeight: null, validUntilHeight: null } }
    const signed = facts.map(f => ledgerFact({ ...f, intent: { body, signatures: [] } }))
    const next = workspace.foldBatch(workspace.prepareBatch('escrow', signed, 201n, cut), quorum)
    expect(next.executionFrontier.statementFuelUsed).toBe(1n)
    expect(next.outcomes[1]?.code).toBe('STATEMENT_GAS_LIMIT_EXCEEDED')
  })

  it('hydrates a missing arbitrary checked CRL program and resumes its exact invocation', () => {
    const { workspace, cut, agreement } = draftPurchase()
    workspace.addLedgerDomain(ledgerOptions())
    const program: Program = { version: 1, datumTy: UnitTy, redeemerTy: UnitTy, body: { tag: 'accept' } }
    const unit = encodeLedgerCbor(toCbor({ _unit: true }))
    const intent = escrowIntent(agreement, cash(0), { kind: 'Init' })
    intent.proposedOutputs[0]!.ownership = { kind: 'sharedByPredicate', predicateRef: programRef(program),
      domainId: 'escrow', paramsDigest: sha256(unit) }
    intent.proposedOutputs[0]!.datum = unit
    intent.redeemersByTarget[0]!.redeemer = unit
    const batch = workspace.prepareBatch('escrow', [signedFact(intent, agreement)], 200n, cut)
    expect(() => workspace.foldBatch(batch, quorum)).toThrow(FoldInterruptedError)
    workspace.hydrateProgram('escrow', program)
    expect(workspace.resumeBatch(workspace.interruptionCursor('escrow')!).outcomes[0]?.ok).toBe(true)
  })
})

describe('checkpoint, certification and delivery boundaries', () => {
  it('resumes a pruned v3 base at the next height with honest continuation evidence', async () => {
    const f = funded()
    const checkpoint = f.workspace.exportCheckpoint('escrow', signCheckpoint)
    expect(pay(f).ok).toBe(true)
    const batches = f.workspace.exportHistory('escrow').batches.slice(1)
    const { workspace } = workspaceWithAuthority()
    workspace.addLedgerDomain(ledgerOptions(), { pruned: true, checkpoint, batches }, 'owner')
    const view = workspace.readView()
    // One tail intent plus its bilateral signatures, two three-signer QCs, no Init replay.
    expect(workspace.verificationCounts('escrow')).toEqual({
      authorSignatureVerifications: 3, receiptOrCommitteeQcVerifications: 6,
      checkpointClaimVerifications: 1, authorityCutVerifications: 1,
    })
    expect(view.executionFrontier('escrow')).toEqual(f.workspace.readView().executionFrontier('escrow'))
    expect(view.evidenceForDomain('escrow')?.verifiedComputation).toMatchObject({
      kind: 'checkpoint-trusted', checkpointHeight: 1n, tailFactsReplayed: 1n,
    })
    expect(view.satisfiesDomain('escrow', POLICY_SETTLED_EFFECT).status).toBe('accepted')
    expect(view.satisfiesDomain('escrow', POLICY_FINAL_CHECKPOINT_TRUSTED).status).toBe('accepted')
    expect(view.satisfiesDomain('escrow', POLICY_FINAL_PREFIX).status).toBe('rejected')
    expect(view.satisfiesDomain('escrow', POLICY_PARANOID_REPLAY).status).toBe('rejected')
    expect(() => workspace.replayFromGenesis('escrow')).toThrow('HISTORY_UNAVAILABLE')
    const handler = vi.fn()
    const store = new DurableEffectStore()
    const strict = new LedgerEffectDispatcher(workspace, { domainId: 'escrow', handler, store, policy: POLICY_PARANOID_REPLAY })
    expect((await strict.poll()).dispatched).toEqual([])
    expect(handler).not.toHaveBeenCalled()
  })

  it('fails closed without a trusted base, including legacy, tampered and pruned genesis replay', () => {
    const { workspace } = funded()
    const checkpoint = workspace.exportCheckpoint('escrow', signCheckpoint)
    const reader = workspaceWithAuthority().workspace
    const history = { pruned: true, checkpoint, batches: [] }
    expect(() => reader.addLedgerDomain(ledgerOptions(), history, 'none')).toThrow('HISTORY_UNAVAILABLE')
    expect(() => reader.addLedgerDomain(ledgerOptions(), { pruned: true, batches: [] }, 'owner')).toThrow('HISTORY_UNAVAILABLE')
    const legacy = structuredClone(checkpoint)
    Object.assign(legacy.header, { format: 'chronolog-checkpoint/v1' })
    const corrupted = structuredClone(checkpoint)
    corrupted.snapshot.objects.clear()
    const unsigned = structuredClone(checkpoint)
    unsigned.signature.fill(0)
    for (const bad of [legacy, corrupted, unsigned]) {
      expect(() => reader.addLedgerDomain(ledgerOptions(), { ...history, checkpoint: bad }, 'owner')).toThrow('HISTORY_UNAVAILABLE')
      expect(reader.readView().evidenceForDomain('escrow')).toBeUndefined()
    }
  })

  it('rechecks commitments and committee signatures before replay', () => {
    const f = funded()
    const history = f.workspace.exportHistory('escrow')
    const reader = workspaceWithAuthority().workspace
    const altered = structuredClone(history)
    altered.batches[0]!.batch.orderedFacts[0]!.agreements![0]!.buyerSig.fill(0)
    expect(() => reader.addLedgerDomain(ledgerOptions(), altered)).toThrow('FACT_ID_MISMATCH')
    const qc = history.batches[0]!.commitQC
    qc[qc.length - 1] = qc[qc.length - 1]! ^ 1
    expect(() => reader.addLedgerDomain(ledgerOptions(), history)).toThrow()
    expect(reader.readView().evidenceForDomain('escrow')).toBeUndefined()
  })

  it('a weaker draft policy cannot bypass a sealed subject or program pin', async () => {
    for (const sealed of [false, true]) {
      const f = funded(ledgerOptions(), sealed)
      expect(pay(f).ok).toBe(true)
      expect(f.workspace.readView().satisfiesDomain('escrow', POLICY_DRAFT_LOCAL).status).toBe('accepted')
      const handler = vi.fn(), store = new DurableEffectStore()
      const dispatcher = new LedgerEffectDispatcher(f.workspace, {
        domainId: 'escrow', handler, store, policy: POLICY_DRAFT_LOCAL,
        expectedProgramHash: sealed ? sha256(utf8('other program')) : undefined,
      })
      expect((await dispatcher.poll()).verdict.status).toBe('rejected')
      expect(handler).not.toHaveBeenCalled()
      expect(store.snapshot()).toEqual([])
    }
  })

  it('halts on conflicting certified prefixes and suppresses further effects', async () => {
    const f = funded()
    const conflict = f.workspace.prepareBatch('escrow', [], 301n, f.cut)
    expect(pay(f).ok).toBe(true)
    const root = f.workspace.readView().domainStateRoot('escrow')
    expect(() => f.workspace.foldBatch(conflict, quorum)).toThrow('ORDERING_HALTED')
    const dispatcher = new LedgerEffectDispatcher(f.workspace, {
      domainId: 'escrow', handler: vi.fn(), store: new DurableEffectStore(), policy: POLICY_DRAFT_LOCAL,
    })
    expect((await dispatcher.poll()).dispatched).toEqual([])
    expect(f.workspace.readView().domainStateRoot('escrow')).toEqual(root)
    expect(() => settle(f, [])).toThrow('ORDERING_HALTED')
  })

  it('persists reservations before external calls and suppresses overlapping polls and restarts', async () => {
    const f = funded()
    const effect = pay(f).effects![0]!
    const root = f.workspace.readView().domainStateRoot('escrow')
    let disk: EffectSnapshot = []
    const store = new DurableEffectStore([], snapshot => { disk = snapshot })
    const handler = vi.fn(async (key: string) => {
      expect(key).toBe(toHex(effect.effectId))
      expect(disk[0]?.status).toBe('uncertain')
    })
    const dispatcher = new LedgerEffectDispatcher(f.workspace, { domainId: 'escrow', handler, store })
    await Promise.all([dispatcher.poll(), dispatcher.poll()])
    await dispatcher.poll()
    const restored = new DurableEffectStore(JSON.parse(JSON.stringify(disk)) as EffectSnapshot)
    expect(restored.receipt(effect.effectId)?.status).toBe('delivered')
    await new LedgerEffectDispatcher(f.workspace, { domainId: 'escrow', handler, store: restored }).poll()
    expect(handler).toHaveBeenCalledTimes(1)
    expect(equalBytes(root, f.workspace.readView().domainStateRoot('escrow'))).toBe(true)
  })

  it('never retries an uncertain sink outcome or starts delivery after a failed reservation write', async () => {
    const f = funded()
    const effect = pay(f).effects![0]!
    const handler = vi.fn(() => { throw new Error('lost acknowledgement') })
    const poll = (store: DurableEffectStore) =>
      new LedgerEffectDispatcher(f.workspace, { domainId: 'escrow', handler, store }).poll()
    await expect(poll(new DurableEffectStore([], () => { throw new Error('disk full') }))).rejects.toThrow('disk full')
    expect(handler).not.toHaveBeenCalled()
    const store = new DurableEffectStore()
    await expect(poll(store)).rejects.toThrow('lost acknowledgement')
    const restarted = new DurableEffectStore(store.snapshot())
    expect(restarted.receipt(effect.effectId)?.status).toBe('uncertain')
    await poll(restarted)
    expect(handler).toHaveBeenCalledTimes(1)
  })
})

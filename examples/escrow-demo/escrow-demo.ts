/** Run with pnpm exec tsx examples/escrow-demo/escrow-demo.ts */
import { pathToFileURL } from 'node:url'
import {
  agreementDigest, asRecord, bytesToU256, compareBytes, decodeLedgerCbor, decodeOutboxRecord,
  encodeEscrowDatum, encodeEscrowRedeemer, encodeLedgerCbor, equalBytes, expectTag, freshObjectId, nil,
  POLICY_BFT_COMMITTEE_ATTESTED, POLICY_BFT_PREFIX, principalId, resourceId, sha256, sigPayload, toCbor,
  mldsa65PublicKeyFromSeedSync, signMLDSA65Sync, toHex, txId, utf8, verifyCertifiedExport, verifyMLDSA65Sync, type BilateralAgreementCore, type Bytes32, type CertifiedExport,
  type CommitteeConfig, type EscrowRedeemer, type ExportEnvironment, type IntentBody, type ObjectRef,
  type ProposedObject, type SignedBilateralAgreement, type VerifiedAuthorityCut, type VerifiedFact,
  type VerifiedNotaryCut,
} from '@chronolog-ledger/core'
import { ESCROW_V1_REF } from '@chronolog-ledger/crl-ref'
import {
  authorEdit, DurableEffectStore, encodeQuorumCertificate, ledgerFact, ledgerProgramSeal, LedgerEffectDispatcher,
  LedgerWorkspaceSession, type LedgerHistory, type LedgerOptions, type QuorumSigner,
} from '@chronolog-ledger/runtime'

function ensure(condition: unknown, message: string): asserts condition {
  if (!condition) throw new Error(message)
}
const hash = (str: string) => sha256(utf8(str))
// Real ML-DSA-65 keys and signatures from Chronolog's wasm module. Seeds are fixed so that keys and
// principals are stable across runs. ML-DSA signing is hedged, so the demo signs each message once and
// reuses that signature, as a wallet resending one signed intent would; replicas then see the same facts.
const seeds = new Map<string, Uint8Array>()
const signed = new Map<string, Uint8Array>()
export const key = (n: number) => {
  const seed = new Uint8Array(32).fill(n)
  const publicKey = mldsa65PublicKeyFromSeedSync(seed)
  seeds.set(toHex(publicKey), seed)
  return publicKey
}
/** Signs as the demo principal holding `publicKey` (a key made by `key`). */
export function sign(publicKey: Uint8Array, message: Uint8Array) {
  const seed = seeds.get(toHex(publicKey))
  if (!seed) throw new Error('no demo seed for this key')
  const id = toHex(publicKey) + toHex(message)
  let signature = signed.get(id)
  if (!signature) signed.set(id, signature = signMLDSA65Sync(seed, message))
  return signature.slice()
}
const aliceKey = key(1), bobKey = key(2)
export const alice = principalId(aliceKey), bob = principalId(bobKey)
export const logId = hash('purchase workspace'), usd = resourceId(logId, 'escrow', alice, hash('TEST_USD'))
export const cash = (i: number): ObjectRef => ({ objectId: hash('cash ' + i), version: 0n })
export const committee: CommitteeConfig = {
  members: [11, 12, 13, 14].map(key).map(pubKey => ({ principalId: principalId(pubKey), pubKey, weight: 1n }))
    .sort((a, b) => compareBytes(a.principalId, b.principalId)),
}

const verifySignature = verifyMLDSA65Sync
export const quorum: QuorumSigner = (kind, message) => encodeQuorumCertificate(committee, kind, id => {
  const member = committee.members.slice(0, 3).find(m => equalBytes(m.principalId, id))
  return member && sign(member.pubKey, message)
})
export const signCheckpoint = (digest: Bytes32) => sign(aliceKey, digest)

export function ledgerOptions(coins = 1): LedgerOptions {
  return {
    committee, contractHash: hash('escrow settlement contract'), epoch: 1n, perStatementMaxFuel: 120000n,
    maxLinkLagMs: 1000n, checkpointOwner: alice,
    genesis: { logId, domainId: 'escrow', paramsRoot: hash('TEST_USD fixed genesis parameters'),
      resources: [{ resourceId: usd, originLogId: logId, originDomainId: 'escrow', issuerPrincipalId: alice,
        salt: hash('TEST_USD'), kind: 'fungible', displayDecimals: 0, supplyPolicy: 'fixed-genesis',
        maxSupply: null, policyPredicateRef: null, metadataDigest: hash('Test dollars') }],
      objects: Array.from({ length: coins }, (_, i) => ({
        ...cash(i), domainId: 'escrow', ownership: { kind: 'ownedByPrincipal', principalId: alice },
        resources: [{ resourceId: usd, fungibleAmount: 100n }], datum: encodeLedgerCbor(nil), capability: null,
        provenance: { originLogId: logId, originDomainId: 'escrow', createdTxId: hash('genesis') },
      })),
    },
  }
}

export const registry = { height: 1n, effectiveTimeMs: 100n, register: [aliceKey, bobKey] }
export function workspaceWithAuthority(certificate: Uint8Array | QuorumSigner = quorum, sealed = true, clock?: () => bigint) {
  const workspace = new LedgerWorkspaceSession({ logId, authorityCommittee: committee, verifySignature, clock })
  const sealPrograms = sealed ? [ledgerProgramSeal(ledgerOptions())] : []
  const cut = workspace.advanceAuthority({ ...registry, sealPrograms }, certificate)
  workspace.addCollaborativeDomain('collab')
  return { workspace, cut }
}

export function sync(workspace: LedgerWorkspaceSession, authorityCut: VerifiedAuthorityCut,
    orderedFacts: readonly VerifiedFact[], receiptWatermarkMs: bigint, authoredThroughMs: bigint | null = null) {
  const prior = workspace.readView().inputFrontier('collab')
  const predecessorHash = prior?.kind === 'notary-cut' ? prior.statementHash : null
  const statementHash = sha256(encodeLedgerCbor(toCbor([predecessorHash, receiptWatermarkMs,
    authoredThroughMs, orderedFacts.map(f => f.factId)])))
  const cut: VerifiedNotaryCut = { kind: 'notary-cut', domainId: 'collab', logId, notaryId: alice,
    authorityCut, dependencies: {}, orderedFacts, statementHash, predecessorHash, receiptWatermarkMs, authoredThroughMs }
  workspace.foldNotaryCut(cut)
}

export function draftPurchase(sealed = true) {
  const { workspace, cut } = workspaceWithAuthority(quorum, sealed)
  const peer = workspaceWithAuthority(quorum, sealed).workspace
  const a = authorEdit(logId, 'collab', alice, 120n, utf8('Purchase one desk for 100 TEST_USD.'))
  const b = authorEdit(logId, 'collab', bob, 120n, utf8('Delivery included.'))
  const aliceDraft = workspace.previewEdits('collab', [a], 130n, cut)
  const bobDraft = peer.previewEdits('collab', [b], 130n, cut)
  ensure(!equalBytes(aliceDraft, bobDraft), 'expected independent drafts')
  sync(workspace, cut, [a], 140n)
  sync(workspace, cut, [b], 150n)
  sync(peer, cut, [b], 140n)
  sync(peer, cut, [a], 150n)
  const original = workspace.readView()
  ensure(equalBytes(original.domainStateRoot('collab'), peer.readView().domainStateRoot('collab')), 'different roots')
  const documentDigest = original.documentDigest('collab')
  const core: BilateralAgreementCore = { documentDigest, documentRef: ['cas', documentDigest], buyer: alice,
    seller: bob, arbiter: null, targetLogId: logId, targetDomainId: 'escrow', authorityHeight: cut.authorityHeight,
    resourceId: usd, amount: 100n, deadlineMs: 500n }
  const digest = agreementDigest(core)
  const agreement: SignedBilateralAgreement = { core, agreementDigest: digest,
    buyerSig: sign(aliceKey, digest), sellerSig: sign(bobKey, digest) }
  return { workspace, peer, cut, agreement }
}

export function signedFact(body: IntentBody, agreement: SignedBilateralAgreement, authorTime = 110n) {
  const message = sigPayload(body.logId, body.domainId, txId(body))
  const signatures = body.requiredSigners.map(id => sign(equalBytes(id, alice) ? aliceKey : bobKey, message))
  return ledgerFact({ intent: { body, signatures }, authorTime, principalId: body.requiredSigners[0]!, agreements: [agreement] })
}

export function escrowIntent(agreement: SignedBilateralAgreement, input: ObjectRef, action: EscrowRedeemer): IntentBody {
  const { buyer, seller, arbiter, deadlineMs, resourceId, amount } = agreement.core
  const init = action.kind === 'Init'
  const output: ProposedObject = { identity: { kind: 'fresh' }, capability: null,
    ownership: init ? { kind: 'sharedByPredicate', domainId: 'escrow', predicateRef: ESCROW_V1_REF,
      paramsDigest: agreement.agreementDigest } :
      { kind: 'ownedByPrincipal', principalId: action.kind === 'Release' ? seller : buyer },
    resources: [{ resourceId, fungibleAmount: amount }],
    datum: encodeLedgerCbor(init ? encodeEscrowDatum({ buyer, seller, arbiter, resourceId, amount, deadlineMs,
      agreementDigest: agreement.agreementDigest }) : nil) }
  return { logId, domainId: 'escrow', authorityHeight: agreement.core.authorityHeight, requiredSigners: [alice],
    consumedInputs: [input], readOnlyRefs: [], proposedOutputs: [output], resourceDeltas: [], commandId: null,
    redeemersByTarget: [{ target: { kind: init ? 'output' : 'input', index: 0 },
      redeemer: encodeLedgerCbor(encodeEscrowRedeemer(action)), fuelLimit: 20000n }],
    declaredBounds: { maxFuel: 20000n, maxDatumBytes: 4096, maxOutputs: 32, validFromHeight: null, validUntilHeight: null } }
}
export const outputRef = (body: IntentBody): ObjectRef => ({ objectId: freshObjectId(txId(body), 0), version: 0n })
export const release = { kind: 'Release', agreementSignedByBoth: true } as const

export function funded(options = ledgerOptions(), sealed = true) {
  const draft = draftPurchase(sealed)
  const { workspace, cut, agreement } = draft
  workspace.addLedgerDomain(options)
  const init = escrowIntent(agreement, cash(0), { kind: 'Init' })
  const batch = workspace.prepareBatch('escrow', [signedFact(init, agreement)], 200n, cut)
  const result = workspace.foldBatch(batch, quorum)
  ensure(result.outcomes[0]?.ok, result.outcomes[0]?.code ?? 'funding failed')
  return { ...draft, escrow: outputRef(init), init }
}

/** Carol starts with independent genesis, authority and committee pins. No source-session handles cross over. */
export function carolEnvironment(registryQC: Uint8Array, history?: LedgerHistory): ExportEnvironment {
  const committedTimeMs = 500n
  const offlineReplica = () => workspaceWithAuthority(registryQC, true, () => committedTimeMs)
  const { workspace, cut } = offlineReplica()
  workspace.addLedgerDomain(ledgerOptions())
  const pins = workspace.ledgerBinding('escrow')
  return {
    ...pins, verifySignature, targetLogId: hash('Carol'), targetDomainId: 'audit', closedEnvironment: true,
    policyContext: { expectedSubject: { logId, domainId: 'escrow', contractHash: pins.contractHash,
      configHash: pins.configHash, programHash: pins.programHash },
      trustAnchors: { recognizedLogs: new Map([[toHex(logId), { logId, pinnedAuthorityRoot: cut.authorityRoot,
        pinnedCommitteeKeys: committee.members.map(m => m.pubKey) }]]), qualifiedProofBackends: new Map() },
      maxDependencyDepth: 8, committedHeight: 2n, committedTimeMs },
    verifiedDependencies: workspace.closedDependencies(cut.authorityHeight),
    ...(history && { replay: () => {
      const replica = offlineReplica().workspace
      replica.addLedgerDomain(ledgerOptions(), history)
      const view = replica.readView(), state = view.ledgerState('escrow')
      const executionFrontier = view.executionFrontier('escrow')
      const [effect] = view.outbox('escrow')
      if (!executionFrontier || !effect) return null
      const fields = asRecord(decodeLedgerCbor(effect.payload))
      const read = (field: string) => expectTag(fields[field], 'bytes').value
      const escrow = read('escrowObjectId')
      const marker = state.consumed.get(toHex(encodeLedgerCbor(toCbor([escrow, 0n]))))
      const paid = state.objects.get(toHex(freshObjectId(effect.txId, 0)))
      if (!marker || !equalBytes(marker.txId, effect.txId) || state.objects.has(toHex(escrow)) ||
          paid?.ownership.kind !== 'ownedByPrincipal' || paid.capability ||
          !equalBytes(paid.ownership.principalId, read('beneficiary')) || paid.resources.length !== 1 ||
          !equalBytes(paid.resources[0]!.resourceId, usd) || paid.resources[0]!.fungibleAmount !== bytesToU256(read('amount'))) return null
      return { executionFrontier, genesisRoot: pins.genesisRoot, computation: 'local-replay' as const }
    } }),
    checkRecord: (value, obj) => {
      const record = decodeOutboxRecord(value)
      const slot = obj.claimBundle.requiredDependencies[0]
      const link = obj.claimBundle.coverage.authorityLink
      return record.settledHeight === 2n && !!slot && slot.required && link.authorityHeight === cut.authorityHeight &&
        equalBytes(link.authorityStatementHash, cut.authorityStatementHash) && equalBytes(link.authorityRoot, cut.authorityRoot) &&
        equalBytes(slot.commitment, sha256(encodeLedgerCbor(toCbor(link))))
    },
  }
}

export function forgedRoot(obj: CertifiedExport, workspace: Pick<LedgerWorkspaceSession, 'readView'>): CertifiedExport {
  // Retain a perfectly valid outbox opening, but remove the payout from its parent state.
  const fake = workspace.readView().ledgerState('escrow')
  fake.objects.clear()
  const b = obj.claimBundle, cf = b.artifacts.certifiedFrontier
  const domainStateRoot = fake.domainStateRoot
  const execution = { ...b.execution!, domainStateRoot }
  return { ...obj, opening: fake.opening('outbox', obj.core.stateKey), claimBundle: { ...b, execution,
    subject: { ...b.subject, stateOrValueRef: { ...b.subject.stateOrValueRef, domainStateRoot } },
    artifacts: { ...b.artifacts, certifiedFrontier: { ...cf, execution: { ...cf.execution!, executionFrontier: execution } } },
  } }
}

export async function runEscrowDemo(branch: 'Release' | 'Refund' = 'Release') {
  const { workspace, cut, agreement, escrow } = funded()
  const before = workspace.readView()
  sync(workspace, cut, [authorEdit(logId, 'collab', bob, 105n, utf8('Please deliver on Friday.'))], 250n)
  const after = workspace.readView()
  ensure(!equalBytes(agreement.core.documentDigest, after.documentDigest('collab')), 'late edit lost')
  ensure(equalBytes(before.domainStateRoot('escrow'), after.domainStateRoot('escrow')) &&
    equalBytes(encodeLedgerCbor(toCbor(before.executionFrontier('escrow'))),
      encodeLedgerCbor(toCbor(after.executionFrontier('escrow')))), 'settled state changed')

  const spend = escrowIntent(agreement, escrow, branch === 'Release' ? release : { kind: 'Refund' })
  const time = branch === 'Release' ? 300n : agreement.core.deadlineMs
  const result = workspace.foldBatch(workspace.prepareBatch('escrow', [signedFact(spend, agreement)], time, cut), quorum)
  const effect = result.outcomes[0]?.effects?.[0]
  ensure(effect, result.outcomes[0]?.code ?? 'no payout')
  const view = workspace.readView()
  const delivered: string[] = []
  const handler = (id: string) => { delivered.push(id) }
  const store = new DurableEffectStore()
  await new LedgerEffectDispatcher(workspace, { domainId: 'escrow', handler, store }).poll()
  const checkpoint = workspace.exportCheckpoint('escrow', signCheckpoint)
  const authorityCert = view.certifiedFrontier('authority')!.inputCert
  ensure(authorityCert.kind === 'committee-quorum', 'missing authority QC')
  const registryQC = authorityCert.quorumCertCbor
  const restored = workspaceWithAuthority(registryQC).workspace
  restored.restoreCheckpoint(ledgerOptions(), checkpoint)
  const restarted = new DurableEffectStore(structuredClone(store.snapshot()))
  await new LedgerEffectDispatcher(restored, { domainId: 'escrow', handler, store: restarted }).poll()
  ensure(delivered.length === 1 && delivered[0] === toHex(effect.effectId), 'dispatch failure')

  const history = workspace.exportHistory('escrow')
  const replayExport = view.exportCertifiedOutbox('escrow', effect.effectId)
  const attestedExport = view.exportCertifiedOutbox('escrow', effect.effectId, { executionQC: quorum })
  const replayEnv = carolEnvironment(registryQC, history), committeeEnv = carolEnvironment(registryQC)
  const optionA = verifyCertifiedExport(replayExport, POLICY_BFT_PREFIX, replayEnv)
  const optionB = verifyCertifiedExport(attestedExport, POLICY_BFT_COMMITTEE_ATTESTED, committeeEnv)
  if (!optionA.ok) throw new Error(optionA.code)
  if (!optionB.ok) throw new Error(optionB.code)
  const forged = forgedRoot(attestedExport, workspace)
  ensure(!verifyCertifiedExport(forged, POLICY_BFT_PREFIX, replayEnv).ok &&
    !verifyCertifiedExport(forged, POLICY_BFT_COMMITTEE_ATTESTED, committeeEnv).ok, 'accepted forged root')
  return { before, after, agreement, escrow, view, restored, effect, delivered, registryQC, replayExport,
    attestedExport, forged, history, optionA: optionA.computation, optionB: optionB.computation }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  for (const branch of ['Release', 'Refund'] as const) {
    const run = await runEscrowDemo(branch)
    console.log(run.effect.effectKind, toHex(run.effect.effectId), run.optionA, run.optionB,
      'dispatches', run.delivered.length, 'forged root rejected')
  }
}

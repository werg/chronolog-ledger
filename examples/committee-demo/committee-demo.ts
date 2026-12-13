import { pathToFileURL } from 'node:url'
import {
  compareBytes, encodeLedgerCbor, equalBytes, POLICY_BFT_COMMITTEE_ATTESTED, POLICY_BFT_PREFIX,
  POLICY_FOREIGN_EXPORT, principalId, toCbor, utf8, type CertifiedExport, type CommitteeConfig,
  type SettlementQC, type SignatureVerifier,
} from '@chronolog-ledger/core'
import {
  authorEdit, decodeSettlementCborFrame, encodeSettlementCborFrame, ledgerProgramSeal, loadDefaultCrlInterpreter,
  Rejection, verifyCarolOffline, WeightedBftCommittee, type CommitteeGenesis, type CommitteeRuntime,
  type SettlementCborFrame,
} from '@chronolog-ledger/runtime'
import {
  bob, cash, committee as authorityCommittee, draftPurchase, escrowIntent, fixtureSign, forgedRoot,
  ledgerOptions, logId, outputRef, registry, release, signedFact, sync,
} from '../escrow-demo/escrow-demo.js'

function ensure(condition: unknown, message: string): asserts condition {
  if (!condition) throw new Error(message)
}

export const asymmetric = [4n, 1n, 1n, 1n] as const
export const equalWeights = (n: number) => Array<bigint>(n).fill(1n)

// As in the escrow demo, these are deterministic, ML-DSA-sized test doubles.
// The coordinator and Carol both default to the real verifier without injection.
export const verifyFixture: SignatureVerifier = (pk, msg, sig) => equalBytes(fixtureSign(pk, msg), sig)

export function roster(weights: readonly bigint[]): CommitteeConfig {
  const keys = weights.map((_, i) => new Uint8Array(1952).fill(i + 11))
    .map(pubKey => ({ pubKey, principalId: principalId(pubKey) }))
    .sort((a, b) => compareBytes(a.principalId, b.principalId))
  return { members: keys.map((k, i) => ({ ...k, weight: weights[i]! })) }
}

export function startCommittee(weights: readonly bigint[], wasmInterpreter?: CommitteeRuntime['wasmInterpreter']) {
  const draft = draftPurchase()
  const authority = draft.workspace.readView().certifiedFrontier('authority')!.inputCert
  ensure(authority.kind === 'committee-quorum', 'missing registry QC')
  const { checkpointOwner, ...options } = ledgerOptions()
  const ledger = { ...options, committee: roster(weights) }
  const pins: CommitteeGenesis = { ledger, authority: { committee: authorityCommittee,
    update: { ...registry, sealPrograms: [ledgerProgramSeal(ledger)] } } }
  const runtime = { verifySignature: verifyFixture, wasmInterpreter }
  const coordinator = new WeightedBftCommittee(pins, authority.quorumCertCbor, runtime)
  const init = escrowIntent(draft.agreement, cash(0), { kind: 'Init' })
  return { ...draft, pins, runtime, coordinator, init, authorityQC: authority.quorumCertCbor }
}

type Votes = Pick<ReturnType<WeightedBftCommittee['commitVotes']>, 'add' | 'preimage' | 'certificate'>
export function vote(votes: Votes, config: CommitteeConfig, indices: readonly number[]) {
  for (const index of indices) {
    const member = config.members[index]!
    votes.add(member.principalId, fixtureSign(member.pubKey, votes.preimage))
  }
}

function quorum(votes: Votes, config: CommitteeConfig) {
  const total = config.members.reduce((w, m) => w + m.weight, 0n)
  let weight = 0n
  const indices: number[] = []
  for (const [i, member] of config.members.entries()) {
    indices.push(i)
    weight += member.weight
    if (3n * weight > 2n * total) break
  }
  vote(votes, config, indices.reverse())
  return votes.certificate()
}

function expectRejection(action: () => unknown, code: string) {
  try { action() } catch (error) {
    if (error instanceof Rejection && error.code === code) return
    throw error
  }
  throw new Error('expected ' + code)
}

function transmit(frame: SettlementCborFrame, frames: Uint8Array[]) {
  const raw = encodeSettlementCborFrame(frame)
  const decoded = decodeSettlementCborFrame(raw)
  ensure(equalBytes(raw, encodeSettlementCborFrame(decoded)), 'CBOR roundtrip mismatch')
  frames.push(raw)
  return decoded
}

export function insufficientExecution(obj: CertifiedExport, qc: SettlementQC): CertifiedExport {
  // Retain genuine signatures, dropping the last member of the minimal quorum.
  const signerBitmap = qc.signerBitmap.slice()
  let i = signerBitmap.length * 8 - 1
  while (i >= 0 && !(signerBitmap[i >> 3]! & (1 << (i & 7)))) i--
  ensure(i >= 0, 'empty quorum')
  signerBitmap[i >> 3] = signerBitmap[i >> 3]! & ~(1 << (i & 7))
  const quorumCertCbor = encodeLedgerCbor(toCbor({ ...qc, signerBitmap, signatures: qc.signatures.slice(0, -1) }))
  const forged = structuredClone(obj)
  const cert = forged.claimBundle.artifacts.certifiedFrontier.execution!.executionCert
  ensure(cert.kind === 'committee-exec-cert', 'missing execution QC')
  Object.assign(cert, { quorumCertCbor })
  return forged
}

export async function optionalInterpreter() {
  try { return await loadDefaultCrlInterpreter() } catch (error) {
    if ((error as NodeJS.ErrnoException).code === 'ENOENT') return undefined
    throw error
  }
}

export function runCommitteeDemo(weights: readonly bigint[], wasmInterpreter?: CommitteeRuntime['wasmInterpreter'],
    successor?: CommitteeConfig) {
  const { coordinator, pins, runtime, workspace, cut, agreement, init } = startCommittee(weights, wasmInterpreter)
  const frames: Uint8Array[] = []
  const initial = pins.ledger.committee
  const funding = coordinator.propose([signedFact(init, agreement)], 200n, successor)
  const fundVotes = coordinator.commitVotes(funding)
  let fundingQC: SettlementQC
  if (weights.length === 4 && weights.every((w, i) => w === asymmetric[i])) {
    const minor = coordinator.commitVotes(funding)
    vote(minor, initial, [1, 2, 3])
    expectRejection(() => minor.certificate(), 'qc:insufficient_weight')
    vote(fundVotes, initial, [0])
    expectRejection(() => fundVotes.certificate(), 'qc:insufficient_weight')
    // Validator 3 sends an invalid vote. The remaining honest pair has weight 5.
    expectRejection(() => fundVotes.add(initial.members[3]!.principalId, new Uint8Array(3309)), 'qc:invalid_signature')
    vote(fundVotes, initial, [1])
    fundingQC = fundVotes.certificate()
  } else fundingQC = quorum(fundVotes, initial)
  const first = transmit({ kind: 'commit-qc', signable: fundVotes.signable, qc: fundingQC }, frames)
  ensure(first.kind === 'commit-qc', 'unexpected frame')
  let readiness: SettlementQC | undefined
  if (successor) {
    const ready = coordinator.readinessVotes(funding, first.qc)
    const frame = transmit({ kind: 'readiness-qc', signable: ready.signable, qc: quorum(ready, successor) }, frames)
    ensure(frame.kind === 'readiness-qc', 'unexpected frame')
    readiness = frame.qc
  }
  const witnesses = [coordinator.witness(funding)]
  const funded = coordinator.settle(funding, first.qc, readiness)
  ensure(funded.outcomes[0]?.ok, funded.outcomes[0]?.code ?? 'funding failed')
  // Mirror the same certified input in Alice's mixed collaborative/economic view.
  workspace.addLedgerDomain({ ...pins.ledger, wasmInterpreter })
  workspace.foldBatch(funding.batch, encodeLedgerCbor(toCbor(first.qc)), successor && readiness
    ? { successor, readinessQC: encodeLedgerCbor(toCbor(readiness)) } : undefined)
  const before = workspace.readView()
  sync(workspace, cut, [authorEdit(logId, 'collab', bob, 105n, utf8('Deliver on Friday.'))], 250n)
  const after = workspace.readView()
  ensure(equalBytes(before.documentDigest('collab'), agreement.core.documentDigest) &&
    !equalBytes(after.documentDigest('collab'), agreement.core.documentDigest) &&
    equalBytes(after.domainStateRoot('escrow'), funded.executionFrontier.domainStateRoot), 'late edit changed settlement')

  const spend = escrowIntent(agreement, outputRef(init), release)
  const payment = coordinator.propose([signedFact(spend, agreement)], 300n)
  const config = successor ?? initial
  const payVotes = coordinator.commitVotes(payment)
  const second = transmit({ kind: 'commit-qc', signable: payVotes.signable, qc: quorum(payVotes, config) }, frames)
  ensure(second.kind === 'commit-qc', 'unexpected frame')
  witnesses.push(coordinator.witness(payment))
  const paid = coordinator.settle(payment, second.qc)
  const effect = paid.outcomes[0]?.effects?.[0]
  ensure(effect?.effectKind === 'escrow.released', paid.outcomes[0]?.code ?? 'release failed')
  workspace.foldBatch(payment.batch, encodeLedgerCbor(toCbor(second.qc)))
  ensure(equalBytes(workspace.readView().domainStateRoot('escrow'), paid.executionFrontier.domainStateRoot),
    'mixed workspace diverged')

  const exec = coordinator.executionVotes()
  const attestation = transmit({ kind: 'execution-qc', signable: exec.signable, qc: quorum(exec, config) }, frames)
  ensure(attestation.kind === 'execution-qc', 'unexpected frame')
  function receive(qc?: SettlementQC) {
    const frame = transmit({ kind: 'certified-export',
      certifiedExport: coordinator.exportCertifiedOutbox(effect!.effectId, qc) }, frames)
    ensure(frame.kind === 'certified-export', 'unexpected frame')
    return frame.certifiedExport
  }
  const replayExport = receive(), attestedExport = receive(attestation.qc)
  const offline = { ...runtime, replayBatches: coordinator.history, witnesses }
  const light = { verifySignature: verifyFixture,
    pinnedSuccessors: successor ? [{ committee: successor, activationHeight: 2n }] : [] }
  const optionA = verifyCarolOffline(replayExport, POLICY_BFT_PREFIX, pins, offline)
  const optionB = verifyCarolOffline(attestedExport, POLICY_BFT_COMMITTEE_ATTESTED, pins, light)
  if (!optionA.ok) throw new Error(optionA.code)
  if (!optionB.ok) throw new Error(optionB.code)
  for (const policy of [POLICY_BFT_PREFIX, POLICY_FOREIGN_EXPORT]) {
    const denied = verifyCarolOffline(attestedExport, policy, pins, light)
    ensure(!denied.ok && denied.code === 'export:unauthenticated_execution_root', 'policy downgrade')
  }
  const forged = forgedRoot(replayExport, coordinator)
  const weak = insufficientExecution(attestedExport, attestation.qc)
  ensure(!verifyCarolOffline(forged, POLICY_BFT_PREFIX, pins, offline).ok &&
    !verifyCarolOffline(forgedRoot(attestedExport, coordinator), POLICY_BFT_COMMITTEE_ATTESTED, pins, light).ok &&
    !verifyCarolOffline(weak, POLICY_BFT_PREFIX, pins, offline).ok &&
    !verifyCarolOffline(weak, POLICY_BFT_COMMITTEE_ATTESTED, pins, light).ok, 'accepted forged evidence')

  const sizes = { validators: weights.length, commitQC: encodeLedgerCbor(toCbor(first.qc)).length,
    ...(readiness && { readinessQC: encodeLedgerCbor(toCbor(readiness)).length, readinessFrame: frames[1]!.length }),
    commitFrame: frames[0]!.length, executionQC: encodeLedgerCbor(toCbor(attestation.qc)).length,
    executionFrame: frames.at(-3)!.length, replayExportFrame: frames.at(-2)!.length,
    attestedExportFrame: frames.at(-1)!.length }
  return { coordinator, pins, before, after, agreement, init, funded, paid, effect, frames, sizes, witnesses,
    replayExport, attestedExport, weak, forged, offline, light, optionA: optionA.computation, optionB: optionB.computation }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const wasm = await optionalInterpreter()
  console.log('CBOR bytes, fixture signatures,', wasm ? 'WASM' : 'TypeScript reference')
  console.table([4, 7, 13].map(n => runCommitteeDemo(equalWeights(n), wasm).sizes))
  console.log('Weighted committee', runCommitteeDemo(asymmetric, wasm).sizes)
  const rollover = runCommitteeDemo(equalWeights(4), wasm, roster(equalWeights(7)))
  console.log('Rollover to epoch', rollover.paid.inputFrontier.epoch, rollover.optionA, rollover.optionB, rollover.sizes)
}

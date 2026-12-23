/**
 * A committee as the ledger domain's finality signers, with a weighted settlement QC as offline
 * evidence. Run with `pnpm exec tsx examples/committee-demo/committee-demo.ts`.
 *
 * Trust model. The purchase runs as in examples/escrow-demo: Alice and Bob each hold a replica of a
 * hostless page log, replicas sync peer to peer, Chronolog orders and folds, every write applies
 * provisionally at once. The difference is who makes the `ledger` domain final: a fixed committee
 * of members, each running their own replica, whose anchor statements decide the final cut under
 * `committeeFinality(roster)`: the same weights and the same more-than-two-thirds quorum as the QC (Chronolog's anchor finality; the documents domain and the
 * authority domain stay final by the owners' anchors). Nothing about the committee runs inside the
 * fold: no member orders, sequences or votes on facts.
 *
 * After the cut is final, members who folded the same final state sign one `ExecutionSignable` over
 * the final cut (its time and fact ids), Chronolog's checkpoint root of that fold and the ledger's
 * state digest (`ledgerStateRoot`); a weighted `SettlementQC` (more than two thirds of the weight)
 * collects their signatures. The QC is evidence for a reader outside the log: Carol checks it
 * offline with `verifySettlementQC`, re-deciding the cut from the anchor statements with
 * `decideAnchorFinality` and reading the settlement's effect, with the tree nodes that prove it, under
 * the ledger root the checkpoint and the QC name. It never feeds the fold or finality. For a ledger whose committee also agrees on
 * its order, see `consensus` in `packages/runtime/src/profiles.ts`.
 */
import { pathToFileURL } from 'node:url'
import {
  committeeOf, committeePolicy, decideAnchorFinality, decodeSettlementQC, encodeLedgerCbor, equalBytes, fromHex, toCbor, toHex, verifySettlementQC,
  type AnchorPolicy, type CommitteeConfig, type ExecutionSignable, type SettlementQC,
} from '@chronolog-ledger/core'
import {
  LEDGER_STATE_FORMAT, LedgerState, recordReads, witnessTables, type EffectIntention, type LedgerStateJson, type WitnessNode,
} from '@chronolog-ledger/ledger-program'
import {
  certifyState, checkpointStateRoot, cutHash, decodeCheckpointBundle, finalState, signAttestation,
  type AnchorStatement, type AttestationSignature, type CutFact,
} from '@chronolog-ledger/runtime'
import { draftAgreement, fund, identity, openPurchase, paidTo, settleEscrowed, SLACK_MS } from '../escrow-demo/escrow-demo.js'

function ensure(condition: unknown, message: string): asserts condition {
  if (!condition) throw new Error(message)
}

export const asymmetric = [4n, 1n, 1n, 1n] as const
export const equalWeights = (n: number) => Array<bigint>(n).fill(1n)

/** Members' page-log identities: fixed seeds 11, 12, ... (the keys they sign anchors and QCs with). */
export const memberIdentities = (n: number) => Array.from({ length: n }, (_, i) => identity(11 + i))

/** The committee as the QC verifier pins it: members sorted by principal id, `weights` in that order. */
export function roster(weights: readonly bigint[]): CommitteeConfig {
  const { members } = committeeOf(memberIdentities(weights.length))
  return { members: members.map((m, i) => ({ ...m, weight: weights[i]! })) }
}

/**
 * The ledger domain's finality: anchors of more than two thirds of the roster's weight. Chronolog
 * tolerates `floor((W - 1) / 3)` of equivocating weight, so a fact is refused only by a weight that
 * leaves no quorum for it even then.
 */
export function committeeFinality(committee: CommitteeConfig) {
  const total = committee.members.reduce((w, m) => w + m.weight, 0n)
  return committeePolicy(committee.members.map(m => ({ key: toHex(m.pubKey), weight: Number(m.weight) })), Number(2n * total / 3n) + 1,
    { slackMs: SLACK_MS, intervalMs: 0 }) as AnchorPolicy
}

/** What a reader pins before reading the evidence: the log, the domain, its anchor policy, the committee and the ledger binding. */
export interface CarolPins {
  readonly logId: string
  readonly domain: string
  readonly policy: AnchorPolicy
  readonly committee: CommitteeConfig
  /** The ledger binding's program hash (Chronolog's `BindRegister.programHash`): the contract the QC names. */
  readonly programHash: string
}

/** Everything a member hands Carol: anchors, the domain's facts (id, author time), the checkpoint and the QC. */
export interface ExecutionEvidence {
  readonly statements: readonly AnchorStatement[]
  readonly facts: readonly CutFact[]
  readonly checkpoint: Uint8Array
  readonly signable: ExecutionSignable
  readonly qc: Uint8Array
  /** Effects the reader asks about, and the ledger tree nodes that show them under the state's root. */
  readonly effectIds: readonly string[]
  readonly nodes: readonly WitnessNode[]
}

const encodedSignable = (s: ExecutionSignable) => toHex(encodeLedgerCbor(toCbor(s)))

/**
 * Carol, offline: re-decide the cut from the anchors under the pinned policy, check the checkpoint
 * is that cut's fold and the ledger state digest its ledger topic's, check the weighted QC over the
 * signable, and read the effects from the tree nodes under that state's root.
 */
export function verifyAttestedState(evidence: ExecutionEvidence, pins: CarolPins):
    { ok: true; signedWeight: bigint; totalWeight: bigint; throughMs: number; effects: EffectIntention[] } | { ok: false; code: string } {
  const s = evidence.signable
  if (!equalBytes(s.logId, fromHex(pins.logId)) || s.domainId !== pins.domain || toHex(s.contractHash) !== pins.programHash)
    return { ok: false, code: 'evidence:subject_mismatch' }
  const decided = decideAnchorFinality({ logId: pins.logId, domain: pins.domain, policy: pins.policy,
    statements: evidence.statements, facts: evidence.facts })
  if (!decided.ok) return { ok: false, code: decided.code }
  const throughMs = decided.value.finalThroughMs
  if (throughMs === null || BigInt(throughMs) !== s.executedThroughMs ||
      !equalBytes(cutHash(pins.logId, pins.domain, throughMs, decided.value.finalFacts), s.executedInputFrontierHash))
    return { ok: false, code: 'evidence:cut_mismatch' }
  let header
  try { ({ header } = decodeCheckpointBundle(evidence.checkpoint)) } catch { return { ok: false, code: 'evidence:checkpoint_invalid' } }
  if (header.logId !== pins.logId || header.domain !== pins.domain || header.throughMs !== throughMs ||
      toHex(s.executionFrontierHash) !== checkpointStateRoot(header)) return { ok: false, code: 'evidence:checkpoint_mismatch' }
  const ledger = header.state.topics.find(([topic]) => topic === 'ledger')
  if (!ledger || ledger[1] === null) return { ok: false, code: 'evidence:checkpoint_mismatch' }
  // A final ledger state is its tables root and nothing pending
  const { tables, pending } = ledger[2] as LedgerStateJson
  if (pending !== undefined || tables !== 'cas:sha256-' + toHex(s.domainStateRoot)) return { ok: false, code: 'evidence:state_mismatch' }
  let qc: SettlementQC
  try { qc = decodeSettlementQC(evidence.qc) } catch { return { ok: false, code: 'qc:malformed' } }
  const result = verifySettlementQC(s, qc, pins.committee, { logId: s.logId, domainId: pins.domain, contractHash: fromHex(pins.programHash),
    throughMs: s.executedThroughMs })
  if (!result.ok) return result
  const effects: EffectIntention[] = []
  try {
    const state = new LedgerState(s.logId, pins.domain, { format: LEDGER_STATE_FORMAT, tables }, witnessTables(evidence.nodes))
    for (const id of evidence.effectIds) {
      const effect = state.intentions.get(id)
      if (!effect) return { ok: false, code: 'evidence:effect_missing' }
      effects.push(effect)
    }
  } catch { return { ok: false, code: 'evidence:nodes_missing' } }
  return { ok: true, signedWeight: result.signedWeight, totalWeight: result.totalWeight, throughMs, effects }
}

export async function runCommitteeDemo(weights: readonly bigint[] = equalWeights(4)) {
  const members = memberIdentities(weights.length)
  const committee = roster(weights)
  const policy = committeeFinality(committee)
  const world = await openPurchase({ ledgerPolicy: policy, peers: members })
  const replicas = world.others
  const { agreement } = await draftAgreement(world)
  const funded = await fund(world, agreement)
  ensure(funded.result.outcome === 'accepted', funded.result.detail ?? 'funding refused')
  const paid = await settleEscrowed(world, agreement, funded.escrow, 'Release', 300)
  ensure(paid.outcome === 'accepted' && paid.effects.length === 1, paid.detail ?? 'release refused')
  const provisional = world.alice.status(paid.factId)

  // Finality: the members' anchors (and the owners' for the authority and document domains)
  await world.sync()
  await world.settle()
  for (const r of world.replicas) ensure(r.status(paid.factId) === 'final', 'payout not final')
  const binding = world.alice.session.bindings().find(b => b.domain === 'ledger' && b.topic === 'ledger')!
  const pins: CarolPins = { logId: world.genesis.logId, domain: 'ledger', policy, committee, programHash: binding.programHash }

  // Each member derives the signable from its own replica; members whose view matches sign it.
  const views = await Promise.all(replicas.map(r => finalState(r, committee, policy)))
  const proposal = views[0]
  ensure(proposal, 'no final view')
  const agreeing = new Set(views.flatMap((v, i) => v && encodedSignable(v.attestation) === encodedSignable(proposal.attestation) ? [i] : []))
  const total = committee.members.reduce((w, m) => w + m.weight, 0n)
  let weight = 0n
  const signatures: AttestationSignature[] = []
  for (const m of committee.members) {
    if (3n * weight > 2n * total) break
    const i = members.findIndex(id => equalBytes(id.publicKey, m.pubKey))
    if (!agreeing.has(i)) continue
    signatures.push(signAttestation(members[i]!, proposal.attestation))
    weight += m.weight
  }
  const qc = encodeLedgerCbor(toCbor(certifyState(committee, proposal.attestation, signatures).certificate))
  const evidence: ExecutionEvidence = { statements: replicas[0]!.session.anchorStatements('ledger'), facts: proposal.facts,
    checkpoint: proposal.checkpoint, signable: proposal.attestation, qc, effectIds: paid.effects,
    nodes: recordReads(proposal.state, state => paid.effects.forEach(id => state.intentions.get(id))) }
  const carol = verifyAttestedState(evidence, pins)
  if (!carol.ok) throw new Error(carol.code)
  ensure(paidTo(carol.effects[0]!.payload).join() === toHex(world.p.seller.principalId), 'payout missing from the attested state')
  const sizes = { members: weights.length, qc: qc.length, checkpoint: proposal.checkpoint.length,
    anchors: evidence.statements.length, signedWeight: carol.signedWeight, totalWeight: carol.totalWeight }
  return { world, members, committee, policy, pins, funded, paid, provisional, views, evidence, carol, sizes }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log('ML-DSA-65 committee signatures; QC evidence checked offline by Carol')
  for (const weights of [equalWeights(4), [...asymmetric]]) {
    const run = await runCommitteeDemo(weights)
    console.log('weights', weights.join(','), 'provisional:', run.provisional, 'then final at', run.carol.throughMs,
      'QC weight', `${run.carol.signedWeight}/${run.carol.totalWeight}`, run.sizes)
  }
  process.exit(0)
}

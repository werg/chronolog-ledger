/**
 * A committee that makes the ledger domain final and signs what it came to, for somebody outside the log.
 * Run with `pnpm exec tsx examples/committee-demo/committee-demo.ts`.
 *
 * Trust model. The purchase runs as in examples/escrow-demo: Alice and Bob each hold a replica of a
 * hostless page log, replicas sync peer to peer, Chronolog orders and folds, every write applies
 * provisionally at once. The difference is who makes the `ledger` domain final: a fixed committee
 * of members, each running their own replica, whose votes decide the final cut under
 * `committeeFinality(roster)`: the same weights and the same more-than-two-thirds quorum as their certificate (the
 * documents domain and the authority domain stay final by the owners' votes).
 *
 * After the cut is final, members who folded the same final state sign one attestation of it: the ledger, the
 * program in force, the cut's time and the state's root. Signatures of more than two thirds of the weight certify it.
 * That is evidence for a reader outside the log: Carol, who knows the members and nothing else, checks it offline
 * (`verifyCertified`), and reads that Bob was paid with the proof that this stands in the state the members signed. It never
 * feeds the fold or finality. Whoever believes no member runs the ledger's record (`replayRecord`). For a ledger
 * whose committee also agrees on its order, see `consensus` in `packages/runtime/src/profiles.ts`.
 */
import { pathToFileURL } from 'node:url'
import {
  Attestation, committeeConfigHash, committeeOf, equalBytes, fromHex, importedKey, Keys, principalId, statePath, toHex, verifyCertified, type CommitteeConfig, type LedgerImport,
} from '@chronolog-ledger/core'
import { certifyState, committeePolicy, finalState, importOf, signAttestation, type AttestationSignature } from '@chronolog-ledger/runtime'
import { check } from '@chronolog/state-tree'
import { draftAgreement, fund, identity, openPurchase, paidTo, payout, settleEscrowed, QUIET_MS } from '../escrow-demo/escrow-demo.js'

function ensure(condition: unknown, message: string): asserts condition {
  if (!condition) throw new Error(message)
}

export const asymmetric = [4n, 1n, 1n, 1n] as const
export const equalWeights = (n: number) => Array<bigint>(n).fill(1n)

/** Members' page-log identities: fixed seeds 11, 12, ... (the keys they vote and sign states with). */
export const memberIdentities = (n: number) => Array.from({ length: n }, (_, i) => identity(11 + i))

/** The committee as Carol knows it: members sorted by principal id, `weights` in that order. */
export function roster(weights: readonly bigint[]): CommitteeConfig {
  const { members } = committeeOf(memberIdentities(weights.length).map(m => ({ principalId: principalId(m.publicKey) })))
  return { members: members.map((m, i) => ({ ...m, weight: weights[i]! })) }
}

/**
 * The ledger domain's finality: votes of more than two thirds of the roster's weight. Chronolog
 * tolerates `floor((W - 1) / 3)` of equivocating weight, so an entry is refused only by a weight that
 * leaves no quorum for it even then.
 */
export function committeeFinality({ members }: CommitteeConfig) {
  const total = members.reduce((w, m) => w + m.weight, 0n)
  return committeePolicy(members.map(m => ({ key: toHex(m.principalId), weight: Number(m.weight) })), Number(2n * total / 3n) + 1, { quietMs: QUIET_MS, intervalMs: 0 })
}

/** What a reader knows before reading the evidence: the ledger, its members with their keys, and the program that runs it (Chronolog's `BindRegister.programHash`). */
export interface CarolPins {
  readonly logId: string
  readonly domain: string
  readonly committee: CommitteeConfig
  readonly keys: Keys
  readonly programHash: string
}

/** Carol, offline: whether enough of the members she knows signed that state of that ledger, and the row stands in it. */
export function verifyAttestedState({ row, proof, certified }: LedgerImport, pins: CarolPins): { ok: true; signedWeight: bigint; totalWeight: bigint; throughMs: number } | { ok: false; code: string } {
  const { attestation: a, committee } = certified
  if (!equalBytes(committeeConfigHash(committee), committeeConfigHash(pins.committee))) return { ok: false, code: 'evidence:other_committee' }
  const result = verifyCertified(certified, { logId: fromHex(pins.logId), domainId: pins.domain, contractHash: fromHex(pins.programHash), throughMs: a.executedThroughMs, verifySignature: pins.keys.verify })
  if (!result.ok) return result
  try {
    const shown = check(a.domainStateRoot, statePath(importedKey(row)), proof)
    if (row.kind !== 'state' || shown.found !== 'value' || !(shown.value instanceof Uint8Array) || !equalBytes(shown.value, row.value)) return { ok: false, code: 'evidence:row_missing' }
  } catch { return { ok: false, code: 'evidence:proof_invalid' } }
  return { ok: true, signedWeight: result.signedWeight, totalWeight: result.totalWeight, throughMs: Number(a.executedThroughMs) }
}

export async function runCommitteeDemo(weights: readonly bigint[] = equalWeights(4)) {
  const members = memberIdentities(weights.length)
  const committee = roster(weights)
  const world = await openPurchase({ ledgerPolicy: committeeFinality(committee), peers: members })
  const replicas = world.others
  const { agreement } = await draftAgreement(world)
  const funded = await fund(world, agreement)
  ensure(funded.result.outcome === 'accepted', funded.result.outcome)
  const paid = await settleEscrowed(world, funded.escrow, 'Release', 300)
  ensure(paid.outcome === 'accepted', paid.outcome)
  const provisional = world.alice.status(paid.factId)

  // Finality: the members' votes (and the owners' for the authority and document domains)
  await world.sync()
  await world.settle()
  for (const r of world.replicas) ensure(r.status(paid.factId) === 'final', 'payout not final')
  const pins: CarolPins = { logId: world.genesis.logId, domain: 'ledger', committee, keys: new Keys(members.map(m => m.publicKey)), programHash: world.alice.binding!.programHash }

  // Each member derives the state from its own replica; members whose view matches sign it
  const views = await Promise.all(replicas.map(r => finalState(r, committee))), [member] = replicas, [proposal] = views
  ensure(member && proposal, 'no final view')
  const agreeing = (i: number) => !!views[i] && equalBytes(Attestation.encode(views[i].attestation), Attestation.encode(proposal.attestation))
  const total = committee.members.reduce((w, m) => w + m.weight, 0n)
  let weight = 0n
  const signatures: AttestationSignature[] = []
  for (const m of committee.members) {
    if (3n * weight > 2n * total) break
    const i = members.findIndex(k => equalBytes(principalId(k.publicKey), m.principalId))
    if (!agreeing(i)) continue
    signatures.push(signAttestation(members[i]!, proposal.attestation))
    weight += m.weight
  }
  const asked = payout(funded.escrow, 'Release'), [value] = await member.read(asked)
  ensure(value, 'no payout')
  const evidence = await importOf(member, certifyState(committee, proposal.attestation, signatures), proposal.state, { ...asked, value })
  const carol = verifyAttestedState(evidence, pins)
  if (!carol.ok) throw new Error(carol.code)
  const { certificate } = evidence.certified, sizes = { members: weights.length, signatures: certificate.signatures.reduce((n, s) => n + s.length, 0), proof: evidence.proof.length, signedWeight: carol.signedWeight, totalWeight: carol.totalWeight }
  return { world, members, committee, pins, funded, paid, sent: paidTo(value), provisional, views, evidence, carol, sizes }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log('ML-DSA-65 committee signatures, checked offline by Carol')
  for (const weights of [equalWeights(4), [...asymmetric]]) {
    const run = await runCommitteeDemo(weights)
    console.log('weights', weights.join(','), 'provisional:', run.provisional, 'then final at', run.carol.throughMs,
      'signed by', `${run.carol.signedWeight}/${run.carol.totalWeight}`, run.sizes)
  }
  process.exit(0)
}

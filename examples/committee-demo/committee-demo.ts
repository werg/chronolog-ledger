/**
 * A committee that makes the ledger domain final and shows what it came to via Chronolog `shown` (`docs/SHOWN.md`).
 * Run with `pnpm exec tsx examples/committee-demo/committee-demo.ts`.
 *
 * Trust model. The purchase runs as in examples/escrow-demo: Alice and Bob each hold a replica of a
 * hostless page log, replicas sync peer to peer, Chronolog orders and folds, every write applies
 * provisionally at once. The difference is who makes the `ledger` domain final: a fixed committee
 * of members whose votes decide the final cut under `committeeFinality(roster)`.
 *
 * Once final, the log's state signers sign the final state and `showRows` proves the payout row under
 * that signed root. Carol checks the packed bytes offline with Chronolog's `checkShown` (which verifies
 * the genesis, signer list, ML-DSA-65 votes, and Merkle proof), and reads that Bob was paid. Whoever
 * believes no signer runs the ledger's record (`replayRecord`).
 */
import { pathToFileURL } from 'node:url'
import { equalBytes, stateRowPath, toHex } from '@chronolog-ledger/core'
import { committeePolicy, enough } from '@chronolog-ledger/runtime'
import { encodeKernelCbor } from '@chronolog/peer-session'
import type { ShownWithKeys } from '@chronolog/peer-session/log-service'
import { checkShown, firstRecord, type SourceRule } from '@chronolog/peer-session/shown'
import { draftAgreement, fund, identity, openPurchase, paidTo, payout, settleEscrowed, QUIET_MS } from '../escrow-demo/escrow-demo.js'

function ensure(condition: unknown, message: string): asserts condition {
  if (!condition) throw new Error(message)
}

export const asymmetric = [4, 1, 1, 1] as const
export const equalWeights = (n: number) => Array<number>(n).fill(1)

/** Members' page-log identities: fixed seeds 11, 12, ... (the keys they vote with). */
export const memberIdentities = (n: number) => Array.from({ length: n }, (_, i) => identity(11 + i))

/**
 * The ledger domain's finality: votes of more than two thirds of the roster's weight.
 */
export function committeeFinality(weights: readonly number[]) {
  const members = memberIdentities(weights.length)
  const total = weights.reduce((w, n) => w + n, 0)
  return committeePolicy(members.map((m, i) => ({ key: m.id, weight: weights[i]! })), enough(total), { quietMs: QUIET_MS, intervalMs: 0 })
}

/** Pack a single `ShownWithKeys` part for offline `checkShown`. */
export function packShown(shown: ShownWithKeys): Uint8Array {
  const [part] = shown.rows
  ensure(part, 'missing shown part')
  return encodeKernelCbor([['shown/0', part.of, part.root, part.word, part.rows.map(r => [r.path, r.taker]), part.proof], shown.keys])
}

/** Carol, offline: verify a Chronolog `shown` proof against her source rule for the ledger. */
export function verifyShownPayout(packed: Uint8Array, rule: SourceRule, expectedValue: Uint8Array): { ok: true; weight: number; throughMs: number } | { ok: false; code: string } {
  try {
    const { given } = checkShown(packed, firstRecord(rule))
    const [row] = given.rows
    if (!row || row.found === false || !(row.value instanceof Uint8Array) || !equalBytes(row.value, expectedValue)) return { ok: false, code: 'evidence:row_missing' }
    if (!given.by) return { ok: false, code: 'evidence:unsigned' }
    return { ok: true, weight: given.by.weight, throughMs: given.by.throughMs }
  } catch (error) {
    const code = (error as { code?: string }).code ?? 'evidence:invalid'
    return { ok: false, code }
  }
}

export async function runCommitteeDemo(weights: readonly number[] = equalWeights(4)) {
  const members = memberIdentities(weights.length)
  const world = await openPurchase({ ledgerPolicy: committeeFinality(weights), peers: members })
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

  const asked = payout(funded.escrow, 'Release'), [value] = await world.alice.read(asked)
  ensure(value, 'no payout')
  const bundle = await world.alice.exportCheckpoint()
  ensure(bundle, 'no final checkpoint')
  const signed = await world.alice.session.signCheckpoint(bundle.base)
  ensure(signed, 'checkpoint unsigned')
  const path = stateRowPath('ledger', asked.account, asked.rowKey)
  const evidence = await world.alice.session.showRows(signed, bundle.base, [{ path, taker: null }], { as: 'ledger' })
  const rule: SourceRule = {
    of: [world.genesis.logId, 'ledger'],
    at: [['tree']],
    need: null,
    who: null,
    sample: null,
    old: null,
    age: null,
    stronger: 'stop',
    from: null,
  }
  const packed = packShown(evidence)
  const carol = verifyShownPayout(packed, rule, value)
  if (!carol.ok) throw new Error(carol.code)
  return { world, members, rule, funded, paid, value, sent: paidTo(value), provisional, evidence, packed, carol, stateRoot: bundle.base.stateRoot }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log('Chronolog shown proofs over committee-finalized ledger, checked offline by Carol')
  for (const weights of [equalWeights(4), [...asymmetric]]) {
    const run = await runCommitteeDemo(weights)
    console.log('weights', weights.join(','), 'provisional:', run.provisional, 'then final at', run.carol.throughMs, 'weight:', run.carol.weight)
  }
  process.exit(0)
}

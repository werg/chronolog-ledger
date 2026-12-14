/**
 * A purchase escrow on a hostless Chronolog page log. Run with
 * `pnpm exec tsx examples/escrow-demo/escrow-demo.ts`.
 *
 * Trust model. Alice (buyer) and Bob (seller) each run their own replica of one page log; replicas
 * sync peer to peer (`reconcilePeerSessions`) and no host stores, relays, orders or finalizes
 * anything. The log has two authored-order domains: `collab`, where both draft the purchase
 * agreement as a plain pinned JS topic, and `escrow`, where the ledger program (the transition
 * kernel, `@chronolog-ledger/ledger-program`) holds the money and the closed `chronolog/effects`
 * program releases the payout in the same fact as the transition that decides it. Chronolog orders
 * the facts, authenticates authors, folds and checkpoints; every write applies provisionally at
 * once. Finality is opt-in and comes, by default, from the owners' anchors: both Alice and Bob
 * (`committeePolicy([alice, bob], 'all')`) must list a fact before its window closes. A notary is
 * one other policy (`finality: 'notary'`), a single signer the parties choose; a committee is
 * another (examples/committee-demo). Alice, the log's owner, records how every domain is ordered
 * and made final in the authority domain right after genesis and seals the records
 * (packages/core/src/domains.ts, `LedgerSession.declare`); every replica follows a domain only as
 * its record states, and refuses one that is unrecorded, contradicts the genesis, or names a
 * finality verifier it does not implement.
 */
import { pathToFileURL } from 'node:url'
import {
  committeePolicy, fromHex, notaryPolicy, sha256, toHex, utf8,
  type AnchorPolicy, type DomainRecord, type RegistryEntry, type SignedBilateralAgreement,
} from '@chronolog-ledger/core'
import {
  cash, createLedgerLog, createLogIdentity, genesisDomainRecords, reconcilePeerSessions, escrowGenesis, escrowIntent, escrowParties, escrowTransition,
  LedgerSession, outputRef, signedAgreement, type SubmitResult,
} from '@chronolog-ledger/runtime'

function ensure(condition: unknown, message: string): asserts condition {
  if (!condition) throw new Error(message)
}

type LogIdentity = ReturnType<typeof createLogIdentity>
/** Page-log identities from fixed seeds: Alice's and Bob's log keys are their ledger keys (`ledgerKey(1)`, `ledgerKey(2)`). */
export const identity = (seed: number, accountId: string): LogIdentity =>
  createLogIdentity({ signingSeed: new Uint8Array(32).fill(seed), accountId })
export const aliceId = identity(1, 'alice'), bobId = identity(2, 'bob'), notaryId = identity(9, 'notary')

/** How long after a fact's author time its signers may still list it. */
export const SLACK_MS = 1_000
const windows = { slackMs: SLACK_MS, intervalMs: 0 }
/** Default finality: both owners' anchors. */
export const ownersPolicy = committeePolicy([aliceId.publicKeyHex, bobId.publicKeyHex], 'all', windows) as AnchorPolicy
/** The notary option: one signer the parties chose, here a peer of theirs (not a host). */
export const notaryOnly = notaryPolicy(notaryId.publicKeyHex, windows) as AnchorPolicy

/**
 * The purchase agreement document: a plain pinned JS topic. `append` adds a paragraph, `set`
 * replaces one; Chronolog's authored order merges concurrent edits alike on every replica.
 */
export const DOCUMENT_SOURCE = `export default {
  reduce(state, tx, ctx) {
    const p = tx.payload, paragraphs = state === null ? [] : state.paragraphs
    const text = p !== null && typeof p === 'object' && typeof p.text === 'string' && p.text.length <= 4096 ? p.text : null
    if (text === null) return { ok: false, code: 'document:invalid_text' }
    if (tx.intent === 'append') return { ok: true, state: { paragraphs: [...paragraphs, { author: tx.author, text }] } }
    if (tx.intent === 'set') {
      if (!Number.isSafeInteger(p.index) || p.index < 0 || p.index >= paragraphs.length) return { ok: false, code: 'document:no_paragraph' }
      return { ok: true, state: { paragraphs: paragraphs.map((q, i) => i === p.index ? { author: tx.author, text } : q) } }
    }
    return { ok: false, code: 'document:unknown_command' }
  },
  query(state) { return state === null ? { paragraphs: [] } : state },
}
`
export interface DocumentState { readonly paragraphs: readonly { readonly author: string; readonly text: string }[] }
/** The digest the agreement signs: the document's text, paragraphs in Chronolog's order. */
export const documentDigest = (doc: DocumentState) => sha256(utf8(doc.paragraphs.map(p => p.text).join('\n')))

export interface PurchaseOptions {
  /** Who makes the domains final: the owners (default) or the notary. */
  readonly finality?: 'owners' | 'notary'
  /** The escrow domain's finality when it differs (examples/committee-demo: a committee). */
  readonly escrowPolicy?: AnchorPolicy
  /** Replicas besides Alice's and Bob's (the notary, committee members). */
  readonly peers?: readonly LogIdentity[]
  readonly coins?: number
  /** The domain records Alice states in the authority domain (default: the genesis's honest ones); `[]` states none. */
  readonly records?: readonly DomainRecord[]
  /** The registry entries Alice states with the records (default: the pinned CRL interpreter's). */
  readonly registry?: readonly RegistryEntry[]
  /** Whether Alice seals the records and entries (default true). */
  readonly seal?: boolean
}

/**
 * A page log with the `escrow` and `collab` domains, one replica each for Alice, Bob and `peers`, the
 * domain records stated and sealed, and the ledger, effects and document programs bound by Alice (owner). Clocks start low (author times
 * before the log's `createdAtMs` never finalize).
 */
export async function openPurchase(options: PurchaseOptions = {}) {
  const clock = { t: 100 }
  const policy = options.finality === 'notary' ? notaryOnly : ownersPolicy
  const escrowPolicy = options.escrowPolicy ?? policy
  const peers = [...(options.peers ?? []), ...(options.finality === 'notary' && !options.peers?.length ? [notaryId] : [])]
  const { genesis, facts } = createLedgerLog({ creator: aliceId, createdAtMs: clock.t, settlement: policy,
    ...(escrowPolicy !== policy ? { ledgerSettlement: escrowPolicy } : {}),
    domains: [{ domain: 'collab', label: 'public', isDefaultDomain: false, topics: ['document'] }],
    initialAuthority: [{ relation: 'admit', principalHex: bobId.publicKeyHex, role: 'writer' }] })
  const open = (who: LogIdentity) => LedgerSession.open({ genesis, identity: who, now: () => clock.t })
  const alice = await open(aliceId), bob = await open(bobId)
  const others = await Promise.all(peers.map(open))
  const replicas = [alice, bob, ...others]
  for (const r of replicas) await r.putModule(DOCUMENT_SOURCE)
  await alice.session.ingestPeerFacts('authority', facts)
  const records = options.records ?? genesisDomainRecords(genesis)
  if (records.length || options.registry?.length) await alice.declare(records, { seal: options.seal ?? true,
    ...(options.registry ? { registry: options.registry } : {}) })
  const p = escrowParties(fromHex(genesis.logId))
  await alice.bind(escrowGenesis(p, options.coins ?? 1))
  await alice.bindModule({ domain: 'collab', topic: 'document', source: DOCUMENT_SOURCE })
  /** Every replica exchanges facts and anchor statements with Alice's, then back: peers, no host. */
  const sync = async () => {
    for (const r of replicas.slice(1)) await reconcilePeerSessions(alice.session, r.session)
    for (const r of replicas.slice(2)) await reconcilePeerSessions(alice.session, r.session)
  }
  await sync()
  /** Each signer lists what it holds; once the window has passed, it closes it (Chronolog docs/FINALITY.md). */
  const round = async (ms: number, signers = replicas) => {
    clock.t += ms
    for (const s of signers) await s.session.publishAnchors()
    await sync()
  }
  /** Opt-in finality: run anchor rounds until the windows of everything held have closed. */
  const settle = async (signers = replicas) => { await round(0, signers); await round(SLACK_MS + 10, signers); await round(0, signers) }
  return { clock, genesis, records, alice, bob, others, replicas, p, policy, escrowPolicy, sync, round, settle }
}
export type Purchase = Awaited<ReturnType<typeof openPurchase>>

export async function readDocument(replica: LedgerSession): Promise<DocumentState> {
  return await replica.session.query('collab', 'document', null) as DocumentState
}
export async function edit(replica: LedgerSession, text: string, authorTimeMs: number, index?: number) {
  return replica.session.authorCommand({ domain: 'collab', topic: 'document', command: index === undefined ? 'append' : 'set',
    input: index === undefined ? { text } : { index, text }, authorTimeMs })
}

/**
 * Alice and Bob draft the agreement concurrently, each on their own replica (each sees only their own
 * draft at first), sync, and both sign the digest of the merged document.
 */
export async function draftAgreement(world: Purchase): Promise<{ agreement: SignedBilateralAgreement; document: DocumentState }> {
  const { clock, alice, bob, p } = world
  clock.t = 120
  await edit(alice, 'Purchase one desk for 100 TEST_USD.', 110)
  await edit(bob, 'Delivery included.', 120)
  const [mine, theirs] = [await readDocument(alice), await readDocument(bob)]
  ensure(mine.paragraphs.length === 1 && theirs.paragraphs.length === 1, 'expected independent drafts')
  await world.sync()
  const document = await readDocument(alice)
  ensure(JSON.stringify(document) === JSON.stringify(await readDocument(bob)), 'replicas hold different documents')
  return { agreement: signedAgreement(p, documentDigest(document)), document }
}

/** Fund the escrow from Alice's first coin (on Alice's replica, at 200). */
export async function fund(world: Purchase, agreement: SignedBilateralAgreement, authorTimeMs = 200) {
  const init = escrowIntent(world.p, agreement, cash(0), { kind: 'Init' })
  world.clock.t = Math.max(world.clock.t, authorTimeMs)
  const result = await world.alice.submit(escrowTransition(world.p, init, agreement), { commandId: 'fund-1', authorTimeMs })
  return { init, escrow: outputRef(init), result }
}

/** Spend the escrow: Release to Bob (Alice signs) or Refund to Alice after the deadline. */
export async function spend(world: Purchase, agreement: SignedBilateralAgreement, init: ReturnType<typeof escrowIntent>,
    branch: 'Release' | 'Refund', authorTimeMs: number, on: LedgerSession = world.alice): Promise<SubmitResult> {
  const body = escrowIntent(world.p, agreement, outputRef(init),
    branch === 'Release' ? { kind: 'Release', agreementSignedByBoth: true } : { kind: 'Refund' })
  world.clock.t = Math.max(world.clock.t, authorTimeMs)
  return on.submit(escrowTransition(world.p, body, agreement), { commandId: branch.toLowerCase() + '-' + authorTimeMs, authorTimeMs })
}

export async function runEscrowDemo(branch: 'Release' | 'Refund' = 'Release') {
  const world = await openPurchase()
  const { alice, bob, p } = world
  const { agreement, document } = await draftAgreement(world)
  const funded = await fund(world, agreement)
  ensure(funded.result.outcome === 'accepted', funded.result.detail ?? 'funding refused')
  const escrowBefore = await alice.read()

  // A later edit changes the document, not the agreement it was signed over, nor the escrow.
  world.clock.t = 230
  await edit(bob, 'Please deliver on Friday.', 230)
  await world.sync()
  const after = await readDocument(alice)
  ensure(toHex(documentDigest(after)) !== toHex(agreement.core.documentDigest), 'late edit lost')
  ensure(JSON.stringify(await alice.read()) === JSON.stringify(escrowBefore), 'escrow state changed by a document edit')

  // Release before the deadline, or refund at it: provisional at once, the payout released in the same fact.
  const paid = await spend(world, agreement, funded.init, branch, branch === 'Release' ? 300 : Number(agreement.core.deadlineMs))
  ensure(paid.outcome === 'accepted' && paid.effects.length === 1, paid.detail ?? 'no payout')
  const effectId = paid.effects[0]!
  const intention = (await alice.read()).intentions[effectId]!
  const provisional = { status: alice.status(paid.factId), release: await alice.provisionalRelease(effectId),
    finalRelease: await alice.finalRelease(effectId), payload: intention.payload }
  ensure(provisional.status === 'provisional' && provisional.release && provisional.finalRelease === null, 'expected a provisional payout')

  // Later, when the owners' anchors close the window: final on both replicas.
  await world.sync()
  await world.settle()
  const final = { alice: alice.status(paid.factId), bob: bob.status(paid.factId),
    release: await bob.finalRelease(effectId), state: await bob.readFinal() }
  ensure(final.alice === 'final' && final.bob === 'final' && final.release, 'payout not final')
  ensure(JSON.stringify(await alice.read()) === JSON.stringify(await bob.read()), 'replicas diverged')
  const beneficiary = branch === 'Release' ? p.seller : p.buyer
  ensure((intention.payload as { beneficiary?: string }).beneficiary === toHex(beneficiary), 'wrong beneficiary')
  return { world, agreement, document, after, funded, paid, effectId, intention, provisional, final }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  for (const branch of ['Release', 'Refund'] as const) {
    const run = await runEscrowDemo(branch)
    const payload = run.intention.payload as { kind: string; amount: string }
    console.log(branch, payload.kind, payload.amount, 'effect', run.effectId.slice(0, 16),
      'provisional:', run.provisional.status, 'then final:', run.final.alice, run.final.bob)
  }
  process.exit(0)
}

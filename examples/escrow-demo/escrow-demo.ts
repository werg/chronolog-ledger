/**
 * A purchase escrow on a hostless Chronolog page log. Run with
 * `pnpm exec tsx examples/escrow-demo/escrow-demo.ts`.
 *
 * Trust model. Alice (buyer) and Bob (seller) each run their own replica of one page log; replicas
 * sync peer to peer (`reconcilePeerSessions`) and no host stores, relays, orders or finalizes
 * anything. The log has two authored-order domains: `collab`, where both draft the purchase
 * agreement as a plain pinned JS topic, and `ledger`, where the ledger program (the transition
 * kernel, `@chronolog-ledger/ledger-program`) holds the money and the closed `chronolog/effects`
 * program releases what a settlement did in the same fact as the transition that decides it. The
 * escrow itself is a module of the kit (`@chronolog-ledger/kit`), a predicate this ledger's genesis holds. Chronolog orders
 * the facts, authenticates authors, folds and checkpoints; every write applies provisionally at
 * once. Finality is opt-in and comes, by default, from the owners' anchors: both Alice and Bob
 * (`committeePolicy([alice, bob], 'all')`) must list a fact before its window closes. A notary is
 * one other policy (`finality: 'notary'`), a single signer the parties choose; a committee is
 * another (examples/committee-demo). The genesis states how each domain is ordered and made final
 * and registers the ledger's CRL interpreter, sealed (`createLedgerLog`); Chronolog refuses a domain
 * whose lane or verifier it does not implement, and a ledger replica refuses a log whose registered
 * interpreter is not the one it runs.
 */
import { pathToFileURL } from 'node:url'
import { committeePolicy, equalBytes, fromHex, notaryPolicy, sha256, toHex, utf8, type AnchorPolicy, type ObjectRef } from '@chronolog-ledger/core'
import { freshOutput, keySigner, signTransition, type IntentPlan } from '@chronolog-ledger/kit'
import { purchase, type SignedDeal } from '@chronolog-ledger/kit/testing'
import {
  admitAs, createLedgerLog, createLogIdentity, LEDGER_DOMAIN, LedgerSession, openLedger, reconcilePeerSessions, type SubmitResult,
} from '@chronolog-ledger/runtime'

function ensure(condition: unknown, message: string): asserts condition {
  if (!condition) throw new Error(message)
}

type LogIdentity = ReturnType<typeof createLogIdentity>
/** Page-log identities from fixed seeds. The same keys sign ledger intents (`keySigner`). */
export const identity = (seed: number): LogIdentity =>
  createLogIdentity({ signingSeed: new Uint8Array(32).fill(seed) })
export const aliceId = identity(1), bobId = identity(2), notaryId = identity(9)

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
  /** The ledger domain's finality when it differs (examples/committee-demo: a committee). */
  readonly ledgerPolicy?: AnchorPolicy
  /** Replicas besides Alice's and Bob's (the notary, committee members). */
  readonly peers?: readonly LogIdentity[]
  readonly coins?: number
  /** Whether the genesis seals the interpreter's registration (default true). */
  readonly seal?: boolean
}

/**
 * A page log with the `ledger` and `collab` domains, one replica each for Alice, Bob and `peers`, and
 * the ledger, effects and document programs bound by Alice (owner).
 */
export async function openPurchase(options: PurchaseOptions = {}) {
  const clock = { t: 100 }
  const policy = options.finality === 'notary' ? notaryOnly : ownersPolicy
  const ledgerPolicy = options.ledgerPolicy ?? policy
  const peers = [...(options.peers ?? []), ...(options.finality === 'notary' && !options.peers?.length ? [notaryId] : [])]
  const { genesis, facts } = createLedgerLog({ creator: aliceId, createdAtMs: clock.t, finality: policy,
    ...(ledgerPolicy !== policy ? { ledgerFinality: ledgerPolicy } : {}),
    domains: [{ domain: 'collab', topics: ['document'] }],
    ...(options.seal !== undefined ? { seal: options.seal } : {}),
    initialAuthority: admitAs(bobId.publicKeyHex, 'writer') })
  const open = (who: LogIdentity) => openLedger({ genesis, identity: who, now: () => clock.t })
  const alice = await open(aliceId), bob = await open(bobId)
  const others = await Promise.all(peers.map(open))
  const replicas = [alice, bob, ...others]
  for (const r of replicas) await r.putModule(DOCUMENT_SOURCE)
  await alice.session.ingestPeerFacts('authority', facts)
  const p = purchase({ logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN, authorityCutMs: 1n, maxFuel: 10_000_000n }, keySigner(aliceId), keySigner(bobId), { coins: options.coins ?? 1 })
  await alice.bind(p.genesis)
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
  return { clock, genesis, facts, alice, bob, others, replicas, p, policy, ledgerPolicy, sync, round, settle }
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
export async function draftAgreement(world: Purchase): Promise<{ agreement: SignedDeal; document: DocumentState }> {
  const { clock, alice, bob, p } = world
  clock.t = 120
  await edit(alice, 'Purchase one desk for 100 TEST_USD.', 110)
  await edit(bob, 'Delivery included.', 120)
  const [mine, theirs] = [await readDocument(alice), await readDocument(bob)]
  ensure(mine.paragraphs.length === 1 && theirs.paragraphs.length === 1, 'expected independent drafts')
  await world.sync()
  const document = await readDocument(alice)
  ensure(JSON.stringify(document) === JSON.stringify(await readDocument(bob)), 'replicas hold different documents')
  return { agreement: p.agree(documentDigest(document)), document }
}

const signed = (world: Purchase, plan: IntentPlan) => signTransition(world.p.ledger, plan, [world.p.buyer, world.p.seller])

/** Lock Alice's first coin in escrow (on Alice's replica, at 200). */
export async function fund(world: Purchase, agreement: SignedDeal, authorTimeMs = 200) {
  const transition = signed(world, world.p.lock(world.p.coins[0]!, agreement))
  world.clock.t = Math.max(world.clock.t, authorTimeMs)
  const result = await world.alice.submit(transition, { commandId: 'fund-1', authorTimeMs })
  return { escrow: freshOutput(transition.intent.body, 0), result }
}

/** Settle the escrow: Release to Bob or Refund to Alice from the deadline on; Alice signs either. */
export async function settleEscrowed(world: Purchase, agreement: SignedDeal, escrow: ObjectRef, branch: 'Release' | 'Refund', authorTimeMs: number,
    on: LedgerSession = world.alice): Promise<SubmitResult> {
  world.clock.t = Math.max(world.clock.t, authorTimeMs)
  return on.submit(signed(world, world.p.settle(escrow, agreement, branch)), { commandId: branch.toLowerCase() + '-' + authorTimeMs, authorTimeMs })
}

/** Who a settlement paid, from the effect it wrote. */
export const paidTo = (payload: unknown) => (payload as { outputs: { owner: string }[] }).outputs.map(o => o.owner)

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
  ensure(!equalBytes(documentDigest(after), agreement.deal.documentDigest), 'late edit lost')
  ensure(JSON.stringify(await alice.read()) === JSON.stringify(escrowBefore), 'escrow state changed by a document edit')

  // Release before the deadline, or refund at it: provisional at once, its effect released in the same fact.
  const paid = await settleEscrowed(world, agreement, funded.escrow, branch, branch === 'Release' ? 300 : Number(agreement.deal.deadlineMs))
  ensure(paid.outcome === 'accepted' && paid.effects.length === 1, paid.detail ?? 'no effect')
  const effectId = paid.effects[0]!
  const intention = (await alice.intention(effectId))!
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
  ensure(paidTo(intention.payload).join() === toHex(beneficiary.principalId), 'wrong beneficiary')
  return { world, agreement, document, after, funded, paid, effectId, intention, provisional, final }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  for (const branch of ['Release', 'Refund'] as const) {
    const run = await runEscrowDemo(branch)
    console.log(branch, 'paid', paidTo(run.intention.payload)[0]!.slice(0, 16), 'effect', run.effectId.slice(0, 16),
      'provisional:', run.provisional.status, 'then final:', run.final.alice, run.final.bob)
  }
  process.exit(0)
}

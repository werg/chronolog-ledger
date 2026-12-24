/**
 * A purchase escrow on a hostless Chronolog page log. Run with
 * `pnpm exec tsx examples/escrow-demo/escrow-demo.ts`.
 *
 * Trust model. Alice (buyer) and Bob (seller) each run their own replica of one page log; replicas
 * sync peer to peer (`reconcilePeerSessions`) and no host stores, relays, orders or finalizes
 * anything. The log has two authored-order domains: `collab`, where both draft the purchase
 * agreement as a plain pinned JS topic, and `ledger`, where the ledger program
 * (`@chronolog-ledger/ledger-program`, a WebAssembly module the owner binds) holds the money. The
 * escrow itself is an account of the kit (`escrow`), whose contract this ledger's genesis holds: Alice's money
 * lies in it, and its rights say who can let it go where. That Bob was paid stands in the account's state, and whoever
 * acts on it, such as by sending the desk, does so once it is final (`readFinal`). Chronolog orders
 * the entries, authenticates authors, folds and checkpoints; every write applies provisionally at
 * once. Finality is opt-in and comes, by default, from the owners' votes: both Alice and Bob
 * (`committeePolicy([alice, bob], 'all')`) must list an entry before either of them closes its time. A notary is
 * one other policy (`finality: 'notary'`), a single signer the parties choose; a committee is
 * another (examples/committee-demo). The genesis states how each domain is ordered and made final
 * (`createLedgerLog`).
 */
import { pathToFileURL } from 'node:url'
import { equalBytes, fromHex, sha256, toHex, utf8 } from '@chronolog-ledger/core'
import { ESCROW_RIGHTS, keySigner, newOnce, noteKey, Right, rightKey, signTransition, type IntentPlan, type Thing } from '@chronolog-ledger/kit'
import {
  admitAs, committeePolicy, createLedgerLog, createLogIdentity, LEDGER_DOMAIN, LedgerSession, loadLedgerProgram, notaryPolicy, openLedger, reconcilePeerSessions, type SettlementPolicy, type SubmitResult,
} from '@chronolog-ledger/runtime'
import { beginning, enter, genesisOf, give, ManualClock, nextVote, purchase } from '@chronolog-ledger/runtime/testing'

function ensure(condition: unknown, message: string): asserts condition {
  if (!condition) throw new Error(message)
}

type LogIdentity = ReturnType<typeof createLogIdentity>
/** Page-log identities from fixed seeds. The same keys sign ledger intents (`keySigner`). */
export const identity = (seed: number): LogIdentity =>
  createLogIdentity({ signingSeed: new Uint8Array(32).fill(seed) })
export const aliceId = identity(1), bobId = identity(2), notaryId = identity(9)

/** How long after an entry's author time its signers may still list it. */
export const QUIET_MS = 1_000
/** From then on the money goes back, unless Bob has it by then. */
export const DEADLINE_MS = 500n
const windows = { quietMs: QUIET_MS, intervalMs: 0 }
/** Default finality: both owners' votes. */
export const ownersPolicy = committeePolicy([aliceId.publicKeyHex, bobId.publicKeyHex], 'all', windows)
/** The notary option: one signer the parties chose, here a peer of theirs (not a host). */
export const notaryOnly = notaryPolicy(notaryId.publicKeyHex, windows)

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
/** The digest that the escrow holds of what they agreed on: the document's text, paragraphs in Chronolog's order. */
export const documentDigest = (doc: DocumentState) => sha256(utf8(doc.paragraphs.map(p => p.text).join('\n')))

export interface PurchaseOptions {
  /** Who makes the domains final: the owners (default) or the notary. */
  readonly finality?: 'owners' | 'notary'
  /** The ledger domain's finality when it differs (examples/committee-demo: a committee). */
  readonly ledgerPolicy?: SettlementPolicy
  /** Replicas besides Alice's and Bob's (the notary, committee members). */
  readonly peers?: readonly LogIdentity[]
}

/**
 * A page log with the `ledger` and `collab` domains, one replica each for Alice, Bob and `peers`, and
 * the ledger and the document program bound by Alice (owner).
 */
export async function openPurchase(options: PurchaseOptions = {}) {
  const clock = new ManualClock(100)
  const policy = options.finality === 'notary' ? notaryOnly : ownersPolicy
  const ledgerPolicy = options.ledgerPolicy ?? policy
  const peers = [...(options.peers ?? []), ...(options.finality === 'notary' && !options.peers?.length ? [notaryId] : [])]
  const { genesis, entries } = createLedgerLog({ creator: aliceId, createdAtMs: clock.t, finality: policy,
    ...(ledgerPolicy !== policy ? { ledgerFinality: ledgerPolicy } : {}),
    domains: [{ domain: 'collab', topics: ['document'] }],
    initialAuthority: admitAs(bobId.id, 'writer') })
  const document = utf8(DOCUMENT_SOURCE), program = await loadLedgerProgram()
  const open = (who: LogIdentity) => openLedger({ genesis, identity: who, now: clock.now, after: clock.after, content: [document, program] })
  const alice = await open(aliceId), bob = await open(bobId)
  const others = await Promise.all(peers.map(open))
  const replicas = [alice, bob, ...others]
  await give(alice, entries)
  const ref = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN, maxFuel: 10_000_000n }, p = purchase(ref, keySigner(aliceId), keySigner(bobId), { deadlineMs: DEADLINE_MS })
  await alice.bind(program, genesisOf(p.start))
  const bound = await alice.session.submitAuthority([{ relation: 'bind', domain: 'collab', topics: ['document'], module: await alice.putContent(document), exportName: 'default', imports: {}, builtins: {}, initialState: null }])
  ensure(bound.ok, 'document refused')
  /** Every replica exchanges entries and votes with Alice's, then back: peers, no host. */
  const sync = async () => {
    for (const r of replicas.slice(1)) await reconcilePeerSessions(alice.session, r.session)
    for (const r of replicas.slice(1)) await reconcilePeerSessions(alice.session, r.session)
  }
  await sync()
  /** Each signer lists what it holds; once nothing more came for a moment, it closes the time (Chronolog docs/FINALITY.md). */
  const round = async (ms: number, signers = replicas) => {
    clock.t += ms
    for (const s of signers) await s.session.publishVotes()
    await sync()
  }
  /** Opt-in finality: vote until the time of everything held is closed. */
  const settle = async (signers = replicas) => {
    for (const ms of [0, QUIET_MS + 10, 0]) await round(ms, signers)
    // What votes leave open, a committee agrees on in a few more, each when somebody has waited long enough for the others
    for (let i = 0; i < 40; i++) {
      const due = Math.min(clock.due(), nextVote(signers.map(s => s.session), clock.t + 1))
      if (due === Infinity) break
      while (clock.next(due));
      await new Promise(resolve => setTimeout(resolve, 0))
      await round(Math.max(0, due - clock.t), signers)
    }
  }
  return { clock, genesis, open, alice, bob, others, replicas, ref, p, policy, ledgerPolicy, sync, round, settle }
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
 * draft at first), sync, and agree on the digest of the merged document.
 */
export async function draftAgreement(world: Purchase): Promise<{ agreement: Uint8Array; document: DocumentState }> {
  const { clock, alice, bob } = world
  clock.t = 120
  await edit(alice, 'Purchase one desk for 100 TEST_USD.', 110)
  await edit(bob, 'Delivery included.', 120)
  const [mine, theirs] = [await readDocument(alice), await readDocument(bob)]
  ensure(mine.paragraphs.length === 1 && theirs.paragraphs.length === 1, 'expected independent drafts')
  await world.sync()
  const document = await readDocument(alice)
  ensure(JSON.stringify(document) === JSON.stringify(await readDocument(bob)), 'replicas hold different documents')
  return { agreement: documentDigest(document), document }
}

const signed = (world: Purchase, plan: IntentPlan, on: LedgerSession) => signTransition({ ...world.ref, author: on.author }, { ...plan, once: { id: newOnce(undefined, world.clock.t), ...plan.once } }, [world.p.buyer, world.p.seller])

/** Lock Alice's money in escrow (on Alice's replica, at 200). */
export async function fund(world: Purchase, agreement: Uint8Array, authorTimeMs = 200) {
  const transition = signed(world, world.p.lock(agreement), world.alice)
  world.clock.t = Math.max(world.clock.t, authorTimeMs)
  const result = await enter(world.alice, transition, { commandId: 'fund-1', authorTimeMs })
  return { escrow: beginning(transition), result }
}

/** Settle the escrow: Release to Bob, or Refund to Alice from the deadline on. Alice signs either. */
export async function settleEscrowed({ clock, p, ...world }: Purchase, escrow: Thing, branch: 'Release' | 'Refund', authorTimeMs: number, on: LedgerSession = world.alice): Promise<SubmitResult> {
  clock.t = Math.max(clock.t, authorTimeMs)
  return enter(on, signed({ clock, p, ...world }, branch === 'Release' ? p.release(escrow) : p.expire(escrow), on), { commandId: branch.toLowerCase() + '-' + authorTimeMs, authorTimeMs })
}

/** The row in which an escrow says how much went out by one way. */
export const payout = (escrow: Thing, branch: 'Release' | 'Refund') => ({ kind: 'state', thing: escrow.thing, rowKey: rightKey(branch === 'Release' ? ESCROW_RIGHTS.release : ESCROW_RIGHTS.expire) } as const)
/** Whom that was paid to and how much, from the row. */
export const paidTo = (row: Uint8Array): { readonly to: string; readonly amount: bigint } => { const { terms, taken } = Right.decode(row); return { to: toHex(terms.to!), amount: taken.all } }
/** All of a replica's log in one hash: what came of each entry, the refused ones too, and the state. */
export function ledgerRoot({ session }: LedgerSession): string {
  const snapshot = session.captureSnapshot()
  try { return snapshot.stateRoot } finally { session.releaseSnapshot(snapshot.pinId) }
}

export async function runEscrowDemo(branch: 'Release' | 'Refund' = 'Release') {
  const world = await openPurchase()
  const { alice, bob, p } = world
  const { agreement, document } = await draftAgreement(world)
  const funded = await fund(world, agreement)
  ensure(funded.result.outcome === 'accepted', funded.result.outcome)
  const { escrow } = funded, said = () => alice.state(escrow.thing, noteKey('document'))

  // A later edit changes the document, not what the escrow says they agreed on
  world.clock.t = 230
  await edit(bob, 'Please deliver on Friday.', 230)
  await world.sync()
  const after = await readDocument(alice)
  ensure(!equalBytes(documentDigest(after), agreement), 'late edit lost')
  ensure(equalBytes((await said())!, agreement), 'escrow changed by a document edit')

  // Release before the deadline, or refund at it: provisional at once
  const paid = await settleEscrowed(world, escrow, branch, branch === 'Release' ? 300 : Number(DEADLINE_MS)), row = payout(escrow, branch)
  ensure(paid.outcome === 'accepted', paid.outcome)
  const provisional = { status: alice.status(paid.factId), payout: (await alice.readFinal(row)).kind }
  ensure(provisional.status === 'provisional' && provisional.payout === 'pending', 'expected a provisional payout')

  // Later, when the owners' votes close its time: final on both replicas
  await world.sync()
  await world.settle()
  const read = await bob.readFinal(row), final = { alice: alice.status(paid.factId), bob: bob.status(paid.factId), payout: read.kind }
  ensure(final.alice === 'final' && final.bob === 'final' && read.kind === 'final' && read.answers[0], 'payout not final')
  ensure(ledgerRoot(alice) === ledgerRoot(bob), 'replicas diverged')
  const beneficiary = branch === 'Release' ? p.seller : p.buyer, sent = paidTo(read.answers[0])
  ensure(sent.to === toHex(beneficiary.principalId), 'wrong beneficiary')
  return { world, agreement, document, after, funded, paid, sent, provisional, final }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  for (const branch of ['Release', 'Refund'] as const) {
    const run = await runEscrowDemo(branch)
    console.log(branch, 'paid', run.sent.amount, 'to', run.sent.to.slice(0, 16), 'provisional:', run.provisional.status, 'then final:', run.final.alice, run.final.bob)
  }
  process.exit(0)
}

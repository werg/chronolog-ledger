/**
 * Ledgers on replicas this process holds itself, without an app session or a log service: new logs,
 * hostless replicas and starting one from a checkpoint.
 */
import {
  buildLogGenesis, createBuiltinRuntime, encodeCheckpointBundle, isSequencePolicy, LogSession, signCheckpointClaim, sqliteProvider,
  type AuthorityAssertion, type DomainLogGenesis, type DomainOptions, type SequencePolicy, type SettlementPolicy,
} from '@chronolog/peer-session'
import { ContentAddressedStore, decodeCasNode, MemoryBytesStore, QuickJsSandbox, type BytesStore } from '@chronolog/peer-session/kernel'
import { loadLedgerContent } from './content.js'
import { LEDGER_DOMAIN, LEDGER_FACT_FUEL, ledgerRegistration, LedgerSession, putContent, type LedgerContent, type LedgerHost } from './ledger-session.js'

// Chronolog's peer API the ledger's callers use with a session, re-exported from the pinned build.
export {
  admitAs, checkpointStateRoot, createLogIdentity, decodeCheckpointBundle, encodeCheckpointBundle, reconcilePeerSessions, signCheckpointClaim,
  verifyCheckpointClaim, type AnchorStatement, type DomainLogGenesis, type DomainOptions, type LogCheckpointBundle, type SequencePolicy, type SettlementPolicy,
} from '@chronolog/peer-session'

import { voterGroup } from './voters.js'

type LogIdentity = ConstructorParameters<typeof LogSession>[0]['identity']

export interface LedgerLogOptions {
  readonly creator: LogIdentity
  readonly createdAtMs: number
  /** Who makes every domain final that names no `finality` of its own: owners or a committee, a notary as one option. */
  readonly finality: SettlementPolicy
  readonly domain?: string
  /**
   * Who makes the ledger domain final when it is not `finality`. A `SequencePolicy` (`sequencerPolicy`,
   * `bftPolicy`, `crashQuorumPolicy`) also puts the domain on the `settled-sequence` lane: its order is
   * then the one its members certify and no longer the order of the facts' own times.
   */
  readonly ledgerFinality?: SettlementPolicy | SequencePolicy
  /**
   * Who makes the log's authority domain final when it is not `finality`. Nothing settles on the
   * `settled-sequence` lane before the authority is final past it, so there these should be the
   * ledger's members, with a short window (`slackMs`).
   */
  readonly authorityFinality?: SettlementPolicy
  /**
   * Devices (public keys, hex) that govern the log together once the ledger is bound (`bind`): from
   * then on more than two thirds of them, counted by person, must agree to another committee, another
   * program, other rules, more or fewer voters, and to who enters the log, writes or leaves (`GATED`). The
   * owner alone can do none of it. Default: the owner governs. They act by `propose` and `endorse`.
   */
  readonly voters?: readonly string[]
  /** Most fuel one ledger fact may spend (default `LEDGER_FACT_FUEL`). */
  readonly factFuel?: number
  /** More domains of the same page log, such as an authored-order document domain. */
  readonly domains?: readonly DomainOptions[]
  readonly initialAuthority?: readonly AuthorityAssertion[]
  /** What the page grants from its start besides the creator's ownership (default: nothing, by invitation only). */
  readonly grants?: Parameters<typeof buildLogGenesis>[0]['grants']
  /** Seal the interpreter entry and the ledger domain's `uses` at genesis (default true). */
  readonly seal?: boolean
}

/** A page log with one ledger domain holding the `ledger` and `effects` topics, and `domains`. */
export function createLedgerLog(options: LedgerLogOptions) {
  const domain = options.domain ?? LEDGER_DOMAIN, ledgerFinality = options.ledgerFinality ?? options.finality
  // Chronolog's genesis registers the order the ledger starts with, and only that one
  const registered = isSequencePolicy(ledgerFinality) ? [ledgerFinality.kind] : []
  // Chronolog gives the authority the policy that domains without one have, so each domain names its own
  return buildLogGenesis({ creator: options.creator, createdAtMs: options.createdAtMs, finality: options.authorityFinality ?? options.finality,
    grants: options.grants ?? [],
    domains: [{ domain, topics: ['ledger', 'effects'], isDefaultDomain: true, factFuel: options.factFuel ?? LEDGER_FACT_FUEL,
      finality: ledgerFinality },
    ...(options.domains ?? []).map(d => ({ finality: options.finality, ...d, isDefaultDomain: false }))],
    initialAuthority: [...ledgerRegistration(domain, { registered, seal: options.seal ?? true }), ...(options.initialAuthority ?? []),
      ...voterGroup(options.voters ?? [])] })
}

export interface LedgerSessionOptions {
  readonly genesis: DomainLogGenesis
  readonly identity: LogIdentity
  readonly now?: () => number
  readonly domain?: string
  /** Default: `loadLedgerContent()`. */
  readonly content?: LedgerContent
  /** Where the replica keeps what it holds, to go on from there when it is opened again (default: only in memory). */
  readonly store?: BytesStore
}

/** A replica this process holds itself; its peers get the fact when someone reconciles. */
const hostless = (session: LogSession, genesis: DomainLogGenesis, cas: ContentAddressedStore, domain: string): LedgerHost => ({
  session, genesis, cas,
  async preview(part, write) {
    const { outcomes, topicStates } = await session.simulateCommand({ domain, parts: [part], ...write } as never)
    return outcomes[0]?.status === 'accepted' ? topicStates[part.topic] : null
  },
  async write([first, ...more], write) {
    return (await session.authorCommand({ domain, ...first, ...write, ...(more.length ? { more } : {}) })).factId
  },
})

/**
 * Open a replica. Its CAS is seeded with the program, interpreter and effects program: the peer
 * fact protocol carries no CAS content.
 * TODO(upstream: peer CAS fetch over the fact protocol; then fetch declared content from peers).
 */
export async function openLedger(options: LedgerSessionOptions): Promise<LedgerSession> {
  const domain = options.domain ?? LEDGER_DOMAIN
  const cas = new ContentAddressedStore({ store: options.store ?? new MemoryBytesStore() })
  // The content goes in first: a replica opened again folds what it holds at once
  const content = options.content ?? await loadLedgerContent()
  await putContent(cas, content)
  const sandbox = new QuickJsSandbox({ builtins: createBuiltinRuntime({ providers: [sqliteProvider()] }) })
  const session = await LogSession.open({ logId: options.genesis.logId, genesis: options.genesis, identity: options.identity,
    domains: options.genesis.domains, modules: { cas, sandbox }, ...(options.now !== undefined ? { now: options.now } : {}),
    ...(options.store !== undefined ? { store: options.store } : {}) })
  return LedgerSession.over(hostless(session, options.genesis, cas, domain), { domain, content })
}

/**
 * Start a fresh replica of the ledger domain from `source`'s checkpoint instead of its history:
 * `source` exports the domain's final fold (`exportCheckpoint`), `signer` (an owner or admin of the
 * log) signs the claim over its root (`signCheckpointClaim`), and the bundle (`encodeCheckpointBundle`)
 * goes to the new replica peer to peer, with the authority domain's facts and anchors it checks the
 * claim against. The new replica verifies the claim and the signer's role at the cut and installs
 * the base (`installCheckpoints`); later facts reach it by `reconcilePeerSessions` as usual.
 *
 * A public checkpoint names the content its state references (the ledger tables, the effects
 * program's SQLite pages) by root, for a reader to fetch from a host or a linked peer when it reads
 * it. Replicas here have neither, so the closure comes along once the claim is accepted, every node
 * checked against its hash.
 */
export async function installLedgerCheckpoint(source: LedgerSession, target: LedgerSession,
    signer: { readonly publicKey: Uint8Array; readonly signingSeed: Uint8Array }) {
  const bundle = await source.exportCheckpoint()
  if (!bundle) throw new Error('CHECKPOINT_NOT_FINAL')
  const claim = signCheckpointClaim(signer, { logId: source.session.logId, domain: source.domain,
    throughMs: bundle.header.throughMs, stateRoot: bundle.stateRoot })
  const bytes = encodeCheckpointBundle(bundle)
  const authority = source.session.heldFacts('authority')
  if (!authority) throw new Error('CHECKPOINT_AUTHORITY_HISTORY_MISSING')
  await target.session.ingestPeerFacts('authority', authority)
  await target.session.ingestPeerAnchors('authority', source.session.anchorStatements('authority'))
  // The target follows the domain only as the authority domain it just received registers it
  target.requireRegistered()
  target.requireRegistered(Math.max(claim.throughMs, bundle.header.sequence?.authorityMs ?? claim.throughMs))
  const result = await target.session.installCheckpoints([{ checkpoint: { throughMs: claim.throughMs, stateRoot: claim.stateRoot, claim }, bundle: bytes }])
  if (result.installed.includes(source.domain)) await copyContent(source.cas, target.cas, bundle.externalPublicRoots)
  return { ...result, claim, bundle: bytes }
}

/**
 * Copy the public CAS nodes reachable from `roots`; `putManyVerified` refuses a node that is not its
 * hash. `collectSubgraph` leaves out what it lacks or what passes its bounds, so completeness is checked here.
 */
async function copyContent(from: ContentAddressedStore, to: ContentAddressedStore, roots: readonly string[]) {
  const nodes = await from.collectSubgraph(roots, { allowedPartition: 'public', maxNodes: CONTENT_MAX_NODES, maxBytes: CONTENT_MAX_BYTES })
  const held = new Set(nodes.map(n => n.hash))
  if (![...roots, ...nodes.flatMap(n => decodeCasNode(n.bytes).links)].every(h => held.has(h))) throw new Error('CHECKPOINT_CONTENT_INCOMPLETE')
  await to.putManyVerified(nodes)
}
const CONTENT_MAX_NODES = 1 << 20
const CONTENT_MAX_BYTES = 256 << 20

/**
 * Ledgers on replicas this process holds itself, without an app session or a log service: new logs,
 * hostless replicas and starting one from a checkpoint.
 */
import {
  buildLogGenesis, createBuiltinRuntime, encodeCheckpointBundle, isSequencePolicy, LogSession, putGenesis, SEQUENCE_REGISTRY, signCheckpointClaim, STANDARD_USES,
  type AuthorityAssertion, type DomainLogGenesis, type DomainOptions, type SequencePolicy, type SettlementPolicy,
} from '@chronolog/peer-session'
import { ContentAddressedStore, MemoryBytesStore, QuickJsSandbox, type BytesStore } from '@chronolog/peer-session/kernel'
import { LedgerSession, TRANSITION, type LedgerHost } from './ledger-session.js'
import { LEDGER_DOMAIN, LEDGER_FACT_FUEL, LEDGER_TOPICS } from './topics.js'
import { voterGroup } from './voters.js'

// Chronolog's peer API the ledger's callers use with a session, re-exported from the pinned build.
export {
  admitAs, checkpointStateRoot, createLogIdentity, decodeCheckpointBundle, encodeCheckpointBundle, reconcilePeerSessions, signCheckpointClaim,
  verifyCheckpointClaim, type AnchorStatement, type DomainLogGenesis, type DomainOptions, type LogCheckpointBundle, type SequencePolicy, type SettlementPolicy,
} from '@chronolog/peer-session'

type SessionOptions = ConstructorParameters<typeof LogSession>[0]
type LogIdentity = SessionOptions['identity']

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
  /**
   * Whose keys change who orders and who governs, by a step of the log (Chronolog's AUTHORITY_MODEL §2.11). Default: the creator's device alone,
   * which is not enough for one. An owner names a passkey or a recovery code beside it, or nobody can ever replace a lost orderer.
   */
  readonly signers?: Parameters<typeof buildLogGenesis>[0]['signers']
  /** More domains of the same page log, such as an authored-order document domain. */
  readonly domains?: readonly DomainOptions[]
  readonly initialAuthority?: readonly AuthorityAssertion[]
  /** What the page grants from its start besides the creator's ownership (default: nothing, by invitation only). */
  readonly grants?: Parameters<typeof buildLogGenesis>[0]['grants']
}

/** A page log with one domain for a ledger, which its owner binds next (`LedgerSession.bind`), and `domains`. */
export function createLedgerLog(options: LedgerLogOptions) {
  const finality = options.ledgerFinality ?? options.finality, orders = [...SEQUENCE_REGISTRY]
  // Chronolog's genesis registers the order that the ledger starts with, and only that one. With all of them it can go over to another later: one orderer to a committee
  const others = orders.filter(([name]) => !(isSequencePolicy(finality) && finality.kind === name)).map(([name, entry]) => ({ relation: 'registry_entry' as const, name, ...entry }))
  // Chronolog gives the authority the policy that domains without one have, so each domain names its own
  return buildLogGenesis({ creator: options.creator, createdAtMs: options.createdAtMs, finality: options.authorityFinality ?? options.finality,
    grants: options.grants ?? [], ...(options.signers && { signers: options.signers }),
    domains: [{ domain: options.domain ?? LEDGER_DOMAIN, topics: LEDGER_TOPICS, isDefaultDomain: true, finality, factFuel: LEDGER_FACT_FUEL, uses: [...STANDARD_USES, ...orders.map(([name]) => name)].sort() },
      ...(options.domains ?? []).map(d => ({ finality: options.finality, ...d, isDefaultDomain: false }))],
    initialAuthority: [...others, ...(options.initialAuthority ?? []), ...voterGroup(options.voters ?? [])] })
}

export interface LedgerSessionOptions {
  readonly genesis: DomainLogGenesis
  readonly identity: LogIdentity
  /** For whoever orders the ledger: the key that does it and nothing else (`Orderer.orders`), and the journal of all it signed. Without a journal it cannot take a seat (`takeSeat`). */
  readonly orderingKey?: SessionOptions['orderingKey']
  readonly signing?: SessionOptions['signing']
  readonly now?: () => number
  readonly domain?: string
  /** Where the replica keeps what it holds, to go on from there when it is opened again (default: only in memory). */
  readonly store?: BytesStore
  /** Content this replica is given with it, such as the ledger's program and its genesis. What it lacks it asks linked peers for, and waits with the entries until it has it. */
  readonly content?: readonly Uint8Array[]
}

/** A replica this process holds itself; its peers get the entry when someone reconciles. */
const hostless = (session: LogSession, genesis: DomainLogGenesis, cas: ContentAddressedStore, domain: string): LedgerHost => ({
  session, genesis, cas,
  async write(topic, input, write) {
    const { factId } = await session.authorCommand({ domain, topic, command: TRANSITION, input, ...write })
    await session.foldsHeld()
    return factId
  },
})

/** Open a replica. */
export async function openLedger({ genesis, identity, domain = LEDGER_DOMAIN, content = [], ...options }: LedgerSessionOptions): Promise<LedgerSession> {
  const cas = new ContentAddressedStore({ store: options.store ?? new MemoryBytesStore() })
  // The content goes in first: a replica opened again folds what it holds at once
  for (const bytes of content) await putGenesis(cas, bytes)
  const { now, store, orderingKey, signing } = options
  const session = await LogSession.open({ logId: genesis.logId, genesis, identity, domains: genesis.domains, modules: { cas, sandbox: new QuickJsSandbox({ builtins: createBuiltinRuntime({}) }) },
    ...(now && { now }), ...(store && { store }), ...(orderingKey && { orderingKey }), ...(signing && { signing }) })
  return LedgerSession.over(hostless(session, genesis, cas, domain), { domain })
}

/**
 * Start a fresh replica of the ledger domain from `source`'s checkpoint instead of its history:
 * `source` exports the domain's final fold (`exportCheckpoint`), `signer` (an owner or admin of the
 * log) signs the claim over its root (`signCheckpointClaim`), and the bundle (`encodeCheckpointBundle`)
 * goes to the new replica peer to peer, with the authority domain's facts and anchors it checks the
 * claim against. The new replica verifies the claim and the signer's role at the cut and installs
 * the base (`installCheckpoints`); later facts reach it by `reconcilePeerSessions` as usual.
 *
 * A checkpoint names its state by the root, and a reader fetches the parts it looks at, and the program that the log
 * binds, from a host or a linked peer. So the new replica needs a link to one that has them (`PeerFactLink`), or `content` to begin with.
 */
export async function installLedgerCheckpoint(source: LedgerSession, target: LedgerSession,
    signer: { readonly publicKey: Uint8Array; readonly signingSeed: Uint8Array }) {
  const bundle = await source.exportCheckpoint()
  if (!bundle) throw new Error('CHECKPOINT_NOT_FINAL')
  const claim = signCheckpointClaim(signer, { logId: source.session.logId, domain: source.domain,
    throughMs: bundle.header.throughMs, stateRoot: bundle.stateRoot })
  const bytes = encodeCheckpointBundle(bundle)
  await source.session.holdEarlier('authority')
  const authority = source.session.heldFacts('authority')
  if (!authority) throw new Error('CHECKPOINT_AUTHORITY_HISTORY_MISSING')
  await target.session.ingestPeerFacts('authority', authority)
  await target.session.ingestPeerAnchors('authority', source.session.anchorStatements('authority'))
  const result = await target.session.installCheckpoints([{ checkpoint: { throughMs: claim.throughMs, stateRoot: claim.stateRoot, claim }, bundle: bytes }])
  return { ...result, claim, bundle: bytes }
}

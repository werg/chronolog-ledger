/**
 * Ledgers on replicas this process holds itself, without an app session or a log service: new logs,
 * hostless replicas and starting one from a checkpoint.
 */
import {
  AUTHORITY_DOMAIN, buildLogGenesis, createAuthorityEntry, createBuiltinRuntime, encodeCheckpointBundle, inviteIdOf, isSequencePolicy, LogSession, putGenesis, SEQUENCE_REGISTRY, signInviteRedeem, signJoinAttestation, STANDARD_USES,
  type AuthorityAssertion, type BootCheckpoint, type DomainLogGenesis, type SequencePolicy, type SettlementPolicy, type TopicOptions,
} from '@chronolog/peer-session'
import { loadCommitteeEngine } from '@chronolog/peer-session/native'
import { ContentAddressedStore, createInProcessSandbox, hashCasNode, MemoryBytesStore, type BytesStore } from '@chronolog/peer-session/kernel'
import { historyOf, takeHistory } from './history.js'
import { LedgerSession, TRANSITION, type LedgerHost } from './ledger-session.js'
import { VOTER } from './profiles.js'
import { LEDGER_DOMAIN, ledgerSettings } from './topics.js'

// Chronolog's peer API the ledger's callers use with a session, re-exported from the pinned build.
export {
  admitAs, committeePolicy, createLogIdentity, decodeCheckpointBundle, encodeCheckpointBundle, notaryPolicy, reconcilePeerSessions, type DomainLogGenesis, type LogCheckpointBundle, type SequencePolicy, type SettlementPolicy,
} from '@chronolog/peer-session'

type SessionOptions = ConstructorParameters<typeof LogSession>[0]
type LogIdentity = SessionOptions['identity']

export interface LedgerLogOptions {
  readonly creator: LogIdentity
  readonly createdAtMs: number
  /** Who makes final whatever has no order of its own: owners or a committee, a notary as one option. */
  readonly finality: SettlementPolicy
  /** At which topic the ledger stands (default: `ledger`), or `/`: then the whole log is its. */
  readonly domain?: string
  /**
   * Who makes the ledger domain final when it is not `finality`. A `SequencePolicy` (`sequencerPolicy`,
   * `bftPolicy`, `crashQuorumPolicy`) also puts the domain on the `settled-sequence` lane: its order is
   * then the one its members certify and no longer the order of the entries' own times.
   */
  readonly ledgerFinality?: SettlementPolicy | SequencePolicy
  /**
   * Who makes the log's authority domain final when it is not `finality`. Nothing settles on the
   * `settled-sequence` lane before the authority is final past it, so there these should be the
   * ledger's members, with a short wait (`quietMs`).
   */
  readonly authorityFinality?: SettlementPolicy
  /**
   * Whose keys change who governs and who orders, by a step of the log (Chronolog's AUTHORITY_MODEL §2.11). Default: the creator's device alone,
   * which is not enough for one: an owner names a passkey or a recovery code beside it, or nobody can ever replace a lost orderer.
   * With `governedBy(devices)` nobody owns the log. Once the ledger is bound (`bind`), more than two thirds of these, each person once,
   * must agree to another program, other rules, and to who enters the log, writes or leaves (`GATED`; `propose`), and to who votes
   * and who orders (`proposeStep`). Whoever made the log can do none of it alone.
   */
  readonly signers?: Parameters<typeof buildLogGenesis>[0]['signers']
  /** What other topics of the log set, by their names: such as a second ledger (`ledgerSettings`), or documents that only some can read. */
  readonly settings?: Readonly<Record<string, TopicOptions>>
  readonly initialAuthority?: readonly AuthorityAssertion[]
  /** Who lets people in by confirming whose account a device is (`letIn`), without anybody's vote. They can do nothing else. */
  readonly confirms?: readonly Confirms[]
  /** What the page grants from its start besides the creator's ownership (default: nothing, by invitation only). */
  readonly grants?: Parameters<typeof buildLogGenesis>[0]['grants']
}

/** Somebody who confirms accounts: their key (hex), and how many accounts they may let in until when. Then those who govern invite anew. So whoever makes people up soon comes to an end. */
export interface Confirms { readonly key: string; readonly most: number; readonly untilMs: number }

/**
 * What the device `deviceHex` (its public key) of the person `accountId` enters to come into the log, signed by somebody who `confirms` accounts. Each device of a person comes in
 * by one of its own, and all of them count as one account. It holds until `untilMs`.
 */
export function letIn(confirms: LogIdentity, { logId, deviceHex, accountId, nowMs, untilMs }: { readonly logId: string; readonly deviceHex: string; readonly accountId: string; readonly nowMs: number; readonly untilMs: number }): AuthorityAssertion[] {
  const inviteId = inviteIdOf(confirms.publicKeyHex), body = { logId, deviceHex, accountId, issuedAtMs: nowMs, expiresAtMs: untilMs, inviteId }
  return [{ relation: 'join', accountId, issuerHex: confirms.publicKeyHex, issuedAtMs: nowMs, expiresAtMs: untilMs, inviteId, signatureHex: signJoinAttestation(confirms.signingSeed, body) },
    { relation: 'redeem', inviteId, signatureHex: signInviteRedeem(confirms.signingSeed, { logId, inviteId, deviceHex }) }]
}

const byMembers = (policy: SettlementPolicy | undefined) => typeof policy === 'object' && policy.signers.present !== undefined

/** A page log with a place for a ledger, which its owner binds next (`LedgerSession.bind`), and what else `settings` say. */
export function createLedgerLog(options: LedgerLogOptions) {
  const voted = byMembers(options.authorityFinality), finality = options.ledgerFinality ?? options.finality, orders = [...SEQUENCE_REGISTRY]
  // Chronolog's genesis registers the order that the ledger starts with, and only that one. With all of them it can go over to another later: one orderer to a committee
  const others = orders.filter(([name]) => !(isSequencePolicy(finality) && finality.kind === name)).map(([name, entry]) => ({ relation: 'registry_entry' as const, at: '/', name, ...entry }))
  const confirms = options.confirms ?? [], invited = confirms.map(c => ({ relation: 'invite' as const, publicKeyHex: c.key, role: voted ? VOTER : 'writer', maxUses: c.most, expiresAtMs: c.untilMs }))
  const more = [...options.initialAuthority ?? [], ...invited], made = buildLogGenesis({ creator: options.creator, createdAtMs: options.createdAtMs, finality: options.authorityFinality ?? options.finality,
    grants: options.grants ?? [], trustedIssuers: confirms.map(c => c.key), ...(options.signers && { signers: options.signers }),
    // What may be used only gets less on the way down as well, so the root allows every order that the ledger may go over to
    settings: { ...options.settings, ...ledgerSettings(finality, { domain: options.domain ?? LEDGER_DOMAIN, root: { order: options.finality, allows: [...STANDARD_USES, ...orders.map(([name]) => name)].sort(), ...options.settings?.['/'] } }) },
    initialAuthority: [...others, ...voted ? [{ relation: 'role' as const, name: VOTER, label: 'Voter', caps: ['read', 'write', 'anchor'] as const }] : more] })
  if (!voted || !more.length) return made
  // A role can be given from the entry after the one that defines it
  return { ...made, entries: [...made.entries, createAuthorityEntry({ logId: made.genesis.logId, author: options.creator, authorTimeMs: options.createdAtMs + 1, assertions: more })] }
}

export interface LedgerSessionOptions {
  readonly genesis: DomainLogGenesis
  readonly identity: LogIdentity
  /** For whoever orders the ledger: the key that does it and nothing else (`Orderer.orders`), and the journal of all it signed. Without a journal it cannot take a seat (`takeSeat`). */
  readonly orderingKey?: SessionOptions['orderingKey']
  readonly signing?: SessionOptions['signing']
  /** How long whoever takes the order over from others gathers what those had settled, before their own first batch (default: ten minutes). */
  readonly gatherMs?: SessionOptions['gatherMs']
  readonly now?: () => number
  /** How it waits for other voters, for who gives a `now` that isn't the system's. */
  readonly after?: SessionOptions['after']
  readonly domain?: string
  /** The kit's `account` (`loadContract`), for whoever reviews with a `Wallet` what such accounts are asked. */
  readonly accountProgram?: Uint8Array
  readonly termsProgram?: Uint8Array
  /** Where the replica keeps what it holds, to go on from there when it is opened again (default: only in memory). */
  readonly store?: BytesStore
  /** Content this replica is given with it, such as the ledger's program and its genesis. What it lacks it asks linked peers for, and waits with the entries until it has it. */
  readonly content?: readonly Uint8Array[]
}

/** A replica this process holds itself; its peers get the entry when someone reconciles. */
const hostless = (session: LogSession, genesis: DomainLogGenesis, cas: ContentAddressedStore): LedgerHost => ({
  session, genesis, cas,
  async write(topic, { payload, content }, { commandId, ...write }) {
    const own = await session.ownEntryFor(commandId)
    const factId = own?.entry.id ?? (await session.authorCommand({ topic, command: TRANSITION, input: payload, content, ...write, request: { id: commandId }, approved: true })).factId
    await session.foldsHeld()
    return factId
  },
})

/** Open a replica. */
export async function openLedger({ genesis, identity, domain = LEDGER_DOMAIN, content = [], ...options }: LedgerSessionOptions): Promise<LedgerSession> {
  const cas = new ContentAddressedStore({ store: options.store ?? new MemoryBytesStore() })
  // The content goes in first: a replica opened again folds what it holds at once
  for (const bytes of content) await putGenesis(cas, bytes)
  const { now, after, store, orderingKey, gatherMs, signing, accountProgram, termsProgram } = options
  const session = await LogSession.open({ logId: genesis.logId, genesis, identity, engine: loadCommitteeEngine, modules: { cas, sandbox: createInProcessSandbox({ builtins: createBuiltinRuntime({}) }) },
    ...(now && { now }), ...(after && { after }), ...(store && { store }), ...(orderingKey && { orderingKey }), ...(gatherMs !== undefined && { gatherMs }), ...(signing && { signing }) })
  return LedgerSession.over(hostless(session, genesis, cas), { domain, ...(accountProgram && { accountProgram }), ...(termsProgram && { termsProgram }) })
}

/**
 * Start a fresh replica of the ledger domain from `source`'s checkpoint instead of its history: `source` exports the domain's
 * final state (`exportCheckpoint`), `signers` say that it is so (replicas of those who sign the log's states, its owners by default),
 * and the bundle goes to the new replica with the log's authority, against which it checks who may say that. It takes the state
 * only if enough of them did, and gets later entries by `reconcilePeerSessions` as usual.
 *
 * The first parts of the state and the program that the log binds go along. A reader fetches the parts it looks at later from a host or a linked peer,
 * so the new replica needs a link to one that has them (`PeerFactLink`).
 */
export async function installLedgerCheckpoint(
  source: LedgerSession,
  target: LedgerSession,
  signers: readonly LedgerSession[] = [source],
): Promise<Awaited<ReturnType<LogSession['installCheckpoints']>> & { readonly checkpoint: BootCheckpoint; readonly bundle: Uint8Array }> {
  const bundle = await source.exportCheckpoint()
  if (!bundle) throw new Error('CHECKPOINT_NOT_FINAL')
  const said = (await Promise.all(signers.map(s => s.session.signCheckpoint(bundle.base)))).filter(c => c !== null), [first] = said
  if (!first) throw new Error('CHECKPOINT_UNSIGNED: none of these signs the states of this log')
  const authority = await historyOf(source.session, AUTHORITY_DOMAIN)
  if (!authority) throw new Error('CHECKPOINT_AUTHORITY_HISTORY_MISSING')
  await takeHistory(target.session, AUTHORITY_DOMAIN, authority)
  const along = [...bundle.first, ...bundle.programs].map(encoded => ({ hash: hashCasNode(encoded), bytes: encoded, partition: 'public' as const }))
  await target.cas.putManyVerified(along)
  const checkpoint: BootCheckpoint = { ...first, votes: said.flatMap(c => c.votes), bundle: { roots: [], refs: [], first: bundle.first.map(hashCasNode), programs: bundle.programs.map(hashCasNode) } }, bytes = encodeCheckpointBundle(bundle)
  return { ...await target.session.installCheckpoints([{ checkpoint, bundle: bytes }]), checkpoint, bundle: bytes }
}

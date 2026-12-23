/**
 * A ledger's history as one file, and the replica somebody makes from it who was never a member, belongs to
 * no committee and believes none: they run every fact again and come to the final state themselves.
 */
import {
  AUTHORITY_DOMAIN, createLogIdentity, decodeKernelCbor, domainLabel, encodeKernelCbor,
  type AnchorStatement, type DomainLogGenesis, type SequenceCertificate, type SignedFact,
} from '@chronolog/peer-session'
import { ContentAddressedStore, decodeCasNode, MemoryBytesStore } from '@chronolog/peer-session/kernel'
import type { LedgerSession } from './ledger-session.js'
import { openLedger } from './replica.js'

const FORMAT = 'chronolog-ledger/record/v1'
interface DomainRecord { readonly facts: readonly SignedFact[]; readonly anchors: readonly AnchorStatement[]; readonly certificates: readonly SequenceCertificate[] }
interface LedgerRecord {
  readonly format: typeof FORMAT
  readonly genesis: DomainLogGenesis
  readonly domains: Readonly<Record<string, DomainRecord>>
  /** What the ledger's bindings name, in its parts by their hashes: every program it had, and what it started from. */
  readonly content: Readonly<Record<string, Uint8Array>>
}

/**
 * What a replica holds of its ledger and of the log's authority: the genesis, every signed fact and what makes
 * them final. Whoever gets it reads all of the ledger. The log's other domains, such as its documents, stay out,
 * but for one case: where guests may write, Chronolog limits them over all public domains ordered by author time
 * together, so a ledger that is one of those cannot be decided without the others, and they come along.
 * A replica that started from a checkpoint does not hold it all and refuses.
 */
export async function exportRecord(ledger: LedgerSession): Promise<Uint8Array> {
  const { session, genesis } = ledger, domains: Record<string, DomainRecord> = {}
  const shared = (domain: string) => !session.onSequenceLane(domain) && domainLabel(session.domains.find(d => d.domain === domain)!) === 'public'
  const others = session.authority?.everTookGuests() && shared(ledger.domain)
    ? session.domains.map(d => d.domain).filter(d => d !== AUTHORITY_DOMAIN && d !== ledger.domain && shared(d)) : []
  for (const domain of [AUTHORITY_DOMAIN, ledger.domain, ...others]) {
    await session.holdEarlier(domain)
    const facts = session.heldFacts(domain)
    if (!facts) throw new Error('RECORD_HISTORY_MISSING')
    domains[domain] = { facts, anchors: session.anchorStatements(domain), certificates: session.onSequenceLane(domain) ? session.sequenceCertificates(domain) : [] }
  }
  const content = Object.fromEntries((await boundContent(ledger)).map(({ hash, bytes }) => [hash, bytes]))
  return encodeKernelCbor({ format: FORMAT, genesis, domains, content } satisfies LedgerRecord)
}

/**
 * What the ledger's bindings name, in all its parts: every program it had, and what it started from. `collectSubgraph`
 * leaves out what it lacks or what passes its bounds, so completeness is checked here.
 */
async function boundContent({ session, cas, domain }: LedgerSession) {
  const roots = session.authority!.replacedBindings(domain).flatMap(b => [b.module, ...(typeof b.initialState === 'string' ? [b.initialState] : [])]).map(ref => ref.slice('cas:sha256-'.length))
  const nodes = await cas.collectSubgraph([...new Set(roots)], { allowedPartition: 'public', maxNodes: 1 << 20, maxBytes: 256 << 20 }), held = new Set(nodes.map(n => n.hash))
  if (![...roots, ...nodes.flatMap(n => decodeCasNode(n.bytes).links)].every(h => held.has(h))) throw new Error('RECORD_CONTENT_MISSING')
  return nodes
}

/**
 * The ledger of log `logId`, run from its record alone. Nothing in the record is believed: the genesis must be
 * the one `logId` names, signatures, roles and finality are checked as in any replica, and every transition is
 * run by the program that the log bound for it. Read what it came to with `readFinal` and `finalState`; the latter also says
 * whether a state some committee signed is the true one. A record can leave out the latest facts, so it shows
 * a final state and not that there is no later one. The replica belongs to nobody and cannot write.
 */
export async function replayRecord(record: Uint8Array, options: {
  readonly logId: string; readonly domain?: string; readonly now?: () => number
}): Promise<LedgerSession> {
  const read = decodeKernelCbor(record) as LedgerRecord | null
  if (read?.format !== FORMAT || !read.genesis || !read.domains || !read.content) throw new TypeError('RECORD_INVALID')
  if (read.genesis.logId !== options.logId) throw new Error('RECORD_OTHER_LOG')
  const { logId: _, ...open } = options, store = new MemoryBytesStore()
  await new ContentAddressedStore({ store }).putManyVerified(Object.entries(read.content).map(([hash, bytes]) => ({ hash, bytes, partition: 'public' })))
  const ledger = await openLedger({ genesis: read.genesis, identity: createLogIdentity(), store, ...open })
  const others = ledger.session.domains.map(d => d.domain).filter(d => d !== AUTHORITY_DOMAIN && d !== ledger.domain && read.domains[d])
  // The ledger last: what decides it is there then
  for (const domain of [AUTHORITY_DOMAIN, ...others, ledger.domain]) {
    const held = read.domains[domain]
    if (!held) throw new TypeError('RECORD_INVALID')
    await ledger.session.ingestPeerFacts(domain, held.facts)
    await ledger.session.ingestPeerAnchors(domain, held.anchors)
    if (held.certificates.length) await ledger.session.ingestCertificates(held.certificates)
  }
  return ledger
}

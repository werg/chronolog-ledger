/**
 * A ledger's history as one file, and the replica somebody makes from it who was never a member, belongs to
 * no committee and believes none: they run every entry again and come to the final state themselves.
 */
import { AUTHORITY_DOMAIN, contentOf as declaredBy, createLogIdentity, decodeKernelCbor, domainLabel, encodeKernelCbor, type DomainLogGenesis } from '@chronolog/peer-session'
import { ContentAddressedStore, decodeCasNode, MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { fromHex, RulesConfig, toHex } from '@chronolog-ledger/core'
import { historyOf, takeHistory, type DomainHistory } from './history.js'
import type { LedgerSession } from './ledger-session.js'
import { openLedger } from './replica.js'

const FORMAT = 'chronolog-ledger/record/v2'
interface LedgerRecord {
  readonly format: typeof FORMAT
  readonly genesis: DomainLogGenesis
  readonly domains: Readonly<Record<string, DomainHistory>>
  /** What the ledger was run with, in its parts by their hashes: all its programs, and what it started from. */
  readonly content: Readonly<Record<string, Uint8Array>>
}

/**
 * What a replica holds of its ledger and of the log's authority: the genesis, every signed entry and what makes
 * them final. Whoever gets it reads all of the ledger. The log's other domains, such as its documents, stay out.
 * A replica that started from a checkpoint does not hold it all and refuses. So does one of a private ledger: only the key of its readers
 * opens what is in there, and that key would open more than the ledger.
 */
export async function exportRecord(ledger: LedgerSession): Promise<Uint8Array> {
  const { session, genesis } = ledger, domains: Record<string, DomainHistory> = {}
  if (domainLabel(session.peerDomain(ledger.domain)) !== 'public') throw new Error('RECORD_PRIVATE')
  for (const domain of [AUTHORITY_DOMAIN, ledger.domain]) {
    const history = await historyOf(session, domain)
    if (!history) throw new Error('RECORD_HISTORY_MISSING')
    domains[domain] = history
  }
  const content = Object.fromEntries((await contentOf(ledger, domains[ledger.domain]!)).map(({ hash, bytes }) => [hash, bytes]))
  return encodeKernelCbor({ format: FORMAT, genesis, domains, content } satisfies LedgerRecord)
}

/**
 * All parts of the programs and data that the ledger was run with: every one of its own that it had, what it started from, and what its contracts and its entries name. `collectSubgraph`
 * leaves out what it lacks or what passes its bounds, so completeness is checked here.
 */
async function contentOf(ledger: LedgerSession, { entries }: DomainHistory) {
  const { session, cas, domain } = ledger, bindings = session.authority!.replacedBindings(domain)
  const bound = bindings.flatMap(b => [b.module, ...(typeof b.initialState === 'string' ? [b.initialState] : [])]).map(ref => ref.slice('cas:sha256-'.length))
  const books = bindings.map(b => toHex(RulesConfig.decode(fromHex((b.config as { readonly program: string }).program)).book))
  const roots = [...bound, ...books, ...(await ledger.contracts()).values(), ...entries.flatMap(entry => declaredBy({ label: 'public', entry }))]
  const nodes = await cas.collectSubgraph([...new Set(roots)], { allowedPartition: 'public', maxNodes: 1 << 20, maxBytes: 256 << 20 }), held = new Set(nodes.map(n => n.hash))
  if (![...roots, ...nodes.flatMap(n => decodeCasNode(n.bytes).links)].every(h => held.has(h))) throw new Error('RECORD_CONTENT_MISSING')
  return nodes
}

/**
 * The ledger of log `logId`, run from its record alone. Nothing in the record is believed: the genesis must be
 * the one `logId` names, signatures, roles and finality are checked as in any replica, and every entry is
 * run by the programs that the log bound for it. Read what it came to with `readFinal` and `finalState`; the latter also says
 * whether a state some committee signed is the true one. A record can leave out the latest entries, so it shows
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
  // The ledger last: what decides it is there then
  for (const domain of [AUTHORITY_DOMAIN, ledger.domain]) {
    const held = read.domains[domain]
    if (!held) throw new TypeError('RECORD_INVALID')
    await takeHistory(ledger.session, domain, held)
  }
  return ledger
}

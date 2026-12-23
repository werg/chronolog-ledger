/**
 * A ledger's history as one file, and the replica somebody makes from it who was never a member, belongs to
 * no committee and believes none: they run every fact again and come to the final state themselves.
 */
import {
  AUTHORITY_DOMAIN, createLogIdentity, decodeKernelCbor, domainLabel, encodeKernelCbor,
  type AnchorStatement, type DomainLogGenesis, type SequenceCertificate, type SignedFact,
} from '@chronolog/peer-session'
import type { LedgerContent, LedgerSession } from './ledger-session.js'
import { openLedger } from './replica.js'

const FORMAT = 'chronolog-ledger/record/v1'
interface DomainRecord { readonly facts: readonly SignedFact[]; readonly anchors: readonly AnchorStatement[]; readonly certificates: readonly SequenceCertificate[] }
interface LedgerRecord { readonly format: typeof FORMAT; readonly genesis: DomainLogGenesis; readonly domains: Readonly<Record<string, DomainRecord>> }

/**
 * What a replica holds of its ledger and of the log's authority: the genesis, every signed fact and what makes
 * them final. Whoever gets it reads all of the ledger. The log's other domains, such as its documents, stay out,
 * but for one case: where guests may write, Chronolog limits them over all public domains ordered by author time
 * together, so a ledger that is one of those cannot be decided without the others, and they come along.
 * A replica that started from a checkpoint does not hold it all and refuses.
 */
export function exportRecord(ledger: LedgerSession): Uint8Array {
  const { session, genesis } = ledger, domains: Record<string, DomainRecord> = {}
  const shared = (domain: string) => !session.onSequenceLane(domain) && domainLabel(session.domains.find(d => d.domain === domain)!) === 'public'
  const others = session.authority?.everTookGuests() && shared(ledger.domain)
    ? session.domains.map(d => d.domain).filter(d => d !== AUTHORITY_DOMAIN && d !== ledger.domain && shared(d)) : []
  for (const domain of [AUTHORITY_DOMAIN, ledger.domain, ...others]) {
    const facts = session.heldFacts(domain)
    if (!facts) throw new Error('RECORD_HISTORY_MISSING')
    domains[domain] = { facts, anchors: session.anchorStatements(domain), certificates: session.onSequenceLane(domain) ? session.sequenceCertificates(domain) : [] }
  }
  return encodeKernelCbor({ format: FORMAT, genesis, domains } satisfies LedgerRecord)
}

/**
 * The ledger of log `logId`, run from its record alone. Nothing in the record is believed: the genesis must be
 * the one `logId` names, signatures, roles and finality are checked as in any replica, and every transition is
 * run by the rules this program has. Read what it came to with `readFinal` and `finalState`; the latter also says
 * whether a state some committee signed is the true one. A record can leave out the latest facts, so it shows
 * a final state and not that there is no later one. The replica belongs to nobody and cannot write.
 */
export async function replayRecord(record: Uint8Array, options: {
  readonly logId: string; readonly domain?: string; readonly now?: () => number; readonly content?: LedgerContent
}): Promise<LedgerSession> {
  const read = decodeKernelCbor(record) as LedgerRecord | null
  if (read?.format !== FORMAT || !read.genesis || !read.domains) throw new TypeError('RECORD_INVALID')
  if (read.genesis.logId !== options.logId) throw new Error('RECORD_OTHER_LOG')
  const { logId: _, ...open } = options, ledger = await openLedger({ genesis: read.genesis, identity: createLogIdentity(), ...open })
  const others = ledger.session.domains.map(d => d.domain).filter(d => d !== AUTHORITY_DOMAIN && d !== ledger.domain && read.domains[d])
  // The ledger last: what decides it is there then
  for (const domain of [AUTHORITY_DOMAIN, ...others, ledger.domain]) {
    const held = read.domains[domain]
    if (!held) throw new TypeError('RECORD_INVALID')
    await ledger.session.ingestPeerFacts(domain, held.facts)
    await ledger.session.ingestPeerAnchors(domain, held.anchors)
    if (held.certificates.length) await ledger.session.ingestCertificates(held.certificates)
  }
  ledger.requireRegistered()
  return ledger
}

import type { LogSession, SequenceCertificate, WholeKey } from '@chronolog/peer-session'

/** All that a replica holds of one domain, as every reader of the log gets it: a private domain's entries sealed. */
export interface DomainHistory {
  readonly entries: readonly Uint8Array[]
  readonly votes: readonly Uint8Array[]
  readonly certificates: readonly SequenceCertificate[]
  /** The whole keys of all who signed them. */
  readonly keys: readonly WholeKey[]
}

/** Null where the replica lacks the beginning, since it started from a checkpoint. */
export async function historyOf(session: LogSession, domain: string): Promise<DomainHistory | null> {
  await session.holdEarlier(domain)
  if (!session.heldEntries(domain)) return null
  const given = await session.peerEntries(domain, session.peerItems(domain).map(i => i.id)), votes = session.peerVotes(domain, session.peerVoteItems(domain).map(i => i.id))
  return { entries: given.entries.map(e => e.entry), votes, keys: [...given.keys, ...session.signersKeys(votes)], certificates: session.onSequenceLane(domain) ? session.sequenceCertificates(domain) : [] }
}
/** Each part is checked as if anybody had sent it. */
export async function takeHistory(session: LogSession, domain: string, { entries, votes, certificates, keys }: DomainHistory): Promise<void> {
  await session.ingestPeerEntries(domain, entries, { keys })
  await session.ingestPeerVotes(domain, votes, { keys })
  if (certificates.length) await session.ingestCertificates(certificates)
}

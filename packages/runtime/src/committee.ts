import { joinCommittee, type CommitteeMember as Seat, type CommitteeMemberOptions } from '@chronolog/peer-session/committee'
import { loadCommitteeEngine } from '@chronolog/peer-session/native'
import type { LedgerSession } from './ledger-session.js'

export type SeatOptions = Omit<CommitteeMemberOptions, 'domain' | 'engine'>
export type { Seat }

/**
 * Take the seat of this replica's ordering key in the committee that orders its ledger (`replicated`, `consensus`), and in
 * every later one that key is in. What it votes for stands in the replica's journal first (`LedgerSessionOptions.signing`), which must outlast the
 * process: a member that forgets could vote twice at one height. A single orderer has no seat: it settles by `runMember` alone. Node only.
 */
export const takeSeat = (ledger: LedgerSession, options: SeatOptions = {}): Promise<Seat> =>
  joinCommittee(ledger.session, { ...options, domain: ledger.domain, engine: loadCommitteeEngine })

/**
 * Do what this replica owes as a signer or orderer whenever it falls due: vote on entries, and settle batches as the one orderer. For replicas this process holds itself; an app's
 * session does it on its own. Returns the way to stop.
 */
export function runMember(ledger: LedgerSession, options: { readonly now?: () => number; readonly onError?: (error: unknown) => void } = {}): () => Promise<void> {
  const { session } = ledger, now = options.now ?? Date.now
  let timer: ReturnType<typeof setTimeout> | undefined, stopped = false, running: Promise<void> | null = null, again = false, rightsAt = now()
  const run = async () => {
    try {
      await session.publishVotes()
      await session.publishBatches()
      // Where a ledger gives members a share, they show it by the log's list of them, which its signers sign
      rightsAt = now() + (await session.signRights() ?? RIGHTS_MS)
    } catch (error) {
      rightsAt = now() + RIGHTS_MS
      if (!stopped) options.onError?.(error)
    }
  }
  const work = () => {
    clearTimeout(timer)
    if (stopped) return
    if (running) { again = true; return }
    running = run().finally(() => {
      running = null
      if (again) { again = false; work() } else plan()
    })
  }
  const plan = () => {
    clearTimeout(timer)
    if (stopped || running) return
    const due = Math.min(session.nextVoteDueAt() ?? rightsAt, rightsAt)
    timer = setTimeout(work, Math.min(Math.max(due - now(), MIN_WAIT_MS), 2 ** 31 - 1))
  }
  const off = [session.onChange(plan), session.onSequence(plan)]
  plan()
  return async () => {
    stopped = true
    clearTimeout(timer)
    for (const f of off) f()
    await running
  }
}
/** A log that nobody writes to is looked after too, so that its members can show their seats. The signers sign once a day. */
const RIGHTS_MS = 3_600_000
/** What is due now waits this long, so that entries that come together are signed together. */
const MIN_WAIT_MS = 5

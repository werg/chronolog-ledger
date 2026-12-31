import { joinCommittee, type CommitteeMember as Seat, type CommitteeMemberOptions } from '@chronolog/peer-session/committee'
import { loadCommitteeEngine } from '@chronolog/peer-session/native'
import type { LedgerSession } from './ledger-session.js'
import { restAfter, wakeAt } from './wake.js'

export type SeatOptions = Omit<CommitteeMemberOptions, 'domain' | 'engine'>
export type { Seat }

/**
 * Take the seat of this replica's ordering key in the committee that orders its ledger (`agreed`, with several), and in
 * every later one that key is in. What it votes for stands in the replica's journal first (`LedgerSessionOptions.signing`), which must outlast the
 * process: a member that forgets could vote twice at one height. A single orderer has no seat: it settles by `runMember` alone. Node only.
 */
export const takeSeat = (ledger: LedgerSession, options: SeatOptions = {}): Promise<Seat> =>
  joinCommittee(ledger.session, { ...options, domain: ledger.domain, engine: loadCommitteeEngine })

/**
 * Do what this replica owes as a signer or orderer whenever it falls due: vote on entries, settle batches as the one orderer, and carry out changes of the rules whose notice is over. For replicas this process holds itself; an app's
 * session does it on its own. Returns the way to stop.
 */
export function runMember(ledger: LedgerSession, options: { readonly now?: () => number; readonly onError?: (error: unknown) => void } = {}): () => Promise<void> {
  const { session } = ledger, now = options.now ?? Date.now
  let timer: ReturnType<typeof setTimeout> | undefined, wakesAt: number | null = null, stopped = false, looking: Promise<void> | null = null, rightsAt = now(), vain = 0, restsUntil = 0
  /** When each change that waits is to be carried out: once its notice is over, and an hour after each time that it couldn't be. */
  const again = new Map<string, number>()
  const changes = () => ledger.rulesStand.waiting.map(({ id, dueMs }) => ({ id, atMs: again.get(id) ?? dueMs }))
  const due = () => Math.min(session.nextVoteDueAt() ?? rightsAt, rightsAt, ...changes().map(c => c.atMs))
  /** Each of its duties by itself: one that can't be done holds up none of the others. */
  const trying = async <T>(duty: () => Promise<T>): Promise<T | null> => {
    try { return await duty() } catch (error) {
      if (!stopped) options.onError?.(error)
      return null
    }
  }
  const look = async () => {
    const votes = await trying(() => session.publishVotes()), batches = await trying(() => session.publishBatches())
    const active = changes(), activeIds = new Set(active.map(c => c.id))
    for (const id of again.keys()) if (!activeIds.has(id)) again.delete(id)
    for (const { id, atMs } of active) if (atMs <= now()) {
      again.set(id, now() + CHANGE_MS)
      await trying(() => ledger.carryOut(id))
    }
    // Where a ledger gives members a share, they show it by the log's list of them, which its signers sign
    rightsAt = now() + (await trying(() => session.signRights()) ?? RIGHTS_MS)
    vain = votes?.length || batches?.length || due() > now() ? 0 : vain + 1
    restsUntil = restAfter(vain, now(), MIN_WAIT_MS, MOST_REST_MS)
  }
  const plan = () => {
    if (stopped || looking) return
    const at = wakeAt(due(), now(), wakesAt, restsUntil, MIN_WAIT_MS)
    if (at === wakesAt) return
    clearTimeout(timer)
    wakesAt = at
    timer = setTimeout(() => {
      wakesAt = null
      looking = look().finally(() => { looking = null; plan() })
    }, Math.min(at - now(), 2 ** 31 - 1))
  }
  const off = [session.onChange(plan), session.onSequence(plan)]
  plan()
  return async () => {
    stopped = true
    clearTimeout(timer)
    for (const f of off) f()
    await looking
  }
}
/** A log that nobody writes to is looked after too, so that its members can show their seats. The signers sign once a day. */
const RIGHTS_MS = 3_600_000
const CHANGE_MS = 3_600_000
/** What is due now waits this long, so that entries that come together are signed together. */
const MIN_WAIT_MS = 5
/** What was due and couldn't be done, as with a full disk, is tried again after 10 ms, 20 ms and so on, and in the end this often. */
const MOST_REST_MS = 5_000

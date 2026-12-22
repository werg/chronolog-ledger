import { readFile } from 'node:fs/promises'
import { createRequire } from 'node:module'
import { joinCommittee, type CommitteeMember as Seat, type CommitteeMemberOptions } from '@chronolog/peer-session'
import { PROTOCOL_ENGINE_MANIFESTS } from '@chronolog/materializer/protocol-artifacts'
import { createWasiProtocolEngine } from '@chronolog/materializer/protocol-wasi'
import type { LedgerSession } from './ledger-session.js'

export type SeatOptions = Omit<CommitteeMemberOptions, 'domain' | 'engine'>
export type { Seat }

/**
 * Take this replica's seat in the committee that orders its ledger (`replicated`, `consensus`), and in
 * every later one its key is in. `store` keeps what the member voted for: it must outlast the process,
 * because a member that forgets could vote twice at one height. `create` starts it, once per key.
 * A single orderer has no seat: it settles by `runMember` alone. Node only.
 */
export const takeSeat = (ledger: LedgerSession, options: SeatOptions): Promise<Seat> =>
  joinCommittee(ledger.session, { ...options, domain: ledger.domain, engine: committeeEngine })

const engines = new Map<string, ReturnType<typeof createWasiProtocolEngine>>()
/** Chronolog's consensus engine (Malachite or Raft in one wasm), checked against its pinned manifest. */
function committeeEngine(kind: 'bft-qc' | 'crash-quorum') {
  let engine = engines.get(kind)
  if (!engine) {
    engine = readFile(createRequire(import.meta.url).resolve('@chronolog/materializer/engine.wasm'))
      .then(bytes => createWasiProtocolEngine({ bytes: new Uint8Array(bytes), manifest: PROTOCOL_ENGINE_MANIFESTS[kind === 'bft-qc' ? 'bft' : 'raft'] }))
    engines.set(kind, engine)
  }
  return engine
}

/**
 * Do what this replica owes as a signer or orderer whenever it falls due: list and close facts
 * (anchors), and settle batches as the one orderer. For replicas this process holds itself; an app's
 * session does it on its own. Returns the way to stop.
 */
export function runMember(ledger: LedgerSession, options: { readonly now?: () => number; readonly onError?: (error: unknown) => void } = {}): () => Promise<void> {
  const { session } = ledger, now = options.now ?? Date.now
  let timer: ReturnType<typeof setTimeout> | undefined, stopped = false, running: Promise<void> | null = null, again = false
  const run = async () => {
    try {
      await session.publishAnchors()
      await session.publishBatches()
    } catch (error) { if (!stopped) options.onError?.(error) }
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
    const due = session.nextAnchorDueAt()
    if (due !== null) timer = setTimeout(work, Math.min(Math.max(due - now(), MIN_WAIT_MS), 2 ** 31 - 1))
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
/** What is due now waits this long, so that facts that come together are signed together. */
const MIN_WAIT_MS = 5

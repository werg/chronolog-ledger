/**
 * Replicas of ledgers linked in one process, for tests, examples and measurements: standing links
 * between them that can be cut, over a clock that moves only when told to.
 */
import { AUTHORITY_DOMAIN, type WholeKey } from '@chronolog/peer-session'
import { PeerFactLink } from '@chronolog/peer-session/testing'
import type { Bytes32, GenesisForm } from '@chronolog-ledger/core'
import { asset, byRight, draw, escrow, ESCROW_RIGHTS, idOf, pay, signDrawn, type Asset, type IntentPlan, type LedgerId, type SignedEntry, type Signer, type Contract } from '@chronolog-ledger/kit'
import { program } from '@chronolog-ledger/kit/testing'
import { takeSeat, type Seat, type SeatOptions } from './committee.js'
import type { LedgerSession, Write } from './ledger-session.js'

/** The deal of a plan, drawn up and signed for this ledger. `signers`: whoever else has to sign it. */
export const signed = async (on: LedgerSession, plan: IntentPlan, signers: readonly Signer[] = []): Promise<SignedEntry> => {
  const terms = await on.terms()
  return signDrawn(terms, await draw(terms, plan, below => on.needs(below)), signers)
}
/** Enter what whoever has this replica agreed to unseen, as tests, demos and measurements do. An app shows it to them first (`Wallet`). */
export const enter = (on: LedgerSession, entry: SignedEntry, write: Omit<Write, 'approved'>) => on.submit(entry, { ...write, approved: idOf(entry) })
/** The contract that ask `i` of an entry asks, such as one that begins there. */
export const beginning = (entry: SignedEntry, i = 0): Contract => {
  const { at, program } = entry.deal.asks[i]!
  return { at, program }
}

/** What a test's ledger starts from. The programs that its people use go along with it: `bind({ ...programs, contracts }, genesisOf(start))`. */
export interface Start {
  readonly contracts?: readonly Uint8Array[]
  readonly assets?: readonly Asset[]
  readonly accounts?: NonNullable<GenesisForm['accounts']>
}
/** What a genesis says of an asset; its id follows from this and the log. */
const inGenesis = ({ definition: { issuerPrincipalId, kind, salt, displayDecimals, freezer, mintedBy, maxSupply, metadataDigest } }: Asset): NonNullable<GenesisForm['resources']>[number] =>
  ({ issuer: issuerPrincipalId, kind, salt, displayDecimals, freezer, mintedBy, maxSupply, metadataDigest })
export const genesisOf = ({ assets = [], accounts = [] }: Start): GenesisForm => ({ resources: assets.map(inGenesis), accounts })

/** The buyer's dollars, for so many purchases at 100, and what the two do with one: its money lies in an escrow (`escrow`) that knows the hash of what they agreed on. */
export function purchase(ledger: LedgerId, buyer: Signer, seller: Signer, { purchases = 1, deadlineMs }: { readonly purchases?: number; readonly deadlineMs: bigint }) {
  const usd = asset(ledger, buyer.principalId, { name: 'TEST_USD', supply: 'fixed' }), price = { resourceId: usd.resourceId, amount: 100n }, account = program('account')
  const paid = (at: Contract, who: Signer, right: Bytes32, to: Signer): IntentPlan => pay({ from: byRight(at, { signers: [who.principalId] }, usd.resourceId, right), to: to.principalId, ...price })
  return {
    usd, price, buyer, seller, deadlineMs, program: account.id,
    start: { contracts: [account.bytes], assets: [usd], accounts: [{ owner: buyer.principalId, resourceId: usd.resourceId, amount: price.amount * BigInt(purchases) }] } satisfies Start,
    lock: (document: Bytes32): IntentPlan => escrow(account.id, buyer.principalId, { buyer: buyer.principalId, seller: seller.principalId, ...price, deadlineMs, document }),
    /** The buyer lets the seller have it, until the deadline. */
    release: (at: Contract): IntentPlan => paid(at, buyer, ESCROW_RIGHTS.release, seller),
    /** From the deadline on it goes back, on anybody's word. */
    expire: (at: Contract, by = buyer): IntentPlan => paid(at, by, ESCROW_RIGHTS.expire, buyer),
  }
}

/** One end of a reliable in-process lane; a frame arrives `delayMs` after it was sent, in order. */
export class FrameLane {
  private remote!: FrameLane
  private readonly queue: Uint8Array[] = []
  private wake: (() => void) | undefined
  private travelling = 0
  private constructor(private readonly delayMs: number) {}
  static pair(delayMs = 0): [FrameLane, FrameLane] {
    const a = new FrameLane(delayMs), b = new FrameLane(delayMs)
    a.remote = b
    b.remote = a
    return [a, b]
  }
  /** Frames on their way here or not taken yet. */
  get waiting() { return this.queue.length + this.travelling }
  async send(frame: Uint8Array): Promise<void> {
    const { remote } = this, copy = frame.slice()
    const arrive = () => { remote.queue.push(copy); remote.wake?.() }
    if (!this.delayMs) return arrive()
    remote.travelling++
    setTimeout(() => { remote.travelling--; arrive() }, this.delayMs)
  }
  async *frames(signal?: AbortSignal): AsyncIterable<Uint8Array> {
    const stop = () => this.wake?.()
    signal?.addEventListener('abort', stop, { once: true })
    try {
      while (!signal?.aborted) {
        const next = this.queue.shift()
        if (next) yield next
        else await new Promise<void>(resolve => { this.wake = resolve })
      }
    } finally { signal?.removeEventListener('abort', stop) }
  }
}

/** A computer's timers are no more exact than this. */
const TICK_MS = 10
/** A clock that moves only when told to; timers run as it passes them. */
export class ManualClock {
  private readonly timers = new Set<{ readonly at: number; readonly run: () => void }>()
  constructor(public t: number) {}
  readonly now = () => this.t
  readonly after = (ms: number, run: () => void) => {
    const timer = { at: this.t + ms, run }
    this.timers.add(timer)
    return () => { this.timers.delete(timer) }
  }
  /** When the next one is due. */
  due(): number { return Math.min(...[...this.timers].map(x => x.at)) }
  /** Go to the next moment by `until` that a timer is due and run all that are due then or right after (`TICK_MS`), so that none has heard what the others do; false when there is none. */
  next(until: number): boolean {
    const at = this.due()
    if (at > until) return false
    this.t = Math.max(this.t, Math.min(until, at + TICK_MS))
    for (const timer of [...this.timers].filter(x => x.at <= this.t).sort((a, b) => a.at - b.at)) if (this.timers.delete(timer)) timer.run()
    return true
  }
}

interface Link { readonly a: LedgerSession; readonly b: LedgerSession; readonly ends: readonly [PeerFactLink, PeerFactLink]; readonly lanes: readonly FrameLane[]; readonly stop: AbortController }

/** Entries, votes and certificates go on over `link` as they come, but for those that came by it. Returns the way to stop. */
export function tellNews(session: LedgerSession['session'], link: PeerFactLink): () => void {
  const off = [session.onPeerFacts(({ domain, copies, from }) => {
    if (from === link) return
    if (domain.startsWith(VOTES)) link.pushVotes(domain.slice(VOTES.length), copies); else link.push(domain, copies)
  }),
    session.onEvidence((domains, from) => { if (from !== link) for (const d of domains) link.pushEvidence(d) })]
  return () => { for (const f of off) f() }
}
/** Before the name of a domain: the one with the votes on it. */
const VOTES = 'votes/'

/** When the next of these owes a vote or a batch, but not before `from`: no two votes of one key have the same date. */
export const nextVote = (sessions: readonly LedgerSession['session'][], from: number): number => Math.max(from, Math.min(...sessions.map(s => s.nextVoteDueAt() ?? Infinity)))

/** Ledger replicas with a link between each pair that is not cut, and the committee seats some of them hold. */
export class LedgerNetwork {
  private links: Link[] = []
  private readonly seats = new Map<LedgerSession, Seat>()
  constructor(readonly clock: ManualClock) {}

  link(a: LedgerSession, b: LedgerSession): void {
    const lanes = FrameLane.pair(), stop = new AbortController(), reads = () => true
    const [ka, kb] = [a.session.identity.id, b.session.identity.id]
    // The lower key starts; two replicas of one key (a cloned member) are told apart by their order here
    const first = ka <= kb
    const ends = [
      new PeerFactLink({ session: a.session, lane: lanes[0], peerMayRead: reads, selfReads: reads, initiator: first, signal: stop.signal, peer: kb }),
      new PeerFactLink({ session: b.session, lane: lanes[1], peerMayRead: reads, selfReads: reads, initiator: !first, signal: stop.signal, peer: ka }),
    ] as const
    for (const [i, on] of [a, b].entries()) {
      const link = ends[i]!
      const stopNews = tellNews(on.session, link)
      stop.signal.addEventListener('abort', stopNews)
      link.start()
    }
    this.links.push({ a, b, ends, lanes, stop })
  }
  linkAll(...replicas: LedgerSession[]): void {
    replicas.forEach((a, i) => { for (const b of replicas.slice(i + 1)) this.link(a, b) })
  }
  /** Take a replica off the network; its seat keeps running, alone. */
  cut(replica: LedgerSession): void {
    this.links = this.links.filter(l => {
      if (l.a !== replica && l.b !== replica) return true
      l.stop.abort()
      return false
    })
  }

  async seat(replica: LedgerSession, options: Omit<SeatOptions, 'clock'> = {}): Promise<Seat> {
    const seat = await takeSeat(replica, { clock: this.clock, ...options })
    this.seats.set(replica, seat)
    return seat
  }
  /** Stop a replica's process: off the network, its seat closed. */
  async stop(replica: LedgerSession): Promise<void> {
    this.cut(replica)
    await this.seats.get(replica)?.close()
    this.seats.delete(replica)
  }

  /** Until nothing is on its way and no one is at work. */
  private async quiet(): Promise<void> {
    for (let calm = 0; calm < 3;) {
      for (const seat of this.seats.values()) await seat.settled()
      for (const r of new Set(this.links.flatMap(l => [l.a, l.b]))) await r.session.agreeing()
      await Promise.all(this.links.flatMap(l => l.ends.map(e => e.settled())))
      await new Promise(resolve => setTimeout(resolve, 0))
      calm = this.links.every(l => l.lanes.every(x => !x.waiting) && !l.ends.some(e => e.busy)) ? calm + 1 : 0
    }
  }
  /** Linked replicas tell each other what they hold, then sign what they owe: votes, and batches as the one orderer. */
  async exchange(): Promise<void> {
    for (const { a, b, ends } of this.links) {
      const end = ends[a.session.identity.id <= b.session.identity.id ? 0 : 1]
      for (const { domain } of a.session.peerDomains()) end.reconcile(domain)
    }
    await this.quiet()
    const linked = new Set(this.links.flatMap(l => [l.a, l.b]))
    for (const r of linked) await r.session.publishVotes()
    await this.quiet()
    for (const r of linked) await r.session.publishBatches()
    await this.quiet()
  }
  /**
   * Let time pass for `ms`, or until `done`: the seats' timers run as they fall due, and whoever is linked votes when it owes a vote. While they work the
   * clock goes on as well: a key gives one vote in a millisecond, and stops for now where the time never comes for the next.
   */
  async run(ms: number, done: () => boolean = () => false): Promise<boolean> {
    const until = this.clock.t + ms
    // Longer each time that whoever owes something can't say it
    for (let wait = 1; ;) {
      const passing = setInterval(() => { this.clock.t++ }, 1)
      await this.quiet().finally(() => { clearInterval(passing) })
      if (done()) return true
      const linked = [...new Set(this.links.flatMap(l => [l.a, l.b]))], due = nextVote(linked.map(r => r.session), this.clock.t + wait)
      if (due <= Math.min(until, this.clock.due())) {
        this.clock.t = due
        let said = 0
        for (const { session } of linked) said += (await session.publishVotes()).length + (await session.publishBatches()).length
        wait = said ? 1 : 2 * wait
      } else if (!this.clock.next(until)) return false
    }
  }
  /** Exchange everything, wait as long as the authority's voters do after the last entry, and let the committee decide. */
  async settle(quietMs = 1_010): Promise<void> {
    await this.exchange()
    this.clock.t += quietMs
    await this.exchange()
    // What fell due while the clock jumped
    await this.run(0)
    await this.run(20_000, () => [...this.seats.values()].every(s => s.status().committee?.phase !== 'deciding'))
    await this.quiet()
  }
  async close(): Promise<void> {
    for (const seat of this.seats.values()) await seat.close()
    for (const l of this.links) l.stop.abort()
  }
}

/** A new log's first entries (`createLedgerLog`), for the replica that everybody else gets them from. */
export const give = async ({ session }: LedgerSession, entries: readonly { readonly entry: Uint8Array; readonly keys: readonly WholeKey[] }[]): Promise<void> => {
  await session.ingestPeerEntries(AUTHORITY_DOMAIN, entries.map(e => e.entry), { keys: entries.flatMap(e => e.keys) })
}

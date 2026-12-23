/**
 * Replicas of ledgers linked in one process, for tests, examples and measurements: standing links
 * between them that can be cut, over a clock that moves only when told to.
 */
import { PeerFactLink } from '@chronolog/peer-session'
import { txId, type GenesisForm, type ResourceDescriptor } from '@chronolog-ledger/core'
import { encodeProgram } from '@chronolog-ledger/crl-ref'
import type { Start } from '@chronolog-ledger/kit/testing'
import { takeSeat, type Seat, type SeatOptions } from './committee.js'
import type { LedgerSession, LedgerTransition, Write } from './ledger-session.js'

/** Enter what whoever has this replica agreed to unseen, as tests, demos and measurements do. An app shows it to them first (`Wallet`). */
export const enter = (on: LedgerSession, transition: LedgerTransition, write: Omit<Write, 'approved'>) => on.submit(transition, { ...write, approved: txId(transition.intent.body) })

/** What a genesis says of an asset; its id follows from this and the log. */
export const inGenesis = ({ issuerPrincipalId, kind, salt, displayDecimals, mintedBy, maxSupply, program, metadataDigest }: ResourceDescriptor): NonNullable<GenesisForm['resources']>[number] =>
  ({ issuer: issuerPrincipalId, kind, salt, displayDecimals, mintedBy, maxSupply, program, metadataDigest })
/** The genesis of a ledger that a `TestLedger` starts like, but for its objects. */
export const genesisOf = ({ programs = [], resources = [], accounts = [] }: Omit<Start, 'objects'>): GenesisForm =>
  ({ programs: programs.map(encodeProgram), resources: resources.map(inGenesis), accounts })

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
  /** Go to the next timer due by `until` and run it; false when there is none. */
  next(until: number): boolean {
    const [due] = [...this.timers].filter(x => x.at <= until).sort((a, b) => a.at - b.at)
    if (!due) return false
    this.t = Math.max(this.t, due.at)
    this.timers.delete(due)
    due.run()
    return true
  }
}

interface Link { readonly a: LedgerSession; readonly b: LedgerSession; readonly ends: readonly [PeerFactLink, PeerFactLink]; readonly lanes: readonly FrameLane[]; readonly stop: AbortController }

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
      stop.signal.addEventListener('abort', on.session.onAnchors((domains, from) => { if (from !== link) for (const d of domains) link.pushAnchors(d) }))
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
      await Promise.all(this.links.flatMap(l => l.ends.map(e => e.settled())))
      await new Promise(resolve => setTimeout(resolve, 0))
      calm = this.links.every(l => l.lanes.every(x => !x.waiting) && !l.ends.some(e => e.busy)) ? calm + 1 : 0
    }
  }
  /** Linked replicas tell each other what they hold, then sign what they owe: anchors, and batches as the one orderer. */
  async exchange(): Promise<void> {
    for (const { a, b, ends } of this.links) {
      const end = ends[a.session.identity.publicKeyHex <= b.session.identity.publicKeyHex ? 0 : 1]
      for (const { domain } of a.session.peerDomains()) end.reconcile(domain)
    }
    await this.quiet()
    const linked = new Set(this.links.flatMap(l => [l.a, l.b]))
    for (const r of linked) await r.session.publishAnchors()
    await this.quiet()
    for (const r of linked) await r.session.publishBatches()
    await this.quiet()
  }
  /** Let time pass for `ms`, or until `done`: the seats' timers run as they fall due. */
  async run(ms: number, done: () => boolean = () => false): Promise<boolean> {
    const until = this.clock.t + ms
    for (;;) {
      await this.quiet()
      if (done()) return true
      if (!this.clock.next(until)) return false
    }
  }
  /** Exchange everything, wait out the authority's window and let the committee decide. */
  async settle(windowMs = 1_010): Promise<void> {
    await this.exchange()
    this.clock.t += windowMs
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

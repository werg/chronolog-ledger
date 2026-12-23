/** One replica of the benchmark's ledger, in a thread of its own: a member of the committee, or someone who only reads. */
import { parentPort, workerData, type MessagePort } from 'node:worker_threads'
import { fromHex, sha256, utf8 } from '@chronolog-ledger/core'
import { asset, keySigner, pay, payAll, signTransition } from '@chronolog-ledger/kit'
import { LEDGER_DOMAIN, openLedger, runMember, takeSeat, type DomainLogGenesis, type LedgerSession, type LedgerTransition } from '@chronolog-ledger/runtime'
import { createLogIdentity, isSequencePolicy, PeerFactLink } from '@chronolog/peer-session'
import { MemoryBytesStore } from '@chronolog/peer-session/kernel'

export type Identity = ReturnType<typeof createLogIdentity>
export interface ReplicaData {
  readonly genesis: DomainLogGenesis
  readonly authority: Parameters<LedgerSession['session']['ingestPeerFacts']>[1]
  readonly identity: Identity
  /** The people who pay. */
  readonly payers: readonly Identity[]
}
export type Command =
  | { readonly do: 'link'; readonly key: string; readonly port: MessagePort }
  | { readonly do: 'delay'; readonly ms: number }
  | { readonly do: 'seat' }
  | { readonly do: 'bind'; readonly accounts: number }
  | { readonly do: 'learn'; readonly facts: ReplicaData['authority'] }
  | { readonly do: 'fill'; readonly from: number; readonly to: number }
  | { readonly do: 'sign'; readonly from: number; readonly count: number; readonly step: number }
  | { readonly do: 'pay'; readonly start: number; readonly everyMs: number }
  | { readonly do: 'settled'; readonly ids: readonly string[] }
  | { readonly do: 'stop' }
  | { readonly do: 'restart' }
  | { readonly do: 'status' }
/** A payment on the replica that wrote it: when it was due and when it had an outcome. Wall-clock ms. */
export interface Paid { readonly factId: string; readonly due: number; readonly accepted: number }
export interface Status { readonly registered: boolean; readonly height: number; readonly conflicts: number; readonly cpuMs: number }

const { genesis, authority, identity, payers } = workerData as ReplicaData
/** What outlasts the process: the replica, and what the member voted for. */
const store = new MemoryBytesStore(), votes = new MemoryBytesStore()
let ledger = await openLedger({ genesis, identity, store })
await ledger.session.ingestPeerFacts('authority', authority)
const ref = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN, authorityCutMs: 1n, maxFuel: 10_000_000n }
const signers = payers.map(keySigner), coin = asset(ref, sha256(utf8('issuer')), { name: 'coin', supply: 'fixed' })
const stranger = (i: number) => sha256(utf8('account ' + i))
const problem = (error: unknown) => { parentPort!.postMessage({ problem: String((error as Error)?.stack ?? error) }) }
const now = () => performance.timeOrigin + performance.now()
const turn = () => new Promise(resolve => setImmediate(resolve))

/** When facts turned final here. */
const finalAt = new Map<string, number>(), waiting = new Set<string>(), idle: (() => void)[] = []
const look = (ids: Iterable<string>) => {
  const at = now()
  for (const id of ids) if (ledger.session.factStatus(LEDGER_DOMAIN, id) === 'final' && ledger.status(id) === 'final') {
    const outcome = ledger.outcome(id)?.outcome
    if (outcome !== 'accepted') problem(new Error('refused at the end: ' + outcome))
    waiting.delete(id)
    finalAt.set(id, at)
  } else waiting.add(id)
  if (!waiting.size) for (const done of idle.splice(0)) done()
}
function watch() {
  ledger.session.onChange(() => { look(waiting) })
  ledger.session.onPeerFacts(({ domain, factIds }) => { if (domain === LEDGER_DOMAIN) for (const id of factIds) if (!finalAt.has(id)) waiting.add(id) })
}
watch()
const allFinal = () => waiting.size ? new Promise<void>(resolve => { idle.push(resolve) }) : Promise.resolve()

let delayMs = 0
/** Frames over a message port; each arrives `delayMs` after it was sent. */
function lane(port: MessagePort) {
  const queue: Uint8Array[] = []
  let wake: (() => void) | undefined
  const arrive = (frame: Uint8Array) => { queue.push(frame); wake?.() }
  port.on('message', (frame: Uint8Array) => { if (delayMs) setTimeout(arrive, delayMs, frame); else arrive(frame) })
  return {
    async send(frame: Uint8Array) { port.postMessage(frame) },
    async *frames(): AsyncIterable<Uint8Array> {
      for (;;) {
        const next = queue.shift()
        if (next) yield next
        else await new Promise<void>(resolve => { wake = resolve })
      }
    },
  }
}

const links = new Map<string, AbortController>()
/** Take the member's seat and do what it owes, until the returned function is called. */
async function serve(create: boolean) {
  const policy = ledger.session.finality(LEDGER_DOMAIN).sequence?.policy
  const seat = policy && isSequencePolicy(policy) && policy.kind !== 'sequencer' ? await takeSeat(ledger, { store: votes, owner: 'bench', ...(create ? { create } : {}) }) : null
  const stop = runMember(ledger, { onError: problem })
  return async () => { await stop(); await seat?.close() }
}
let leave: (() => Promise<void>) | undefined

let signed: LedgerTransition[] = [], written = 0
const commands = {
  async link({ key, port }: Extract<Command, { do: 'link' }>) {
    links.get(key)?.abort()
    const { session } = ledger, stop = new AbortController()
    links.set(key, stop)
    const initiator = identity.publicKeyHex < key
    const link = new PeerFactLink({ session, lane: lane(port), peerMayRead: () => true, selfReads: () => true, initiator, signal: stop.signal, peerKey: key })
    // As Chronolog's own mesh of peers passes things on: over every link but the one they came by
    const off = [session.onPeerFacts(({ domain, factIds, from }) => { if (from !== link) link.push(domain, factIds) }),
      session.onAnchors((domains, from) => { if (from !== link) for (const d of domains) link.pushAnchors(d) })]
    stop.signal.addEventListener('abort', () => { for (const f of off) f() })
    link.start()
    if (initiator) for (const { domain } of session.peerDomains()) link.reconcile(domain)
  },
  async delay({ ms }: Extract<Command, { do: 'delay' }>) { delayMs = ms },
  async seat() { leave = await serve(true) },
  /** The member's process dies: its links and its seat are gone, and what it had in memory. */
  async stop() {
    for (const link of links.values()) link.abort()
    await leave?.()
    waiting.clear()
    await ledger.session.close()
  },
  async restart() {
    ledger = await openLedger({ genesis, identity, store })
    watch()
    leave = await serve(false)
  },
  async bind({ accounts }: Extract<Command, { do: 'bind' }>): Promise<ReplicaData['authority']> {
    await ledger.bind({ ...ref, resources: [coin], accounts: [
      ...signers.map(s => ({ principalId: s.principalId, resourceId: coin.resourceId, amount: 1_000_000n })),
      ...Array.from({ length: accounts - signers.length }, (_, i) => ({ principalId: stranger(i), resourceId: coin.resourceId, amount: 1n }))] })
    return ledger.session.heldFacts('authority')!
  },
  /** Take the binding by hand: a large genesis is more than the peer protocol carries. */
  async learn({ facts }: Extract<Command, { do: 'learn' }>) { await ledger.session.ingestPeerFacts('authority', facts) },
  /** Open the accounts `from` to `to`, 32 with each payment. */
  async fill({ from, to }: Extract<Command, { do: 'fill' }>) {
    for (let i = from; i < to; i += 32) {
      const by = signers[i / 32 % signers.length | 0]!
      const { factId, outcome } = await ledger.submit(signTransition(ref, payAll(by.principalId, Array.from({ length: Math.min(32, to - i) }, (_, j) =>
        ({ to: stranger(i + j), resourceId: coin.resourceId, amount: 1n }))), [by]), { commandId: 'fill-' + i })
      if (outcome !== 'accepted') throw new Error('filling refused: ' + outcome)
      look([factId])
      if (waiting.size >= 64) await allFinal(); else await turn()
    }
    await allFinal()
  },
  /** Payments this replica will write, signed ahead: people sign on devices of their own. Returns what one took. */
  async sign({ from, count, step }: Extract<Command, { do: 'sign' }>) {
    const start = now()
    signed = Array.from({ length: count }, (_, i) => {
      const n = from + i * step, by = signers[n % signers.length]!
      return signTransition(ref, pay({ from: by.principalId, to: stranger(n), resourceId: coin.resourceId, amount: 1n }), [by])
    })
    return (now() - start) / count
  },
  /** Write them, one each `everyMs` from `start` on, or with 0 one after another; returns once all are final here. */
  async pay({ start, everyMs }: Extract<Command, { do: 'pay' }>): Promise<Paid[]> {
    const paid: Paid[] = []
    for (const [i, transition] of signed.entries()) {
      const due = everyMs ? start + i * everyMs : Math.max(start, now())
      if (due > now()) await new Promise(resolve => setTimeout(resolve, due - now()))
      const { factId, outcome } = await ledger.submit(transition, { commandId: `pay-${written++}` })
      if (outcome !== 'accepted') throw new Error('payment refused: ' + outcome)
      paid.push({ factId, due, accepted: now() })
      look([factId])
      // Links and timers have their turn between two payments
      await turn()
    }
    await allFinal()
    return paid
  },
  /** When each of `ids` was final here. */
  async settled({ ids }: Extract<Command, { do: 'settled' }>) {
    look(ids.filter(id => !finalAt.has(id)))
    await allFinal()
    return ids.map(id => finalAt.get(id)!)
  },
  async status(): Promise<Status> {
    const { sequence } = ledger.session.finality(LEDGER_DOMAIN), { user, system } = process.threadCpuUsage(), registered = ledger.registrationRefusal() === null
    return { registered, height: sequence?.height ?? 0, conflicts: sequence?.conflicts.length ?? 0, cpuMs: (user + system) / 1000 }
  },
}
parentPort!.on('message', ({ id, ...command }: Command & { id: number }) => {
  void (commands[command.do] as (c: Command) => Promise<unknown>)(command).then(
    value => { parentPort!.postMessage({ id, value }) }, (error: unknown) => { parentPort!.postMessage({ id, error: String((error as Error)?.stack ?? error) }) })
})
parentPort!.postMessage({ ready: true })

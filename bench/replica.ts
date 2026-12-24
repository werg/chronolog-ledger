/** One replica of the benchmark's ledger, in a thread of its own: a member of the committee, or someone who only reads. */
import { parentPort, workerData, type MessagePort } from 'node:worker_threads'
import { fromHex, sha256, utf8 } from '@chronolog-ledger/core'
import { asset, keySigner, newOnce, pay, payAll, signTransition, type IntentPlan, type Signer } from '@chronolog-ledger/kit'
import { historyOf, LEDGER_DOMAIN, loadLedgerProgram, openLedger, runMember, takeHistory, takeSeat, type DomainHistory, type DomainLogGenesis, type LedgerSession, type LedgerTransition } from '@chronolog-ledger/runtime'
import { genesisOf, give, tellVotes } from '@chronolog-ledger/runtime/testing'
import { createLogIdentity, isSequencePolicy, PeerFactLink } from '@chronolog/peer-session'
import { ProtocolStepJournal } from '@chronolog/peer-session/committee'
import { MemoryBytesStore } from '@chronolog/peer-session/kernel'

export type Identity = ReturnType<typeof createLogIdentity>
export interface ReplicaData {
  readonly genesis: DomainLogGenesis
  /** The log's first entries. */
  readonly authority: Parameters<typeof give>[1]
  readonly identity: Identity
  /** For a member: the key it orders with. */
  readonly orders: Identity | null
  /** The people who pay. */
  readonly payers: readonly Identity[]
}
export type Command =
  | { readonly do: 'link'; readonly peer: Identity['id']; readonly port: MessagePort }
  | { readonly do: 'delay'; readonly ms: number }
  | { readonly do: 'seat' }
  | { readonly do: 'bind'; readonly accounts: number }
  | { readonly do: 'learn'; readonly history: DomainHistory }
  | { readonly do: 'fill'; readonly from: number; readonly to: number }
  | { readonly do: 'sign'; readonly from: number; readonly count: number; readonly step: number }
  | { readonly do: 'pay'; readonly start: number; readonly everyMs: number }
  | { readonly do: 'settled'; readonly ids: readonly string[] }
  | { readonly do: 'stop' }
  | { readonly do: 'restart' }
  | { readonly do: 'status' }
/** A payment on the replica that wrote it: when it was due and when it had an outcome. Wall-clock ms. */
export interface Paid { readonly factId: string; readonly due: number; readonly accepted: number }
export interface Status { readonly bound: boolean; readonly height: number; readonly conflicts: number; readonly cpuMs: number }

const { genesis, authority, identity, orders, payers } = workerData as ReplicaData
/** What outlasts the process: the replica, and what the member signed. */
const store = new MemoryBytesStore(), signed = new MemoryBytesStore(), program = await loadLedgerProgram()
const open = async (first: boolean) => openLedger({ genesis, identity, store, content: [program], ...(orders && { orderingKey: orders,
  signing: await ProtocolStepJournal.open({ store: signed, logId: genesis.logId, signer: orders.publicKeyHex, owner: 'bench', ...(first && { create: true as const }) }) }) })
let ledger = await open(true)
await give(ledger, authority)
const ref = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN, maxFuel: 10_000_000n }
const signers = payers.map(keySigner), coin = asset(ref, sha256(utf8('issuer')), { name: 'coin', supply: 'fixed' })
const sign = (plan: IntentPlan, by: Signer) => signTransition(ref, { ...plan, once: { id: newOnce(), ...plan.once } }, [by])
const stranger = (i: number) => sha256(utf8('account ' + i))
const problem = (error: unknown) => { parentPort!.postMessage({ problem: String((error as Error)?.stack ?? error) }) }
const now = () => performance.timeOrigin + performance.now()
const turn = () => new Promise(resolve => setImmediate(resolve))

/** When entries turned final here. In an open domain an entry has one copy, with its id. */
const finalAt = new Map<string, number>(), waiting = new Set<string>(), idle: (() => void)[] = []
const look = (ids: Iterable<string>) => {
  const at = now()
  for (const id of ids) if (ledger.session.factStatus(LEDGER_DOMAIN, id) === 'final' && ledger.status(id) === 'final') {
    const outcome = ledger.outcome(id)
    if (outcome !== 'accepted') problem(new Error('refused at the end: ' + outcome))
    waiting.delete(id)
    finalAt.set(id, at)
  } else waiting.add(id)
  if (!waiting.size) for (const done of idle.splice(0)) done()
}
function watch() {
  ledger.session.onChange(() => { look(waiting) })
  ledger.session.onPeerFacts(({ domain, copies }) => { if (domain === LEDGER_DOMAIN) for (const id of copies) if (!finalAt.has(id)) waiting.add(id) })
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
async function serve() {
  const policy = ledger.session.finality(LEDGER_DOMAIN).sequence?.policy
  const seat = policy && isSequencePolicy(policy) && policy.kind !== 'sequencer' ? await takeSeat(ledger) : null
  const stop = runMember(ledger, { onError: problem })
  return async () => { await stop(); await seat?.close() }
}
let leave: (() => Promise<void>) | undefined

let ahead: LedgerTransition[] = [], written = 0
const commands = {
  async link({ peer, port }: Extract<Command, { do: 'link' }>) {
    links.get(peer)?.abort()
    const { session } = ledger, stop = new AbortController()
    links.set(peer, stop)
    const initiator = identity.id < peer
    const link = new PeerFactLink({ session, lane: lane(port), peerMayRead: () => true, selfReads: () => true, initiator, signal: stop.signal, peer })
    // As Chronolog's own mesh of peers passes things on: over every link but the one they came by
    const open = new Set(session.peerDomains().map(d => d.domain))
    const off = [session.onPeerFacts(({ domain, copies, from }) => { if (from !== link && open.has(domain)) link.push(domain, copies) }), tellVotes(session, link)]
    stop.signal.addEventListener('abort', () => { for (const f of off) f() })
    link.start()
    if (initiator) for (const { domain } of session.peerDomains()) link.reconcile(domain)
  },
  async delay({ ms }: Extract<Command, { do: 'delay' }>) { delayMs = ms },
  async seat() { leave = await serve() },
  /** The member's process dies: its links and its seat are gone, and what it had in memory. */
  async stop() {
    for (const link of links.values()) link.abort()
    await leave?.()
    waiting.clear()
    await ledger.session.close()
  },
  async restart() {
    ledger = await open(false)
    watch()
    leave = await serve()
  },
  async bind({ accounts }: Extract<Command, { do: 'bind' }>): Promise<DomainHistory> {
    const { resourceId } = coin
    await ledger.bind(program, genesisOf({ assets: [coin], accounts: [
      ...signers.map(s => ({ owner: s.principalId, resourceId, amount: 1_000_000n })),
      ...Array.from({ length: accounts - signers.length }, (_, i) => ({ owner: stranger(i), resourceId, amount: 1n }))] }))
    return (await historyOf(ledger.session, 'authority'))!
  },
  /** Take the binding by hand: a large genesis is more than the peer protocol carries. */
  async learn({ history }: Extract<Command, { do: 'learn' }>) { await takeHistory(ledger.session, 'authority', history) },
  /** Open the accounts `from` to `to`, 32 with each payment. */
  async fill({ from, to }: Extract<Command, { do: 'fill' }>) {
    for (let i = from; i < to; i += 32) {
      const by = signers[i / 32 % signers.length | 0]!
      const { factId, outcome } = await ledger.submit(sign(payAll(by.principalId, Array.from({ length: Math.min(32, to - i) }, (_, j) =>
        ({ to: stranger(i + j), resourceId: coin.resourceId, amount: 1n }))), by), { commandId: 'fill-' + i })
      if (outcome !== 'accepted') throw new Error('filling refused: ' + outcome)
      look([factId])
      if (waiting.size >= 64) await allFinal(); else await turn()
    }
    await allFinal()
  },
  /** Payments this replica will write, signed ahead: people sign on devices of their own. Returns what one took. */
  async sign({ from, count, step }: Extract<Command, { do: 'sign' }>) {
    const start = now()
    ahead = Array.from({ length: count }, (_, i) => {
      const n = from + i * step, by = signers[n % signers.length]!
      return sign(pay({ from: by.principalId, to: stranger(n), resourceId: coin.resourceId, amount: 1n }), by)
    })
    return (now() - start) / count
  },
  /** Write them, one each `everyMs` from `start` on, or with 0 one after another; returns once all are final here. */
  async pay({ start, everyMs }: Extract<Command, { do: 'pay' }>): Promise<Paid[]> {
    const paid: Paid[] = []
    for (const [i, transition] of ahead.entries()) {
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
    const { sequence } = ledger.session.finality(LEDGER_DOMAIN), { user, system } = process.threadCpuUsage(), bound = ledger.binding !== null
    return { bound, height: sequence?.height ?? 0, conflicts: sequence?.conflicts.length ?? 0, cpuMs: (user + system) / 1000 }
  },
}
parentPort!.on('message', ({ id, ...command }: Command & { id: number }) => {
  void (commands[command.do] as (c: Command) => Promise<unknown>)(command).then(
    value => { parentPort!.postMessage({ id, value }) }, (error: unknown) => { parentPort!.postMessage({ id, error: String((error as Error)?.stack ?? error) }) })
})
parentPort!.postMessage({ ready: true })

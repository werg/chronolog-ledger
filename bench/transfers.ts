/**
 * How fast plain payments are accepted and final on a ledger whose members agree on its order:
 *
 *   pnpm bench:transfers [--members 1,4,7] [--accounts 500,100000] [--delay 0,50] [--rate 10,50,0] [--count 300] [--through 7] [--crash]
 *   pnpm bench:transfers --steady 120 [--members 4,7] [--rate 5,20] ...
 *
 * Every member runs in a thread of its own, and so does one replica that only reads; all are linked with
 * all, and a frame between two takes `delay` ms. People pay through the members in turn, or only through
 * the first `through` of them: a member writes the signed payment on its replica (accepted, as the person
 * sees it at once) and later has it in a settled batch (final). `rate` is payments a second over all
 * members, 0 as many as they can take. With `--steady` payments come for that many seconds without a
 * pause, and a third of the way in one member dies for 20 seconds and comes back from its store; no one
 * pays through that one.
 *
 * A payment's times count from when it was due, so waiting in a queue counts. The machine's load stands
 * beside each row: every replica does all the work itself, so on a busy machine, or with more replicas
 * than free cores, the numbers say more about the machine.
 */
import { availableParallelism, cpus, loadavg } from 'node:os'
import { MessageChannel, Worker } from 'node:worker_threads'
import { parseArgs } from 'node:util'
import { admitAs, consensus, createLedgerLog, createLogIdentity, ordered, replicated, type DomainHistory } from '@chronolog-ledger/runtime'
import type { Command, Identity, Paid, ReplicaData, Status } from './replica.js'

const { values: args } = parseArgs({ options: {
  members: { type: 'string', default: '1,4,7' }, accounts: { type: 'string', default: '500,100000' }, delay: { type: 'string', default: '0,50' },
  rate: { type: 'string', default: '10,50,0' }, count: { type: 'string', default: '300' }, crash: { type: 'boolean', default: false }, steady: { type: 'string', default: '0' }, through: { type: 'string', default: '7' } } })
const numbers = (s: string) => s.split(',').map(Number), steady = Number(args.steady), AWAY_MS = 20_000

class Replica {
  private readonly worker: Worker
  private readonly waiting = new Map<number, { resolve(value: unknown): void; reject(error: Error): void }>()
  private next = 0
  readonly ready: Promise<void>
  constructor(readonly identity: Identity, orders: Identity | null, data: Omit<ReplicaData, 'identity' | 'orders'>) {
    this.worker = new Worker(new URL('./replica.ts', import.meta.url), { workerData: { ...data, identity, orders }, execArgv: ['--import', 'tsx'] })
    this.ready = new Promise((resolve, reject) => {
      let gone: Error | undefined
      this.worker.on('error', error => { gone = error as Error })
      this.worker.on('exit', code => {
        gone ??= new Error('a replica stopped by itself: ' + code)
        reject(gone)
        for (const call of this.waiting.values()) call.reject(gone)
      })
      this.worker.on('message', (m: { ready?: true; problem?: string; id: number; value?: unknown; error?: string }) => {
        if (m.ready) return resolve()
        if (m.problem) return console.error(m.problem)
        const call = this.waiting.get(m.id)!
        this.waiting.delete(m.id)
        if (m.error) call.reject(new Error(m.error)); else call.resolve(m.value)
      })
    })
  }
  call<T = void>(command: Command): Promise<T> {
    const id = this.next++
    return new Promise((resolve, reject) => {
      this.waiting.set(id, { resolve: resolve as (value: unknown) => void, reject })
      this.worker.postMessage({ ...command, id }, command.do === 'link' ? [command.port] : [])
    })
  }
  stop() { return this.worker.terminate() }
}

const at = (values: readonly number[], q: number) => [...values].sort((a, b) => a - b)[Math.min(values.length - 1, Math.floor(values.length * q))]!
const load = () => loadavg()[0]!.toFixed(0), pause = (ms: number) => new Promise(resolve => setTimeout(resolve, ms))
const row = (cells: readonly unknown[]) => { console.log(cells.map(x => String(x).padStart(9)).join(' ')) }
/** The most accounts one genesis takes: the binding is a single entry. More are opened by payments before measuring. */
const GENESIS = 40_000

async function measure(members: number, accounts: number) {
  const [owner, ...rest] = Array.from({ length: members + 1 }, () => createLogIdentity()) as [Identity, ...Identity[]]
  const orders = rest.map(() => createLogIdentity()), keys = rest.map((k, i) => ({ key: k.publicKeyHex, orders: orders[i]!.publicKeyHex })), payers = Array.from({ length: 64 }, () => createLogIdentity())
  const profile = members === 1 ? ordered(keys[0]!) : args.crash ? replicated(keys) : consensus(keys)
  const { genesis, entries } = createLedgerLog({ creator: owner, createdAtMs: Date.now() - 10_000, ...profile,
    initialAuthority: rest.flatMap(k => admitAs(k.id, 'writer')) })
  const replicas = [owner, ...rest].map((identity, i) => new Replica(identity, orders[i - 1] ?? null, { genesis, authority: entries, payers })), [reader, ...writers] = replicas as [Replica, ...Replica[]]
  try {
    await Promise.all(replicas.map(r => r.ready))
    const bound = await reader.call<DomainHistory>({ do: 'bind', accounts: Math.min(accounts, GENESIS) })
    await Promise.all(writers.map(w => w.call({ do: 'learn', history: bound })))
    const link = async (a: Replica, b: Replica) => {
      const { port1, port2 } = new MessageChannel()
      await Promise.all([a.call({ do: 'link', peer: b.identity.id, port: port1 }), b.call({ do: 'link', peer: a.identity.id, port: port2 })])
    }
    for (const [i, a] of replicas.entries()) for (const b of replicas.slice(i + 1)) await link(a, b)
    const statuses = () => Promise.all(replicas.map(r => r.call<Status>({ do: 'status' })))
    while (!(await statuses()).every(s => s.bound)) await pause(100)
    await Promise.all(writers.map(r => r.call({ do: 'seat' })))
    let from = 0
    /** `count` payments through `through`, and meanwhile `during`. */
    const run = async (count: number, perSecond: number, through = writers, during: () => Promise<unknown> = async () => {}) => {
      const n = through.length, signing = await Promise.all(through.map((w, i) => w.call<number>({ do: 'sign', from: from + i, count: Math.ceil((count - i) / n), step: n })))
      from += count
      const before = await statuses(), start = Date.now() + 200, other = during()
      const paid = (await Promise.all(through.map((w, i) => w.call<Paid[]>({ do: 'pay', start: start + (perSecond ? i * 1000 / perSecond : 0), everyMs: perSecond ? n * 1000 / perSecond : 0 })
        .then(async paid => { const final = await w.call<number[]>({ do: 'settled', ids: paid.map(p => p.factId) }); return paid.map((p, j) => ({ ...p, final: final[j]! })) })))).flat()
      await other
      const read = await reader.call<number[]>({ do: 'settled', ids: paid.map(p => p.factId) }), after = await statuses()
      if (after.some(s => s.conflicts)) throw new Error('two histories')
      return { paid, read, start, signMs: at(signing, 0.5), batches: after[1]!.height - before[1]!.height, cpu: after.map((s, i) => (s.cpuMs - before[i]!.cpuMs) / count) }
    }
    await run(members, 0)
    if (accounts > GENESIS) await writers[0]!.call({ do: 'fill', from: GENESIS - payers.length, to: accounts - payers.length })
    await run(20 * members, 10)
    for (const delay of numbers(args.delay)) {
      await Promise.all(replicas.map(r => r.call({ do: 'delay', ms: delay })))
      for (const perSecond of numbers(args.rate)) {
        const last = writers.at(-1)!, entries = writers.slice(0, Number(args.through)), count = steady ? steady * perSecond : Number(args.count), before = load()
        const { paid, read, start, signMs, batches, cpu } = steady && members > 1 ? await run(count, perSecond, entries.slice(0, members - 1), async () => {
          await pause(steady * 1000 / 3)
          await last.call({ do: 'stop' })
          await pause(AWAY_MS)
          await last.call({ do: 'restart' })
          for (const r of replicas) if (r !== last) await link(last, r)
        }) : await run(count, perSecond, entries)
        const all = [paid.map(p => p.accepted - p.due), paid.map(p => p.final - p.due)].flatMap(times => [0.5, 0.95, 0.99].map(q => at(times, q).toFixed(0)))
        row([members, entries.length, accounts, delay, perSecond || 'most', (count * 1000 / (Math.max(...paid.map(p => p.final)) - start)).toFixed(1), ...all, at(paid.map((p, i) => read[i]! - p.due), 0.95).toFixed(0),
          (count / batches).toFixed(1), at(cpu.slice(1), 0.5).toFixed(0), cpu[0]!.toFixed(0), signMs.toFixed(0), `${before}-${load()}`])
        if (steady && members > 1) {
          const from = Date.now()
          await last.call({ do: 'settled', ids: paid.map(p => p.factId) })
          console.log(`  the member that was away has them all ${Date.now() - from} ms later`)
        }
      }
    }
  } finally { await Promise.all(replicas.map(r => r.stop())) }
}

console.log(`${new Date().toISOString().slice(0, 16)}, ${cpus()[0]!.model}, ${availableParallelism()} threads, node ${process.version}. ${steady ? `Payments for ${steady} s` : `${args.count} payments`} a row; times in ms; cpu and signing are per payment`)
row(['members', 'through', 'accounts', 'delay', 'offered/s', 'final/s', 'acc p50', 'acc p95', 'acc p99', 'final p50', 'final p95', 'final p99', 'read p95', 'per batch', 'cpu memb', 'cpu read', 'signing', 'load'])
for (const members of numbers(args.members)) for (const accounts of numbers(args.accounts)) await measure(members, accounts)
process.exit(0)

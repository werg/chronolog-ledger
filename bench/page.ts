/**
 * What one payment costs from one page to another, with the files a page ships and a log service that speaks HTTP:
 *
 *   pnpm bench:page [--count 30] [--accounts 500] [--round 50]
 *
 * One device pays, one is paid, and a third machine orders the ledger. The payer's tab asks its Worker over a message port, the
 * payment is signed there and run by the module; the service stores it; the orderer runs it and signs the batch; the other page then
 * reads its final balance. All of it runs in this one thread, without a network: `round` adds that many ms to each request. The bytes
 * are the bodies as they go over HTTP, before compression.
 */
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { loadavg, tmpdir } from 'node:os'
import { join } from 'node:path'
import { parseArgs } from 'node:util'
import { MessageChannel } from 'node:worker_threads'
import { admitAs, createLedgerLog, createLogIdentity, LedgerSession, ordered } from '@chronolog-ledger/runtime'
import { sha256, utf8 } from '@chronolog-ledger/core'
import { buildPageFiles } from '@chronolog-ledger/page/build'
import type * as Client from '@chronolog-ledger/page'
import type { ledgerExtension } from '@chronolog-ledger/page/worker'
import { genesisOf } from '@chronolog-ledger/runtime/testing'
import { ProtocolStepJournal } from '@chronolog/peer-session/committee'
import { MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { connectLogApplication, connectLogService, createLogServiceHandler, LogApplicationSession, openLogServiceHost, serveLogApplication, type LogOwnerPort } from '@chronolog/peer-session/log-service'

const { values: args } = parseArgs({ options: { count: { type: 'string', default: '30' }, accounts: { type: 'string', default: '500' }, round: { type: 'string', default: '0' } } })
/** How long the orderer waits for changes of the authority under `ordered` (`quietMs`), which every payment waits out. */
const WAIT_MS = 250
const count = Number(args.count), roundMs = Number(args.round)

const dir = await mkdtemp(join(tmpdir(), 'ledger-bench-')), files = await buildPageFiles()
for (const [name, content] of Object.entries(files)) await writeFile(join(dir, name), content)
const page = await import(join(dir, 'ledger.mjs')) as typeof Client
const { default: extension } = await import(join(dir, 'worker-extensions.mjs')) as { default: ReturnType<typeof ledgerExtension> }
await rm(dir, { recursive: true })

type Identity = ReturnType<typeof createLogIdentity>
const service = openLogServiceHost({ identity: createLogIdentity(), store: new MemoryBytesStore(), origins: ['http://bench.test'] }), handler = createLogServiceHandler(service, { prefix: '/log' })
/** What a device sent and got since it was last asked. */
class Wire {
  up = 0; down = 0; calls: { name: string; up: number; down: number }[] = []
  readonly host = connectLogService('http://bench.test/log', { signals: false, fetch: async (input, init) => {
    const up = typeof init.body === 'string' ? Buffer.byteLength(init.body) : init.body instanceof Uint8Array ? init.body.length : 0
    if (roundMs) await new Promise(resolve => setTimeout(resolve, roundMs))
    const answer = (await handler(new Request(input, init)))!, bytes = new Uint8Array(await answer.arrayBuffer())
    this.up += up
    this.down += bytes.length
    this.calls.push({ name: new URL(input).pathname.slice('/log/'.length), up, down: bytes.length })
    return new Response(bytes, { status: answer.status, headers: answer.headers })
  } })
  take() {
    const { up, down, calls } = this
    this.up = this.down = 0
    this.calls = []
    return { up, down, calls }
  }
}
const [payer, payee, orderer, orders] = Array.from({ length: 4 }, () => createLogIdentity()) as [Identity, Identity, Identity, Identity]
const { genesis, entries } = createLedgerLog({ creator: payer, createdAtMs: Date.now() - 10_000, ...ordered({ key: orderer.publicKeyHex, orders: orders.publicKeyHex }),
  initialAuthority: [payee, orderer].flatMap(k => admitAs(k.id, 'writer')) })
await service.openLog({ genesis, entries: entries.map(e => ({ domain: 'authority', ...e })) })

const closing: (() => unknown)[] = []
async function open(identity: Identity, orders?: Identity) {
  const wire = new Wire(), app = await LogApplicationSession.open({ genesis, host: wire.host, identity, store: new MemoryBytesStore(), syncIntervalMs: 0, checkpoints: { trust: 'none', publishEvery: 0 },
    ...(orders && { orderingKey: orders, signing: await ProtocolStepJournal.open({ store: new MemoryBytesStore(), logId: genesis.logId, signer: orders.publicKeyHex, owner: 'bench', create: true }) }) })
  await app.sync()
  const { port1, port2 } = new MessageChannel(), served = await extension({ app, identity })
  const stop = serveLogApplication(app, port1 as unknown as LogOwnerPort, { access: 'admin', extensions: served as never })
  const tab = await connectLogApplication(port2 as unknown as LogOwnerPort)
  closing.push(() => { stop(); served.close(); port1.close(); port2.close() }, () => app.close())
  return { app, wire, ledger: page.ledgerClient(tab as unknown as Client.PageSession), own: LedgerSession.on(app as never) }
}
const a = await open(payer), b = await open(payee), o = await open(orderer, orders), all = [a, b, o]

const others = Array.from({ length: Number(args.accounts) }, (_, i) => sha256(utf8('account ' + i)))
const { me } = await a.ledger.status(), ref = { logId: Uint8Array.from(Buffer.from(genesis.logId, 'hex')), domainId: page.LEDGER_DOMAIN }
const coin = page.asset(ref, me.principalId, { name: 'coin', supply: 'fixed' }), id = page.toHex(coin.resourceId)
await a.ledger.setUp(files['ledger.wasm'], genesisOf({ assets: [coin], accounts: [me.principalId, ...others].map(owner => ({ owner, resourceId: coin.resourceId, amount: 1_000_000n })) }))
const to = (await b.ledger.status()).me.principalId
/** Until everybody has all of it, and it is final. */
async function settle(factId: string) {
  for (let i = 0; i < 200; i++) {
    for (const d of all) await d.app.sync()
    if (all.every(d => d.own.status(factId) === 'final')) return
    await new Promise(resolve => setTimeout(resolve, 20))
  }
  throw new Error('not final')
}

const at = (values: readonly number[], q = 0.5) => [...values].sort((x, y) => x - y)[Math.floor((values.length - 1) * q)]!
const times: Record<string, number[]> = {}, bytes: Record<string, number[]> = {}, calls: Record<string, string> = {}
const took = (what: string, since: number) => { (times[what] ??= []).push(performance.now() - since); return performance.now() }
const spent = (who: string, wire: Wire) => {
  const { up, down, calls: made } = wire.take()
  ;(bytes[who + ' sends'] ??= []).push(up); (bytes[who + ' gets'] ??= []).push(down); (bytes[who + ' asks'] ??= []).push(made.length)
  calls[who] = made.map(c => `${c.name} ${c.up}/${c.down}`).join(', ')
}
const paying = () => page.pay({ from: me.principalId, to, resourceId: coin.resourceId, amount: 1n })
for (let i = 0; i < 3; i++) await settle((await a.ledger.send(paying(), () => true))!.factId)
let have = (await b.ledger.balances(to)).get(id)!
for (let i = 0; i < count; i++) {
  for (const d of all) d.wire.take()
  const begin = performance.now()
  const paid = (await a.ledger.send(paying(), () => true))!
  if (paid.outcome !== 'accepted') throw new Error(paid.outcome ?? 'no outcome')
  let since = took('signed, run and shown to the payer', begin)
  await a.app.sync()
  since = took('stored by the service', since)
  const stored = performance.now()
  // A service would tell the orderer that something came, and it signs when the policy's wait is over
  await o.app.sync()
  await new Promise(resolve => setTimeout(resolve, WAIT_MS))
  while (o.own.status(paid.factId) !== 'final') await o.app.sync()
  since = took('ordered (with what the policy waits)', stored)
  while (b.own.status(paid.factId) !== 'final') await b.app.sync()
  since = took('fetched and run by the payee', since)
  const now = (await b.ledger.balances(to)).get(id)!
  took('read by the payee\'s page', since)
  if (now !== have + 1n) throw new Error('another balance')
  have = now
  took('all of it', begin)
  spent('payer', a.wire); spent('orderer', o.wire); spent('payee', b.wire)
  await settle(paid.factId)
}
console.log(`${count} payments, ${args.accounts} accounts, ${roundMs} ms a request; load ${loadavg()[0]!.toFixed(0)}\n`)
for (const [what, ms] of Object.entries(times)) console.log(`${what.padEnd(40)} ${at(ms).toFixed(1).padStart(8)} ms   95 %: ${at(ms, 0.95).toFixed(1)}`)
console.log()
for (const [what, n] of Object.entries(bytes)) console.log(`${what.padEnd(40)} ${String(at(n)).padStart(8)}`)
console.log('\nThe last one, bytes sent/got:')
for (const [who, made] of Object.entries(calls)) console.log(`${who}: ${made}`)
for (const close of closing) await close()
process.exit(0)

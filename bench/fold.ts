/**
 * What one transition costs a replica to fold, in Chronolog's sandbox and nothing around it:
 *
 *   pnpm bench:fold [--accounts 500,20000] [--count 200]
 *
 * `start` is a command the ledger does not know: what a fold costs before it does anything. `pay` is a
 * plain payment, each from another account, since how large a leaf an account is in is chance. `lock` puts
 * a coin in escrow: one predicate and three signatures. Times are CPU milliseconds of this process; the
 * fastest says most about the code, the median about the machine as well. Hashes are those of the host.
 */
import { availableParallelism, cpus, loadavg } from 'node:os'
import { parseArgs } from 'node:util'
import { fromHex, sha256, toHex, utf8 } from '@chronolog-ledger/core'
import { asset, keySigner, pay, signTransition } from '@chronolog-ledger/kit'
import { TEST_LEDGER } from '@chronolog-ledger/kit/testing'
import { genesisState, LEDGER_PROGRAM_FORMAT, type LedgerStateJson } from '@chronolog-ledger/ledger-program'
import { LEDGER_BUILTINS, transitionPayload } from '@chronolog-ledger/runtime'
import { createBuiltinRuntime, createLogIdentity, perfCounters } from '@chronolog/peer-session'
import { ContentAddressedStore, MemoryBytesStore, QuickJsSandbox } from '@chronolog/peer-session/kernel'
import { binary, escrowLedger } from '../conformance/interpreter-fixture.js'
import { bundleLedgerReducer } from '../packages/ledger-program/src/bundle.js'

const { values: args } = parseArgs({ options: { accounts: { type: 'string', default: '500,20000' }, count: { type: 'string', default: '200' } } })
const count = Number(args.count), WARM = 10, FACT = '22'.repeat(32)
const cas = new ContentAddressedStore({ store: new MemoryBytesStore() }), sandbox = new QuickJsSandbox({ builtins: createBuiltinRuntime() })
const put = async (bytes: Uint8Array) => 'cas:sha256-' + await cas.put(bytes, [], 'public')
const program = await put(utf8(await bundleLedgerReducer())), crl = await put(binary), logId = toHex(TEST_LEDGER.logId)
const config = { format: LEDGER_PROGRAM_FORMAT, crl, predicates: 'wasm', logId, domainId: TEST_LEDGER.domainId, authorityCutMs: '1', maxFuel: '10000000',
  revokedPrincipals: [], roles: [], programs: 'genesis', sources: [] }

type Folded = { ok: boolean; code?: string; state?: LedgerStateJson }
async function fold(state: LedgerStateJson, intent: string, payload: unknown): Promise<Folded> {
  const input = { imports: {}, builtins: LEDGER_BUILTINS, moduleSpecifier: program, exportName: 'default', method: 'reduce', logId, state, payload, config,
    tx: { opId: FACT, author: 'bench', authorTimestampMs: 200, operationId: 'bench', factId: FACT, intent },
    executionState: null, publicOnly: false, topics: {}, cas, casPartition: 'public', readOnly: false, maxMemoryBytes: 64 << 20, maxFuel: 1e9 }
  const r = await sandbox.invoke(input as never) as unknown as { ok: boolean; value: Folded }
  if (!r.ok) throw new Error('fold: ' + JSON.stringify(r))
  return r.value
}
const row = (cells: readonly unknown[]) => { console.log(cells.map((x, i) => i ? String(x).padStart(9) : String(x).padEnd(8)).join(' ')) }
const hashed = () => { const c = perfCounters(); return [c.sha256Sync ?? 0, c['sha256Sync.bytes'] ?? 0] as const }
/** Fold `count` transitions, each on the state the one before left, or all on `state` when `again`. */
async function measure(name: string, accounts: number, state: LedgerStateJson, payload: (i: number) => unknown, { intent = 'transition', again = false } = {}) {
  const payloads = Array.from({ length: count + WARM }, (_, i) => payload(i)), ms: number[] = [], load = loadavg()[0]!
  let before = hashed()
  for (const [i, p] of payloads.entries()) {
    if (i === WARM) before = hashed()
    const start = process.cpuUsage(), out = await fold(state, intent, p), { user, system } = process.cpuUsage(start)
    if (out.ok !== (intent === 'transition')) throw new Error(`${name}: ${out.code}`)
    if (i >= WARM) ms.push((user + system) / 1000)
    if (!again && out.state) state = out.state
  }
  const [calls, bytes] = hashed().map((n, i) => (n - before[i]!) / count) as [number, number]
  ms.sort((a, b) => a - b)
  row([name, accounts, ...[0, 0.1, 0.5].map(q => ms[Math.floor(q * count)]!.toFixed(1)), calls.toFixed(0), (bytes / 1024).toFixed(0), `${load.toFixed(0)}-${loadavg()[0]!.toFixed(0)}`])
}

console.log(`${new Date().toISOString().slice(0, 16)}, ${cpus()[0]!.model}, ${availableParallelism()} threads, node ${process.version}. ${count} folds a row, CPU ms`)
row(['', 'accounts', 'fastest', 'p10', 'median', 'hashes', 'KB hashed', 'load'])
for (const accounts of args.accounts.split(',').map(Number)) {
  const payers = Array.from({ length: Math.min(64, accounts) }, () => keySigner(createLogIdentity())), stranger = (i: number) => sha256(utf8('stranger ' + i))
  const coin = asset(TEST_LEDGER, payers[0]!.principalId, { name: 'bench', supply: 'fixed' }), { resourceId } = coin
  const state = genesisState({ ...TEST_LEDGER, resources: [coin], accounts: [...payers.map(p => p.principalId), ...Array.from({ length: accounts - payers.length }, (_, i) => stranger(i))]
    .map(principalId => ({ principalId, resourceId, amount: 1_000_000n })) })
  const paid = (i: number) => { const by = payers[i % payers.length]!
    return transitionPayload(signTransition(TEST_LEDGER, pay({ from: by.principalId, to: stranger(i), resourceId, amount: BigInt(i + 1) }), [by])) }
  // The first payment puts the whole genesis into the tree
  const first = await fold(state, 'transition', paid(count + WARM))
  if (!first.state) throw new Error('pay: ' + first.code)
  await measure('start', accounts, first.state, () => null, { intent: 'none' })
  await measure('pay', accounts, first.state, paid)
}
const { p, lock, buyer, seller } = escrowLedger(), locked = transitionPayload(signTransition(TEST_LEDGER, lock, [buyer], [seller])), before = genesisState(p.genesis)
// The interpreter is compiled off the first call, which asks for it
await fold(before, 'transition', locked)
await measure('lock', 0, before, () => locked, { again: true })

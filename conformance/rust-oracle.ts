import { execFileSync } from 'node:child_process'
import { appendFileSync, readFileSync } from 'node:fs'
import { homedir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { toHex } from '@chronolog-ledger/core'
import { ContentAddressedStore, FuelMeter, MemoryBytesStore, WasmSandbox } from '@chronolog/peer-session/kernel'

/**
 * The ledger's rules in Rust (`crates/ledger`) behind the Lean oracle's line format (`crates/ledger/oracle`),
 * built for this machine and as the module a replica would run, in Chronolog's metered sandbox.
 */
const crate = fileURLToPath(new URL('../crates/ledger/', import.meta.url))
function build(...target: string[]) {
  execFileSync('cargo', ['build', '--quiet', '--locked', '--release', '-p', 'ledger-oracle', ...target],
    { cwd: crate, env: { CARGO_BUILD_JOBS: '4', ...process.env, PATH: join(homedir(), '.cargo/bin') + ':' + process.env.PATH } })
}
/** The commands it answers. */
export const RUST_COMMANDS = ['run', 'genesis', 'tx', 'statement', 'proof-check', 'finding'] as const
/** `crl-request` makes a request up (`programs.rs`) and decides nothing. */
export type RustCommand = typeof RUST_COMMANDS[number] | 'crl-request'

// While the suite is loaded, since a build on a busy machine takes longer than a test may
build()
build('--target', 'wasm32-unknown-unknown')
const bin = crate + 'target/release/ledger-oracle'
/** A folder that gets every request the suites ask, a file for each command (`scripts/ledger-faults.mjs`). */
const record = process.env.LEDGER_ORACLE_RECORD
export function native(command: RustCommand, lines: readonly Uint8Array[]): string[] {
  const input = lines.map(l => toHex(l) + '\n').join('')
  if (record && command !== 'crl-request') appendFileSync(join(record, command), input)
  return execFileSync(bin, [command], { encoding: 'utf8', maxBuffer: 256 << 20, input }).trimEnd().split('\n')
}

export const MODULE = crate + 'target/wasm32-unknown-unknown/release/ledger_oracle.wasm'
/** The module in the sandbox: `ask` gives its answer as a value, and the fuel it took. */
export async function metered() {
  const module = new Uint8Array(readFileSync(MODULE))
  const cas = new ContentAddressedStore({ store: new MemoryBytesStore() }), hash = await cas.put(module, [], 'public'), sandbox = new WasmSandbox()
  const call = (request: string, fuel: FuelMeter) => sandbox.invokeJson(hash, 'answer', request, { cas, readPartition: 'any', writePartition: 'public', readOnly: false,
    maxMemoryBytes: 256 << 20, fuel, onMissingCas: (h: string) => { throw new Error('missing CAS ' + h) } }) as unknown
  // A large module compiles off the call, which then runs again (`PendingWasmCompileError`)
  try { call('none ', new FuelMeter(1e9)) } catch (error) {
    const pending = error as { code?: string; compile?: () => Promise<void> }
    if (pending.code !== 'PENDING_WASM_COMPILE') throw error
    await pending.compile!()
  }
  return {
    ask(command: RustCommand, line: Uint8Array) {
      const fuel = new FuelMeter(1e12)
      return { answer: call(command + ' ' + toHex(line), fuel), fuel: fuel.used }
    },
  }
}

/// <reference lib="dom" />
import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { homedir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'

/** The ledger's rules and the contracts in Rust (`crates`), for suites and demos in this repository, which build them from their source. Node only. */
export const CRATES = fileURLToPath(new URL('../../../crates/', import.meta.url))
/** Set once all is built for a whole run of tests, whose workers would each wait for Cargo (`scripts/build-rust.ts`). */
export const BUILT = 'LEDGER_RUST_BUILT'
const done = new Set<string>()
function once(command: string, args: readonly string[]): void {
  const what = args.join(' ')
  if (process.env[BUILT] || done.has(what)) return
  execFileSync(command, args, { cwd: CRATES, env: { CARGO_BUILD_JOBS: '4', ...process.env, CARGO_TARGET_DIR: CRATES + 'target', PATH: join(homedir(), '.cargo/bin') + ':' + process.env.PATH } })
  done.add(what)
}
/** The oracle for this machine; where it is. */
export function buildOracle(): string {
  once('cargo', ['build', '--quiet', '--locked', '--release', '-p', 'ledger-oracle'])
  return CRATES + 'target/release/ledger-oracle'
}
/** A module of the rules (`ledger-module`, `ledger-worlds`), or a contract; where it is. */
export function buildModule(kind: 'rules' | 'contracts', name: string): string {
  once('./build.sh', [kind])
  return CRATES + `target/wasm32-unknown-unknown/${kind === 'rules' ? 'release' : 'contract'}/${name.replaceAll('-', '_')}.wasm`
}

/** The contract of that name (`crates/contracts`), as anybody brings it to a ledger. */
export function contract(name: string): Uint8Array {
  const bytes = read.get(name) ?? new Uint8Array(readFileSync(buildModule('contracts', name)))
  read.set(name, bytes)
  return bytes
}
const read = new Map<string, Uint8Array>()

/** A module of ours that takes bytes at `alloc` and gives bytes back. */
export type Exports = { memory: WebAssembly.Memory; alloc(n: number): number } & Record<string, (...x: number[]) => bigint | number>
export function put(e: Exports, data: Uint8Array): number {
  const at = e.alloc(data.length) >>> 0
  // Memory that grew is another buffer
  new Uint8Array(e.memory.buffer, at, data.length).set(data)
  return at
}
export function taken(e: Exports, out: bigint | number): Uint8Array {
  const at = BigInt(out)
  return new Uint8Array(e.memory.buffer, Number(at >> 32n), Number(at & 0xffffffffn)).slice()
}

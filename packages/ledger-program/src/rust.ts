/// <reference lib="dom" />
import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { homedir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'

/** The ledger's rules in Rust (`crates/ledger`), for suites and demos in this repository, which build them from their source. Node only. */
export const CRATE = fileURLToPath(new URL('../../../crates/ledger/', import.meta.url))
const WASM = 'wasm32-unknown-unknown'
/** Set once the crate is built for a whole run of tests, whose workers would each wait for Cargo (`scripts/build-rust.ts`). */
export const BUILT = 'LEDGER_RUST_BUILT'
export function build(...what: string[]): void {
  if (process.env[BUILT]) return
  execFileSync('cargo', ['build', '--quiet', '--locked', '--release', ...what],
    { cwd: CRATE, env: { CARGO_BUILD_JOBS: '4', ...process.env, CARGO_TARGET_DIR: CRATE + 'target', PATH: join(homedir(), '.cargo/bin') + ':' + process.env.PATH } })
}
/** Builds packages of the crate as modules, and says where they are. */
export function buildModules<const T extends readonly string[]>(...names: T): { [K in keyof T]: string } {
  build(...names.flatMap(name => ['-p', name]), '--target', WASM)
  return names.map(name => CRATE + `target/${WASM}/release/${name.replaceAll('-', '_')}.wasm`) as { [K in keyof T]: string }
}

/** The contract of that name (`crates/contracts`), as anybody brings it to a ledger. */
export function contract(name: string): Uint8Array {
  const at = fileURLToPath(new URL('../../../crates/contracts/', import.meta.url))
  if (!process.env[BUILT] && !built.size) execFileSync(fileURLToPath(new URL('../../../scripts/contracts.sh', import.meta.url)), ['build'])
  const bytes = built.get(name) ?? new Uint8Array(readFileSync(at + `target/${WASM}/release/${name}.wasm`))
  built.set(name, bytes)
  return bytes
}
const built = new Map<string, Uint8Array>()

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

import { execFileSync } from 'node:child_process'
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

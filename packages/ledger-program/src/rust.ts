import { execFileSync } from 'node:child_process'
import { readdirSync, readFileSync } from 'node:fs'
import { homedir } from 'node:os'
import { basename, join } from 'node:path'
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
/** A module of the rules (`rules-module`, `book-module`, `rules-writer`; `rules-worlds` is for `conformance/rust-oracle.ts`), or a contract; where it is. */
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
/** All that there are here: the crates that make themselves one with a macro of `crates/contract`. */
export function contracts(): string[] {
  const isOne = (folder: string) => /^contract::program/mu.test(readFileSync(join(folder, 'src/lib.rs'), 'utf8'))
  const folders = [CRATES + 'obedient', ...['contracts', 'examples'].flatMap(kind => readdirSync(CRATES + kind).map(name => CRATES + kind + '/' + name))]
  return folders.filter(isOne).map(folder => basename(folder))
}

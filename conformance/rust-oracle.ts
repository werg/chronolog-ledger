import { execFileSync } from 'node:child_process'
import { appendFileSync, readFileSync } from 'node:fs'
import { homedir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { toHex } from '@chronolog-ledger/core'

/**
 * The ledger's rules in Rust (`crates/ledger`) for the suites: behind the Lean oracle's line format
 * (`crates/ledger/oracle`), for this machine and as a module, and as the program a replica runs (`crates/ledger/module`).
 */
const crate = fileURLToPath(new URL('../crates/ledger/', import.meta.url))
function build(...what: string[]) {
  execFileSync('cargo', ['build', '--quiet', '--locked', '--release', ...what],
    { cwd: crate, env: { CARGO_BUILD_JOBS: '4', ...process.env, CARGO_TARGET_DIR: crate + 'target', PATH: join(homedir(), '.cargo/bin') + ':' + process.env.PATH } })
}
// While the suite is loaded, since a build on a busy machine takes longer than a test may
build('-p', 'ledger-oracle')
build('-p', 'ledger-oracle', '-p', 'ledger-module', '--target', 'wasm32-unknown-unknown')
const wasm = (name: string) => crate + `target/wasm32-unknown-unknown/release/${name}.wasm`
export const MODULE = wasm('ledger_module')

/** The commands that Lean answers too. */
export const RUST_COMMANDS = ['run', 'genesis', 'tx', 'statement'] as const
/** `transcript` runs the facts through the program's messages, `prove` shows rows of a state, and `crl-request` makes a request up (`programs.rs`). */
export type RustCommand = typeof RUST_COMMANDS[number] | 'transcript' | 'prove' | 'crl-request'
/** A folder that gets every request the suites ask, a file for each command (`scripts/ledger-faults.mjs`). */
const record = process.env.LEDGER_ORACLE_RECORD
export function native(command: RustCommand, lines: readonly Uint8Array[]): string[] {
  const input = lines.map(l => toHex(l) + '\n').join('')
  if (record && command !== 'crl-request') appendFileSync(join(record, command), input)
  return execFileSync(crate + 'target/release/ledger-oracle', [command], { encoding: 'utf8', maxBuffer: 1 << 30, input }).trimEnd().split('\n')
}

type Exports = { memory: WebAssembly.Memory; alloc(n: number): number } & Record<string, (...x: number[]) => bigint>
const instance = (path: string) => new WebAssembly.Instance(new WebAssembly.Module(readFileSync(path))).exports as unknown as Exports
function put(e: Exports, data: Uint8Array): number {
  const at = e.alloc(data.length) >>> 0
  new Uint8Array(e.memory.buffer, at, data.length).set(data)
  return at
}
const taken = (e: Exports, out: bigint) => new Uint8Array(e.memory.buffer, Number(out >> 32n), Number(out & 0xffffffffn)).slice()

const oracle = instance(wasm('ledger_oracle')), utf8 = (s: string) => new TextEncoder().encode(s), text = (b: Uint8Array) => new TextDecoder().decode(b)
/** What `native` answers, from the module. Null for what is no request. */
export function inModule(command: RustCommand, line: Uint8Array): unknown {
  put(oracle, utf8(command + ' ' + toHex(line)))
  const answer = taken(oracle, oracle.answer!())
  return answer.length ? JSON.parse(text(answer)) as unknown : null
}
/** A ledger that takes one step after another, for whoever makes up the next one from what the last one left. */
export class Ledger {
  private readonly at: number
  constructor(request: Uint8Array) {
    put(oracle, request)
    this.at = Number(oracle.open!())
    if (this.at < 0) throw new TypeError('no request')
  }
  step(step: Uint8Array): unknown {
    put(oracle, step)
    const row = taken(oracle, oracle.step!(this.at))
    if (!row.length) throw new TypeError('no step, or a fault')
    return JSON.parse(text(row)) as unknown
  }
  row(table: string, key: Uint8Array): Uint8Array | null {
    put(oracle, Uint8Array.from([...utf8(table + '/'), ...key]))
    const row = taken(oracle, oracle.row!(this.at))
    return row.length ? row : null
  }
  close(): void { oracle.close!(this.at) }
}

/** One instance of the program, as a host has it. */
export class Program {
  private readonly e = instance(MODULE)
  call(message: Uint8Array): Uint8Array {
    const at = put(this.e, message)
    return taken(this.e, this.e.call!(at, message.length))
  }
}

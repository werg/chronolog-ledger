import { execFileSync } from 'node:child_process'
import { appendFileSync, readFileSync } from 'node:fs'
import { join } from 'node:path'
import { toHex } from '@chronolog-ledger/core'
import { build, buildModules, CRATE, put, taken, type Exports } from '@chronolog-ledger/ledger-program/rust'
import { oracle as open } from '@chronolog-ledger/ledger-program/world'

/**
 * The ledger's rules in Rust (`crates/ledger`) for the suites: behind the Lean oracle's line format
 * (`crates/ledger/oracle`), for this machine and as a module, and as the program a replica runs (`crates/ledger/module`).
 */
// While the suite is loaded, since a build on a busy machine takes longer than a test may
build('-p', 'ledger-oracle')
export const [MODULE] = buildModules('ledger-module', 'ledger-oracle')

/** The commands that Lean answers too; `crl` is a program by itself. */
export const RUST_COMMANDS = ['run', 'genesis', 'tx', 'statement', 'crl'] as const
/** `transcript` runs the facts through the program's messages, `shown` has each judged by its evidence alone, `prove` shows rows of a state, and `crl-request` makes a request up (`programs.rs`). */
export type RustCommand = typeof RUST_COMMANDS[number] | 'transcript' | 'shown' | 'company' | 'prove' | 'crl-request'
/** A folder that gets every request the suites ask, a file for each command (`scripts/ledger-faults.mjs`). */
const record = process.env.LEDGER_ORACLE_RECORD
export function native(command: RustCommand, lines: readonly Uint8Array[]): string[] {
  const input = lines.map(l => toHex(l) + '\n').join('')
  if (record && command !== 'crl-request') appendFileSync(join(record, command), input)
  return execFileSync(CRATE + 'target/release/ledger-oracle', [command], { encoding: 'utf8', maxBuffer: 1 << 30, input }).trimEnd().split('\n')
}

const oracle = open(), utf8 = (s: string) => new TextEncoder().encode(s), text = (b: Uint8Array) => new TextDecoder().decode(b)
/** All that a host and the program say to each other over each step, message and answer. None if the program cannot be told what the steps say of time or roles. */
export type Talk = readonly (readonly [message: string, answer: string])[]
export const transcript = (request: Uint8Array) => JSON.parse(native('transcript', [request])[0]!) as Talk[]
/** The same of a program that is shown each step and has nothing else. It stops there if that is not what became of the step; none for what cannot be shown. */
export const shownTo = (request: Uint8Array) => JSON.parse(native('shown', [request])[0]!) as Talk[]
/** The same for several ledgers that share a host and a program, which keep what they learned from those before. */
export const inCompany = (requests: readonly Uint8Array[]) => native('company', requests).map(l => JSON.parse(l) as Talk[])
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
  row(topic: string, table: string, key: Uint8Array): Uint8Array | null {
    put(oracle, Uint8Array.from([...utf8(topic + ' ' + table + ' '), ...key]))
    const row = taken(oracle, oracle.row!(this.at))
    return row.length ? row : null
  }
  close(): void { oracle.close!(this.at) }
}

/** One instance of the program, as a host has it. */
export class Program {
  private readonly e = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(MODULE))).exports as unknown as Exports
  call(message: Uint8Array): Uint8Array {
    const at = put(this.e, message)
    return taken(this.e, this.e.call!(at, message.length))
  }
}

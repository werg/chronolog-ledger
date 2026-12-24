import { execFileSync } from 'node:child_process'
import { appendFileSync, readFileSync } from 'node:fs'
import { join } from 'node:path'
import { fromHex, toHex } from '@chronolog-ledger/core'
import { build, buildModules, CRATE } from '@chronolog-ledger/ledger-program/rust'
import { put, taken, type Exports } from '@chronolog-ledger/ledger-program/wasm'
import { oracle as open } from '@chronolog-ledger/ledger-program/world'

/**
 * The ledger's rules in Rust (`crates/ledger`) for the suites: behind the Lean oracle's line format
 * (`crates/ledger/oracle`), for this machine and as a module, and as the program a replica runs (`crates/ledger/module`).
 */
build('-p', 'ledger-oracle')
export const [MODULE] = buildModules('ledger-module', 'ledger-worlds')

/** The commands that Lean answers too. */
export const RUST_COMMANDS = ['run', 'genesis', 'tx', 'statement'] as const
/** `transcript` runs the facts through the program's messages, `shown` has each judged by its evidence alone, `prove` shows rows of a state,
 *  and `given` is a request to run with all that Lean is given for it. */
export type RustCommand = typeof RUST_COMMANDS[number] | 'given' | 'transcript' | 'shown' | 'company' | 'prove'
/** A folder that gets every request the suites ask, a file for each command (`scripts/ledger-faults.mjs`). */
const record = process.env.LEDGER_ORACLE_RECORD
export function native(command: RustCommand, lines: readonly Uint8Array[]): string[] {
  const input = lines.map(l => toHex(l) + '\n').join('')
  if (record) appendFileSync(join(record, command), input)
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
/**
 * What a host says to the program over each step of a ledger, said to the module and to the same Rust built for this machine: they answer alike, to the byte. So does
 * whoever is shown a step and has nothing else.
 */
export function alike(request: Uint8Array, program = new Program()): { readonly messages: number; readonly judged: number } {
  const talk = transcript(request).flat(), shown = shownTo(request)
  for (const [i, [message, answer]] of [...talk, ...shown.flat()].entries()) {
    const said = toHex(program.call(fromHex(message)))
    if (said !== answer) throw new Error(`message ${i} of ${talk.length}: the module answers ${said.slice(0, 400)}, and not ${answer.slice(0, 400)}`)
  }
  return { messages: talk.length, judged: shown.filter(t => t.length).length }
}

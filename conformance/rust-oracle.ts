import { readFileSync } from 'node:fs'
import { contentRef, encodeLedgerCbor, toCbor, toHex, type Bytes32 } from '@chronolog-ledger/core'
import { buildModule, contract, contracts } from '@chronolog-ledger/ledger-program/rust'
import { put, taken, type Exports } from '@chronolog-ledger/ledger-program/wasm'
import { host as runner, known } from '@chronolog-ledger/ledger-program/world'

/** The three layers of a ledger in Rust on plain rows (`crates/rules/oracle`), as Chronolog's runner and the model in Lean are compared with them. */

const text = (b: Uint8Array) => new TextDecoder().decode(b)
const at = (from: number, n: number) => new Uint8Array(e.memory.buffer, from >>> 0, n).slice()
/** What another program says when a contract asks it, which only Chronolog's runner can tell. */
const verdictOf = (module: Bytes32, message: Uint8Array): Uint8Array | null => runner.program!(toHex(module))?.verdict(message, runner) ?? null
let said: Uint8Array = new Uint8Array()
const e = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(buildModule('rules', 'rules-worlds'))), { host: {
  failed: (why: number, n: number) => { throw new Error('rules-oracle: ' + text(at(why, n))) },
  verify: (by: number, message: number, n: number, signature: number, m: number) => Number(known.verify(at(by, 32), at(message, n), at(signature, m))),
  verdict: (module: number, message: number, n: number) => {
    const answer = verdictOf(at(module, 32), at(message, n))
    said = answer ?? new Uint8Array()
    return answer?.length ?? -1
  },
  answer: (to: number) => { new Uint8Array(e.memory.buffer, to >>> 0, said.length).set(said) },
} }).exports as unknown as Exports
e.begin!()
const cat = (a: Uint8Array, b: Uint8Array) => { const all = new Uint8Array(a.length + b.length); all.set(a); all.set(b, a.length); return all }
/** From now on entries can ask it. */
export function declare(wasm: Uint8Array): void {
  put(e, cat(contentRef(wasm), wasm))
  e.declare!()
}
for (const name of contracts()) declare(contract(name))

function ask(command: string, request: Uint8Array): Uint8Array | null {
  put(e, cat(new TextEncoder().encode(command + ' '), request))
  const answer = taken(e, e.answer!())
  return answer.length ? answer : null
}
/** The commands that Lean answers too. */
export const LEAN_COMMANDS = ['run', 'genesis', 'tx', 'statement'] as const
/** The answer to a request, or null for what is none. */
export function rust(command: typeof LEAN_COMMANDS[number], request: Uint8Array): unknown {
  const answer = ask(command, request)
  return answer && JSON.parse(text(answer)) as unknown
}
/** A request to run, with all that Lean is given for it: whose signatures hold, what contracts said and wrote, and what the rules are known by. */
export function given(request: Uint8Array): Uint8Array {
  const all = ask('given', request)
  if (!all) throw new TypeError('no request')
  return all
}
/** A ledger that takes one step after another, for whoever makes up the next one from what the last one left. */
export class Ledger {
  private readonly at: number
  constructor(request: Uint8Array) {
    put(e, request)
    this.at = Number(e.open!())
    if (this.at < 0) throw new TypeError('no request')
    gone.register(this, this.at)
  }
  step(step: Uint8Array): unknown {
    put(e, step)
    const row = taken(e, e.step!(this.at))
    if (!row.length) throw new TypeError('no step, or a fault')
    return JSON.parse(text(row)) as unknown
  }
  row(...key: readonly [topic: string, table: string, key: Uint8Array]): Uint8Array | null {
    put(e, encodeLedgerCbor(toCbor(key)))
    const row = taken(e, e.row!(this.at))
    return row.length ? row : null
  }
}
const gone = new FinalizationRegistry<number>(at => { e.close!(at) })

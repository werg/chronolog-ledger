import { encodeLedgerCbor, toCbor } from '@chronolog-ledger/core'
import { put, taken } from '@chronolog-ledger/ledger-program/wasm'
import { askOracle, oracle as open } from '@chronolog-ledger/ledger-program/world'

/** The ledger's rules in Rust on plain rows (`crates/ledger/oracle`), as Chronolog's runner and the model in Lean are compared with them. */

const text = (b: Uint8Array) => new TextDecoder().decode(b)
/** The commands that Lean answers too. */
export const LEAN_COMMANDS = ['run', 'genesis', 'tx', 'statement'] as const
/** The answer to a request, or null for what is none. */
export function rust(command: typeof LEAN_COMMANDS[number], request: Uint8Array): unknown {
  const answer = askOracle(command, request)
  return answer && JSON.parse(text(answer)) as unknown
}
/** A request to run, with all that Lean is given for it: whose signatures hold, what programs said, and which findings hold. */
export function given(request: Uint8Array): Uint8Array {
  const all = askOracle('given', request)
  if (!all) throw new TypeError('no request')
  return all
}
/** A ledger that takes one step after another, for whoever makes up the next one from what the last one left. */
export class Ledger {
  private readonly oracle = open()
  private readonly at: number
  constructor(request: Uint8Array) {
    put(this.oracle, request)
    this.at = Number(this.oracle.open!())
    if (this.at < 0) throw new TypeError('no request')
  }
  step(step: Uint8Array): unknown {
    put(this.oracle, step)
    const row = taken(this.oracle, this.oracle.step!(this.at))
    if (!row.length) throw new TypeError('no step, or a fault')
    return JSON.parse(text(row)) as unknown
  }
  row(...key: readonly [topic: string, table: string, key: Uint8Array]): Uint8Array | null {
    put(this.oracle, encodeLedgerCbor(toCbor(key)))
    const row = taken(this.oracle, this.oracle.row!(this.at))
    return row.length ? row : null
  }
}

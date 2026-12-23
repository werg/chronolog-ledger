import { readFile } from 'node:fs/promises'
import { buildModules } from '@chronolog-ledger/ledger-program/rust'

let program: Promise<Uint8Array> | undefined
/** The ledger's program, built from the tree (`crates/ledger/module`): a module that a new ledger's binding names (`LedgerSession.bind`). Node only. */
export function loadLedgerProgram(): Promise<Uint8Array> {
  return program ??= readFile(buildModules('ledger-module')[0]).then(bytes => new Uint8Array(bytes))
}

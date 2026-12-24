import { readFile } from 'node:fs/promises'
import { contentRef } from '@chronolog-ledger/core'
import { buildModule, contract } from '@chronolog-ledger/ledger-program/rust'

let program: Promise<Uint8Array> | undefined
/** The ledger's program, built from the tree (`crates/ledger/module`): a module that a new ledger's binding names (`LedgerSession.bind`). Node only. */
export function loadLedgerProgram(): Promise<Uint8Array> {
  return program ??= readFile(buildModule('rules', 'ledger-module')).then(bytes => new Uint8Array(bytes))
}
/** A contract of the kit, such as `account`, and the name that every ledger has for it. A genesis or a transition brings its bytes. Node only. */
export function loadContract(name: string): { readonly id: Uint8Array; readonly bytes: Uint8Array } {
  const bytes = contract(name)
  return { id: contentRef(bytes), bytes }
}

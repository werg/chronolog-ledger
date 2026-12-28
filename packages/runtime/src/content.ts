import { readFile } from 'node:fs/promises'
import { contentRef } from '@chronolog-ledger/core'
import { buildModule, contract } from '@chronolog-ledger/ledger-program/rust'
import type { LedgerPrograms } from './ledger-session.js'

let programs: Promise<LedgerPrograms> | undefined
const bytesOf = async (name: string) => new Uint8Array(await readFile(buildModule('rules', name)))
/** The ledger's own programs, built from the tree (`crates/rules/module`, `crates/book/module`), for `LedgerSession.bind`. Node only. */
export function loadLedgerPrograms(): Promise<LedgerPrograms> {
  return programs ??= Promise.all([bytesOf('rules-module'), bytesOf('book-module')]).then(([rules, book]) => ({ rules, book }))
}
/** A contract of the kit, such as `account`, and the name that every ledger has for it. Whoever enters a deal that asks it holds its bytes (`LedgerSession.putContent`), and the log hands them on. Node only. */
export function loadContract(name: string): { readonly id: Uint8Array; readonly bytes: Uint8Array } {
  const bytes = contract(name)
  return { id: contentRef(bytes), bytes }
}

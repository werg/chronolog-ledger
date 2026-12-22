import { readFile } from 'node:fs/promises'
import { sha256, toHex } from '@chronolog-ledger/core'
import { bundleLedgerReducer } from '../../ledger-program/src/bundle.js'
import type { LedgerContent } from './ledger-session.js'
import { CRL_INTERPRETER_SHA256 } from './wasm-interpreter.js'

let content: Promise<LedgerContent> | undefined
/** The production reducer bundle and the pinned interpreter, built and read from the tree (Node only). */
export function loadLedgerContent(): Promise<LedgerContent> {
  content ??= (async () => {
    const interpreter = new Uint8Array(await readFile(new URL(
      '../../../crates/crl-interpreter/target/wasm32-unknown-unknown/release/crl_interpreter.wasm', import.meta.url)))
    if (toHex(sha256(interpreter)) !== CRL_INTERPRETER_SHA256) throw new Error('CRL interpreter digest mismatch')
    return { program: new TextEncoder().encode(await bundleLedgerReducer()), interpreter }
  })()
  return content
}

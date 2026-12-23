import { readFile } from 'node:fs/promises'
import { sha256, toHex } from '@chronolog-ledger/core'
import type { LedgerContent } from './ledger-session.js'
import { CRL_INTERPRETER_SHA256 } from './wasm-interpreter.js'

let content: Promise<LedgerContent> | undefined
/** `content.ts` as the released package has it (`scripts/package.ts`): the program and the pinned interpreter it ships, instead of a build of the sources. */
export function loadLedgerContent(): Promise<LedgerContent> {
  content ??= (async () => {
    const [program, interpreter] = await Promise.all(['ledger-program.mjs', 'crl_interpreter.wasm'].map(async name => new Uint8Array(await readFile(new URL('./content/' + name, import.meta.url)))))
    if (toHex(sha256(interpreter!)) !== CRL_INTERPRETER_SHA256) throw new Error('CRL interpreter digest mismatch')
    return { program: program!, interpreter: interpreter! }
  })()
  return content
}

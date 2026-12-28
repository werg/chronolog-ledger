/**
 * The files a page ships to have a ledger, each complete in itself: a Tendriller page copies its
 * `worker-extensions.mjs` as it is, and an encrypted page runs it from a blob, where neither an import
 * map nor a relative import works.
 */
import { fileURLToPath } from 'node:url'
import { build } from 'esbuild'
import { contentRef, toHex } from '@chronolog-ledger/core'
import { loadContract, loadLedgerPrograms } from '@chronolog-ledger/runtime'
import { casRef, ContentAddressedStore, MemoryBytesStore, putBlobDag } from '@chronolog/peer-session/kernel'

const here = (path: string) => fileURLToPath(new URL(path, import.meta.url))
async function bundle(entry: { stdin: string } | { file: string }): Promise<string> {
  const result = await build({
    ...('file' in entry ? { entryPoints: [here(entry.file)] } : { stdin: { contents: entry.stdin, resolveDir: here('.'), loader: 'ts' as const } }),
    absWorkingDir: here('../../..'), bundle: true, write: false, format: 'esm', platform: 'browser', target: 'es2022', minify: true, legalComments: 'none', charset: 'utf8', logLevel: 'silent',
    // Chronolog's compiler for native Node hosts asks for `module` behind a check that is false in a browser. `binaryen`, 10 MB,
    // is loaded only to compile processes that can pause, which a page does not do; Tendriller leaves it out of its bundles too
    external: ['module', 'binaryen'],
  })
  return result.outputFiles[0]!.text
}

export interface PageFiles {
  /** Runs in the page's Worker: the session and the wallet. The rules are not in it, since every device takes them from the log. */
  readonly 'worker-extensions.mjs': string
  /** For the page's own code: the client, and the kit to draw up plans and read what contracts say with. */
  readonly 'ledger.mjs': string
  /** The rules and the money book that a new ledger starts with, for `setUp`. Nobody else loads them. */
  readonly 'rules.wasm': Uint8Array
  readonly 'book.wasm': Uint8Array
  /** The contract of accounts that several decide about, for `setUp` or whoever brings it later (`bring`). */
  readonly 'account.wasm': Uint8Array
  /** That of accounts for something set aside. */
  readonly 'terms.wasm': Uint8Array
}
export async function buildPageFiles(): Promise<PageFiles> {
  const account = loadContract('account'), terms = loadContract('terms')
  const [worker, client, { rules, book }] = await Promise.all([
    bundle({ stdin: `import { fromHex } from '@chronolog-ledger/core'\nimport { ledgerExtension } from './worker.js'\nexport default ledgerExtension({ accountProgram: fromHex('${toHex(account.id)}'), termsProgram: fromHex('${toHex(terms.id)}') })\n` }), bundle({ file: './client.ts' }), loadLedgerPrograms()])
  return { 'worker-extensions.mjs': worker, 'ledger.mjs': client, 'rules.wasm': rules, 'book.wasm': book, 'account.wasm': account.bytes, 'terms.wasm': terms.bytes }
}

/**
 * What stands for the names in `tendriller/money.ts` and `tendriller/approve.ts`, for esbuild's `define`: where a log has the ledger's programs, which `tell` puts there from the
 * files that it is given, and what a ledger knows the programs for accounts and for what is set aside by.
 */
export async function programNames(rules: Uint8Array, book: Uint8Array, account: Uint8Array, terms: Uint8Array): Promise<Record<string, string>> {
  const cas = new ContentAddressedStore({ store: new MemoryBytesStore() })
  // Where it is stored is a hash over its blocks, and a ledger knows it by the hash of its bytes
  const ref = async (bytes: Uint8Array): Promise<string> => JSON.stringify(casRef((await putBlobDag(cas, bytes, 'public')).hash))
  return { RULES_PROGRAM: await ref(rules), BOOK_PROGRAM: await ref(book), ACCOUNT_PROGRAM: await ref(account), ACCOUNT_ID: JSON.stringify(toHex(contentRef(account))), TERMS_ID: JSON.stringify(toHex(contentRef(terms))) }
}

/**
 * The files a page ships to have a ledger, each complete in itself: a Tendriller page copies its
 * `worker-extensions.mjs` as it is, and an encrypted page runs it from a blob, where neither an import
 * map nor a relative import works.
 */
import { fileURLToPath } from 'node:url'
import { build } from 'esbuild'
import { toHex } from '@chronolog-ledger/core'
import { loadContract, loadLedgerProgram } from '@chronolog-ledger/runtime'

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
  /** For the page's own code: the client, and the kit to draw up plans and read what things say with. */
  readonly 'ledger.mjs': string
  /** The rules a new ledger starts with, for `setUp`. Nobody else loads it. */
  readonly 'ledger.wasm': Uint8Array
  /** The contract of accounts that several decide about, for the genesis of `setUp` or whoever brings it later. */
  readonly 'account.wasm': Uint8Array
}
export async function buildPageFiles(): Promise<PageFiles> {
  const account = loadContract('account')
  const [worker, client, program] = await Promise.all([
    bundle({ stdin: `import { fromHex } from '@chronolog-ledger/core'\nimport { ledgerExtension } from './worker.js'\nexport default ledgerExtension({ accountProgram: fromHex('${toHex(account.id)}') })\n` }), bundle({ file: './client.ts' }), loadLedgerProgram()])
  return { 'worker-extensions.mjs': worker, 'ledger.mjs': client, 'ledger.wasm': program, 'account.wasm': account.bytes }
}

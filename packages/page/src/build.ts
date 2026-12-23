/**
 * The two files a page ships to have a ledger, each complete in itself: a Tendriller page copies its
 * `worker-extensions.mjs` as it is, and an encrypted page runs it from a blob, where neither an import
 * map nor a relative import works.
 */
import { fileURLToPath } from 'node:url'
import { build } from 'esbuild'
import { loadLedgerContent } from '@chronolog-ledger/runtime'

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
  /** Runs in the page's Worker: the session, the reducer it binds, the pinned interpreter and the wallet. */
  readonly 'worker-extensions.mjs': string
  /** For the page's own code: the client, and the kit to draw up plans and read objects with. */
  readonly 'ledger.mjs': string
}
export async function buildPageFiles(): Promise<PageFiles> {
  const { program, interpreter } = await loadLedgerContent()
  const [worker, client] = await Promise.all([
    bundle({ stdin: `import { ledgerExtension } from './worker.js'
const bytes = (base64: string) => Uint8Array.from(atob(base64), c => c.charCodeAt(0))
export default ledgerExtension({ program: new TextEncoder().encode(${JSON.stringify(new TextDecoder().decode(program))}), interpreter: bytes('${Buffer.from(interpreter).toString('base64')}') })
` }),
    bundle({ file: './client.ts' }),
  ])
  return { 'worker-extensions.mjs': worker, 'ledger.mjs': client }
}

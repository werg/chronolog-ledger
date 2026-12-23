/**
 * The two files a page ships to have a ledger, each complete in itself: a Tendriller page copies its
 * `worker-extensions.mjs` as it is, and an encrypted page runs it from a blob, where neither an import
 * map nor a relative import works.
 */
import { fileURLToPath } from 'node:url'
import { build, type Plugin } from 'esbuild'
import { loadLedgerContent } from '@chronolog-ledger/runtime'

/** A page compiles no program: Chronolog asks for its compiler (10 MB) only on a Node host, so a page's files leave it out, as Tendriller's own do. */
const noCompiler: Plugin = { name: 'no-compiler', setup(b) {
  b.onResolve({ filter: /^binaryen$/ }, x => x.kind === 'dynamic-import' ? { path: x.path, namespace: 'no-compiler' } : undefined)
  b.onLoad({ filter: /.*/, namespace: 'no-compiler' }, () => ({ contents: `const unavailable = () => { throw Object.assign(new Error('WASM_COMPILER_UNAVAILABLE'), { code: 'WASM_COMPILER_UNAVAILABLE' }) }
export default new Proxy(function () {}, { get: (_, name) => name === 'then' ? undefined : unavailable(), apply: unavailable, construct: unavailable })`, loader: 'js' }))
} }

const here = (path: string) => fileURLToPath(new URL(path, import.meta.url))
async function bundle(entry: { stdin: string } | { file: string }): Promise<string> {
  const result = await build({
    ...('file' in entry ? { entryPoints: [here(entry.file)] } : { stdin: { contents: entry.stdin, resolveDir: here('.'), loader: 'ts' as const } }),
    absWorkingDir: here('../../..'), bundle: true, write: false, format: 'esm', platform: 'browser', target: 'es2022', minify: true, legalComments: 'none', charset: 'utf8', logLevel: 'silent',
    // Chronolog's compiler for native Node hosts asks for it behind a check that is false in a browser
    external: ['module'], plugins: [noCompiler],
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

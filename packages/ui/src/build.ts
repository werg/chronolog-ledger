/** An app as files: for Tendriller's pages, and by itself to try it. */
import { readFile } from 'node:fs/promises'
import { createRequire } from 'node:module'
import { fileURLToPath } from 'node:url'
import { build } from 'esbuild'
import { casRef, ContentAddressedStore, MemoryBytesStore, putBlobDag } from '@chronolog/peer-session/kernel'
import { makeApp } from './app.js'
import { checkers } from './lean.js'

export interface TryAsked {
  /** What `lean-program` gave for it. */
  readonly program: string
  readonly module: string
  readonly title: string
  /** For an app over something else than a topic with its rules: a module that exports `over`, a function from `files` and the app's module to a `TryWorld`. */
  readonly over?: { readonly module: string; readonly files: Readonly<Record<string, Uint8Array>> }
  /** The address of an approval window, where the money is a passkey's. */
  readonly approval?: string
  /** `Board.spec.json` and `Board.release`, to have the log check it as a page's log does. */
  readonly release?: { readonly spec: Uint8Array; readonly release: Uint8Array; readonly other?: Uint8Array }
}
const here = (path: string) => fileURLToPath(new URL(path, import.meta.url))
type Made = Readonly<Record<string, string | Uint8Array>>
const virtual = (files: Made) => ({ name: 'made', setup(b: import('esbuild').PluginBuild) {
  b.onResolve({ filter: /^made:/ }, ({ path }) => ({ path, namespace: 'made' }))
  b.onLoad({ filter: /./, namespace: 'made' }, ({ path }) => ({ contents: files[path.slice(5)]!, loader: typeof files[path.slice(5)] === 'string' ? 'js' as const : 'binary' as const }))
} })
async function bundle(contents: string, files: Made = {}): Promise<string> {
  const made = await build({
    stdin: { contents, resolveDir: here('.'), loader: 'ts' }, absWorkingDir: here('../../..'), bundle: true, write: false, format: 'esm', platform: 'browser', target: 'es2022', minify: true, legalComments: 'none', charset: 'utf8', logLevel: 'silent',
    jsx: 'automatic', define: { 'process.env.NODE_ENV': '"production"' }, loader: { '.wasm': 'binary' }, plugins: [virtual(files)],
    // Chronolog's compilers for native hosts, which a page never loads
    external: ['module', 'binaryen'],
  })
  return made.outputFiles[0]!.text
}

/** What a tab loads: the entries by their names, and beside them the pieces of which few apps need each. */
async function inTab(entryPoints: Readonly<Record<string, string>>, end: '.js' | '.mjs'): Promise<Readonly<Record<string, string>>> {
  const made = await build({
    entryPoints, absWorkingDir: here('../../..'), outdir: '/', bundle: true, splitting: true, chunkNames: 'tab-[hash]', outExtension: { '.js': end }, write: false, format: 'esm', platform: 'browser', target: 'es2022', minify: true, legalComments: 'none',
    charset: 'utf8', jsx: 'automatic', logLevel: 'silent', define: { 'process.env.NODE_ENV': '"production"' }, loader: { '.css': 'text' }, external: ['module', 'binaryen'],
  })
  return Object.fromEntries(made.outputFiles.map(f => [f.path.slice(f.path.lastIndexOf('/') + 1), f.text]))
}
/** The part of `buildForTendriller` that isn't in the tab: for its Worker, its publisher and the approval window. */
export async function buildBehindTab(): Promise<Readonly<Record<string, string>>> {
  const runtime = await import('../../runtime/src/index.js'), account = runtime.loadContract('account')
  const refOf = async (bytes: Uint8Array) => casRef((await putBlobDag(new ContentAddressedStore({ store: new MemoryBytesStore() }), bytes, 'public')).hash)
  const made = await build({
    entryPoints: { worker: here('./tendriller/worker.ts'), owner: here('../../page/src/tendriller/owner.ts'), approve: here('../../page/src/tendriller/approve.ts'), money: here('../../page/src/tendriller/money.ts') }, absWorkingDir: here('../../..'), outdir: '/', bundle: true, write: false, format: 'esm',
    platform: 'browser', target: 'es2022', minify: true, legalComments: 'none', charset: 'utf8', jsx: 'automatic', define: { 'process.env.NODE_ENV': '"production"', LEDGER_PROGRAM: JSON.stringify(await refOf(await runtime.loadLedgerProgram())),
      // Where it is stored is a hash over its blocks, and a ledger knows it by the hash of its bytes
      ACCOUNT_PROGRAM: JSON.stringify(await refOf(account.bytes)), ACCOUNT_ID: JSON.stringify(Buffer.from(account.id).toString('hex')) }, external: ['@chronolog/*'],
  })
  return Object.fromEntries(made.outputFiles.map(f => [f.path.slice(f.path.lastIndexOf('/') + 1), f.text]))
}
/** What Tendriller has of this package, for its Worker, its tab and its publisher. Chronolog is the one that it has itself. */
export async function buildForTendriller(): Promise<Readonly<Record<string, string | Uint8Array>>> {
  const runtime = await import('../../runtime/src/index.js'), program = await runtime.loadLedgerProgram(), account = runtime.loadContract('account').bytes
  const [behind, tab] = await Promise.all([buildBehindTab(), inTab({ tab: here('./tendriller/tab.ts') }, '.js')])
  const types = await Promise.all(['worker', 'owner', 'tab', 'approve', 'money'].map(async name => [`${name}.d.ts`, await readFile(here(`./tendriller/types/${name}.d.ts`), 'utf8')] as const))
  const { checker, second } = await checkers(), guardWasm = await readFile(here('../wasm/guard.wasm'))
  return { ...behind, ...tab, ...Object.fromEntries(types), 'lean-program.wasm': checker, 'lean-second.wasm': second, 'ledger.wasm': program, 'account.wasm': account, 'guard.wasm': new Uint8Array(guardWasm) }
}

/** The app by itself (`tryApp`): two people's screens on one page, on a log that is only there. Any server of files will do. */
export async function buildTry(asked: TryAsked): Promise<Readonly<Record<string, string>>> {
  const made = makeApp(asked.program, asked.module), given = asked.release, { over } = asked, quickJs = createRequire(import.meta.url).resolve('@jitl/quickjs-ng-wasmfile-release-sync/wasm'), css = await readFile(here('./web/style.css'), 'utf8')
  if (made.reducer === null && !over) throw new Error(`${asked.module} is over no topic of its own, so it has to be said what it is over`)
  const [worker, page] = await Promise.all([
    bundle(`import * as lean from 'made:device'\nimport code from 'made:code'\n${over ? `import { over } from ${JSON.stringify(over.module)}\n${Object.keys(over.files).map((name, i) => `import f${i} from ${JSON.stringify(`made:${name}`)}\n`).join('')}` : "import reducer from 'made:reducer'\n"}import quickJs from ${JSON.stringify(quickJs)}\nimport { overTopic, tryApp } from './try.js'\n${given ? "import checker from 'made:checker'\nimport second from 'made:second'\nimport spec from 'made:spec'\nimport release from 'made:release'\n" : ''}${given?.other ? "import other from 'made:other'\n" : ''}await tryApp({ lean, code }, ${over ? `over({ ${Object.keys(over.files).map((name, i) => `${JSON.stringify(name)}: f${i}`).join(', ')} }, ${JSON.stringify(asked.module)})` : "overTopic('app', reducer)"}, { module: ${JSON.stringify(asked.module)}${given ? `, release: { checker, second, spec, release${given.other ? ', other' : ''} }` : ''} }, quickJs)`,
      { ...(given ? { ...given, ...await checkers() } : {}), ...over?.files, device: made.device, code: `export default ${JSON.stringify(made.device)}`, reducer: `export default ${JSON.stringify(made.reducer)}` }),
    inTab({ page: here('./try-page.ts') }, '.mjs'),
  ])
  const title = asked.title.replace(/[&<>]/gu, c => `&#${c.charCodeAt(0)};`)
  return { 'worker.mjs': worker, ...page, 'index.html': `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>${title}</title><style>${css}
body { margin: 0; } #a, #b { background: var(--page); min-height: 100vh; } @media (min-width: 1500px) { body { display: grid; grid-template-columns: 1fr 1fr; } #b { border-left: 1px solid var(--line); } }</style></head>
<body${asked.approval === undefined ? '' : ` data-approval="${encodeURI(asked.approval)}"`}><div id="a" class="ui"></div><div id="b" class="ui"></div><script type="module" src="./page.mjs"></script></body></html>` }
}

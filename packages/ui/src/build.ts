/** An app as files: for Tendriller's pages, and by itself to try it. */
import { readFile } from 'node:fs/promises'
import { createRequire } from 'node:module'
import { fileURLToPath } from 'node:url'
import { build } from 'esbuild'
import { makeApp } from './app.js'
import { checker } from './lean.js'

export interface TryAsked {
  /** What `lean-program` gave for it. */
  readonly program: string
  readonly module: string
  readonly title: string
  /** For an app over something else than a topic with its rules: a module that exports `over`, a function from `files` to a `TryWorld`. */
  readonly over?: { readonly module: string; readonly files: Readonly<Record<string, Uint8Array>> }
  /** `Board.spec.json` and `Board.release`, to have the log check it as a page's log does. */
  readonly release?: { readonly spec: Uint8Array; readonly release: Uint8Array }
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

/** A widget as the one text that an app has of it (`Ui.widget`), with the libraries in it. */
export async function buildWidget(file: string): Promise<string> {
  const made = await build({ entryPoints: [file], bundle: true, write: false, format: 'esm', platform: 'browser', target: 'es2022', minify: true, legalComments: 'none', jsx: 'automatic',
    define: { 'process.env.NODE_ENV': '"production"' }, loader: { '.css': 'text', '.svg': 'dataurl', '.woff2': 'dataurl' }, nodePaths: [here('../node_modules')] })
  return made.outputFiles[0]!.text
}

const FOR_TENDRILLER = ['worker', 'tab', 'owner', 'widget']
/** What Tendriller has of this package, for its Worker, its tab and its publisher. Chronolog is the one that it has itself. */
export async function buildForTendriller(): Promise<Readonly<Record<string, string | Uint8Array>>> {
  const made = await build({
    entryPoints: Object.fromEntries(FOR_TENDRILLER.map(name => [name, here(`./tendriller/${name}.ts`)])), absWorkingDir: here('../../..'), outdir: '/', bundle: true, write: false, format: 'esm',
    platform: 'browser', target: 'es2022', minify: true, legalComments: 'none', charset: 'utf8', jsx: 'automatic', define: { 'process.env.NODE_ENV': '"production"' }, loader: { '.css': 'text' }, external: ['@chronolog/*'],
  })
  const types = await Promise.all(FOR_TENDRILLER.map(async name => [`${name}.d.ts`, await readFile(here(`./tendriller/types/${name}.d.ts`), 'utf8')] as const))
  return { ...Object.fromEntries(made.outputFiles.map(f => [f.path.slice(f.path.lastIndexOf('/') + 1), f.text])), ...Object.fromEntries(types), 'lean-program.wasm': await checker() }
}

/** The app by itself (`tryApp`): two people's screens on one page, on a log that is only there. Any server of files will do. */
export async function buildTry(asked: TryAsked): Promise<Readonly<Record<'index.html' | 'worker.mjs' | 'page.mjs', string>>> {
  const made = makeApp(asked.program, asked.module), given = asked.release, { over } = asked, quickJs = createRequire(import.meta.url).resolve('@jitl/quickjs-ng-wasmfile-release-sync/wasm'), css = await readFile(here('./web/style.css'), 'utf8')
  if (made.reducer === null && !over) throw new Error(`${asked.module} is over no topic of its own, so it has to be said what it is over`)
  const [worker, page] = await Promise.all([
    bundle(`import * as lean from 'made:device'\n${over ? `import { over } from ${JSON.stringify(over.module)}\n${Object.keys(over.files).map((name, i) => `import f${i} from ${JSON.stringify(`made:${name}`)}\n`).join('')}` : "import reducer from 'made:reducer'\n"}import quickJs from ${JSON.stringify(quickJs)}\nimport { overTopic, tryApp } from './try.js'\n${given ? "import checker from 'made:checker'\nimport spec from 'made:spec'\nimport release from 'made:release'\n" : ''}await tryApp(lean, ${over ? `over({ ${Object.keys(over.files).map((name, i) => `${JSON.stringify(name)}: f${i}`).join(', ')} })` : "overTopic('app', reducer)"}, { module: ${JSON.stringify(asked.module)}${given ? ', release: { checker, spec, release }' : ''} }, quickJs)`,
      { ...(given ? { ...given, checker: await checker() } : {}), ...over?.files, device: made.device, reducer: `export default ${JSON.stringify(made.reducer)}` }),
    bundle(`import { tryPage } from './try-page.js'\nawait tryPage(new Worker('./worker.mjs', { type: 'module' }), [document.getElementById('a'), document.getElementById('b')])`)])
  const title = asked.title.replace(/[&<>]/gu, c => `&#${c.charCodeAt(0)};`)
  return { 'worker.mjs': worker, 'page.mjs': page, 'index.html': `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>${title}</title><style>${css}
body { margin: 0; } #a, #b { background: var(--page); min-height: 100vh; } @media (min-width: 1500px) { body { display: grid; grid-template-columns: 1fr 1fr; } #b { border-left: 1px solid var(--line); } }</style></head>
<body><div id="a" class="ui"></div><div id="b" class="ui"></div><script type="module" src="./page.mjs"></script></body></html>` }
}

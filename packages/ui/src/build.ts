/** What a page ships to have an app, each file complete in itself, as a Tendriller page takes them. */
import { readFile } from 'node:fs/promises'
import { createRequire } from 'node:module'
import { fileURLToPath } from 'node:url'
import { build } from 'esbuild'
import { makeApp, type AppMade } from './app.js'

export interface AppAsked {
  /** What `formal/ui/run/export.sh` wrote. */
  readonly export: string
  /** The app and its rules by their names in Lean. */
  readonly app: string
  readonly rules: string
  /** The topic that has them. */
  readonly topic: string
  readonly title: string
}
export interface AppFiles {
  /** Runs in the page's Worker, beside the key. */
  readonly 'worker-extensions.mjs': string
  /** For the tab: `show(element, session)`. */
  readonly 'app.mjs': string
  readonly 'app.css': string
  /** The program of the topic. */
  readonly 'reducer.mjs': string
}
const here = (path: string) => fileURLToPath(new URL(path, import.meta.url))
const virtual = (files: Readonly<Record<string, string>>) => ({ name: 'made', setup(b: import('esbuild').PluginBuild) {
  b.onResolve({ filter: /^made:/ }, ({ path }) => ({ path, namespace: 'made' }))
  b.onLoad({ filter: /./, namespace: 'made' }, ({ path }) => ({ contents: files[path.slice(5)]!, loader: 'js' as const }))
} })
async function bundle(contents: string, files: Readonly<Record<string, string>> = {}): Promise<string> {
  const made = await build({
    stdin: { contents, resolveDir: here('.'), loader: 'ts' }, absWorkingDir: here('../../..'), bundle: true, write: false, format: 'esm', platform: 'browser', target: 'es2022', minify: true, legalComments: 'none', charset: 'utf8', logLevel: 'silent',
    jsx: 'automatic', define: { 'process.env.NODE_ENV': '"production"' }, loader: { '.wasm': 'binary' }, plugins: [virtual(files)],
    // Chronolog's compilers for native hosts, which a page never loads
    external: ['module', 'binaryen'],
  })
  return made.outputFiles[0]!.text
}
const of = (asked: AppAsked): AppMade => makeApp(asked.export, asked.app, asked.rules)

export async function buildApp(asked: AppAsked): Promise<AppFiles> {
  const made = of(asked), [worker, tab, css] = await Promise.all([
    bundle(`import * as lean from 'made:device'\nimport { provedApp } from './device.js'\nexport default provedApp(lean, { topic: ${JSON.stringify(asked.topic)} })`, { device: made.device }),
    bundle(`export { show } from './web/index.js'`), readFile(here('./web/style.css'), 'utf8')])
  return { 'worker-extensions.mjs': worker, 'app.mjs': tab, 'app.css': css, 'reducer.mjs': made.reducer }
}

/** The app by itself (`tryApp`): two people's screens on one page, on a log that is only there. Any server of files will do. */
export async function buildTry(asked: AppAsked): Promise<Readonly<Record<'index.html' | 'worker.mjs' | 'page.mjs', string>>> {
  const made = of(asked), quickJs = createRequire(import.meta.url).resolve('@jitl/quickjs-ng-wasmfile-release-sync/wasm'), css = await readFile(here('./web/style.css'), 'utf8')
  const [worker, page] = await Promise.all([
    bundle(`import * as lean from 'made:device'\nimport reducer from 'made:reducer'\nimport quickJs from ${JSON.stringify(quickJs)}\nimport { tryApp } from './try.js'\nawait tryApp(lean, reducer, ${JSON.stringify(asked.topic)}, quickJs)`,
      { device: made.device, reducer: `export default ${JSON.stringify(made.reducer)}` }),
    bundle(`import { tryPage } from './try-page.js'\nawait tryPage(new Worker('./worker.mjs', { type: 'module' }), [document.getElementById('a'), document.getElementById('b')])`)])
  const title = asked.title.replace(/[&<>]/gu, c => `&#${c.charCodeAt(0)};`)
  return { 'worker.mjs': worker, 'page.mjs': page, 'index.html': `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>${title}</title><style>${css}
body { margin: 0; } #a, #b { background: var(--page); min-height: 100vh; } @media (min-width: 1500px) { body { display: grid; grid-template-columns: 1fr 1fr; } #b { border-left: 1px solid var(--line); } }</style></head>
<body><div id="a" class="ui"></div><div id="b" class="ui"></div><script type="module" src="./page.mjs"></script></body></html>` }
}

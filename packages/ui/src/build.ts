/** What a page ships to have an app, each file complete in itself, as a Tendriller page takes them. */
import { readFile } from 'node:fs/promises'
import { createRequire } from 'node:module'
import { fileURLToPath } from 'node:url'
import { build } from 'esbuild'
import { makeApp } from './app.js'
import { checker } from './lean.js'

export interface PageAsked {
  /** The app's module in Lean. */
  readonly module: string
  /** The topic that has its rules, and the one that takes its releases. */
  readonly topic: string
  readonly releases: string
}
/** None of it has the app: that comes from the log, and so a new release needs no new page. */
export interface PageFiles {
  /** Runs in the page's Worker, beside the key. */
  readonly 'worker-extensions.mjs': string
  /** For the tab: `show(element, session)`. */
  readonly 'app.mjs': string
  readonly 'app.css': string
}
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

export async function buildPage({ module, topic, releases }: PageAsked): Promise<PageFiles> {
  const [worker, tab, css] = await Promise.all([
    bundle(`import { ofTopic, provedApp } from './device.js'\nimport { released } from './release.js'\nexport default provedApp(released(${JSON.stringify(releases)}, ${JSON.stringify(module)}), ofTopic(${JSON.stringify(topic)}))`),
    bundle(`export { show } from './web/index.js'`), readFile(here('./web/style.css'), 'utf8')])
  return { 'worker-extensions.mjs': worker, 'app.mjs': tab, 'app.css': css }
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

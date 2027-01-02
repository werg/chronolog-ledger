/**
 * Build and pack `@chronolog/ledger`, the one package this repository releases, and try the archive
 * as somebody who installed it: `pnpm package [--output <directory>]` (default `artifacts/package`).
 *
 * The workspace's packages stay private: each entry of `packages/ledger` is bundled with what it uses
 * of them, and the types go along as they are. Chronolog is a dependency, in the one version every
 * `package.json` here names, and never copied in: whoever loads the ledger has one Chronolog. Its apps
 * (`@chronolog/ui`) are what only the `./tendriller/*` entries need, so whoever takes those installs them.
 */
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { cp, mkdir, mkdtemp, readdir, readFile, realpath, rm, symlink, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { dirname, join, relative, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { parseArgs } from 'node:util'
import { build } from 'esbuild'
import ts from 'typescript'
import { buildModule, contract } from '@chronolog-ledger/ledger-program/rust'
import { programNames } from '../packages/page/src/build.js'

const root = fileURLToPath(new URL('..', import.meta.url)), source = join(root, 'packages/ledger')
const { values } = parseArgs({ options: { output: { type: 'string', default: join(root, 'artifacts/package') } } })
const output = resolve(values.output), out = join(output, 'package')
const json = async (path: string) => JSON.parse(await readFile(path, 'utf8'))
const need = (ok: unknown, what: string) => { if (!ok) throw new Error('package: ' + what) }

const manifest = await json(join(source, 'package.json')), names = Object.keys(manifest.exports as Record<string, string>)
const entry = (name: string) => name === '.' ? 'index' : name.slice(2)
/** What the released package may import, with the versions the workspace pins; two packages naming different ones is an error. */
const pinned = new Map<string, string>()
for (const name of await readdir(join(root, 'packages'))) {
  for (const [dependency, version] of Object.entries((await json(join(root, 'packages', name, 'package.json'))).dependencies ?? {}) as [string, string][]) {
    if (version.startsWith('workspace:')) continue
    need((pinned.get(dependency) ?? version) === version, `the packages pin two versions of ${dependency}`)
    pinned.set(dependency, version)
  }
}

// --- what a log takes as it is ----------------------------------------------------------------------------
await rm(out, { recursive: true, force: true })
await mkdir(join(out, 'content/contracts'), { recursive: true })
const modules = ['rules-module', 'book-module', 'rules-writer']
for (const name of modules) await cp(buildModule('rules', name), join(out, `content/${name}.wasm`))
for (const name of await readdir(join(root, 'crates/contracts'))) {
  // Those that are modules, and not what they have in common
  if (/cdylib/.test(await readFile(join(root, 'crates/contracts', name, 'Cargo.toml'), 'utf8').catch(() => ''))) await writeFile(join(out, `content/contracts/${name}.wasm`), contract(name))
}

// --- code -------------------------------------------------------------------------------------------
const shippedBytes = async (name: string) => new Uint8Array(await readFile(join(out, `content/${name}.wasm`)))
const bundled = await build({
  entryPoints: Object.fromEntries(names.map(n => [entry(n), join(source, manifest.exports[n])])), outdir: out, absWorkingDir: root,
  bundle: true, splitting: true, format: 'esm', platform: 'neutral', target: 'es2022', conditions: ['import'], mainFields: ['module', 'main'],
  // Beside the entries, so that `content/` is at the same place for each
  outExtension: { '.js': '.mjs' }, chunkNames: '[name]-[hash]', legalComments: 'inline', charset: 'utf8', metafile: true, logLevel: 'silent',
  external: ['node:*', '@chronolog/peer-session', '@chronolog/materializer', '@chronolog/derivations', '@chronolog/ui'],
  // The ledger's programs as `tendriller/money` and `tendriller/approve` name them: those that are shipped here
  define: await programNames(await shippedBytes('rules-module'), await shippedBytes('book-module'), await shippedBytes('contracts/account'), await shippedBytes('contracts/terms')),
  plugins: [{ name: 'shipped-content', setup: b => {
    const shipped = join(root, 'packages/ledger-program/src/rust.packaged.ts')
    b.onResolve({ filter: /^\.\/rust\.js$|^@chronolog-ledger\/ledger-program\/rust$/ }, () => ({ path: shipped }))
  } }],
})
const outputs = bundled.metafile.outputs, dependencies: Record<string, string> = {}
for (const { path, external } of Object.values(outputs).flatMap(o => o.imports)) {
  if (!external || path.startsWith('node:')) continue
  const name = path.split('/').slice(0, path.startsWith('@') ? 2 : 1).join('/'), version = pinned.get(name)
  need(version, `imports ${path}, which no package here depends on`)
  dependencies[name] = version!
}
/** Left to whoever takes an entry that imports it. */
const OPTIONAL = ['@chronolog/ui']
const pick = (optional: boolean) => Object.fromEntries(Object.entries(dependencies).filter(([name]) => OPTIONAL.includes(name) === optional).sort(([a], [b]) => a < b ? -1 : 1))
/** What needs Node: replicas without a page, in-memory ledger states, and ledgers in memory for tests. Everything else runs in a browser. */
const NODE = ['./node', './program', './testing']
const reach = (path: string, seen = new Set<string>()): Set<string> => {
  if (!seen.has(path)) { seen.add(path); for (const i of outputs[path]?.imports ?? []) reach(i.path, seen) }
  return seen
}
for (const name of names.filter(n => !NODE.includes(n))) {
  const path = Object.keys(outputs).find(o => outputs[o]!.entryPoint === relative(root, join(source, manifest.exports[name])))!
  const node = [...reach(path)].filter(i => i.startsWith('node:'))
  need(!node.length, `${name} needs ${node.join(', ')}, which a page does not have`)
}

// --- types ------------------------------------------------------------------------------------------------
const config = ts.parseJsonConfigFileContent(ts.readConfigFile(join(root, 'tsconfig.json'), ts.sys.readFile).config, ts.sys, root)
const program = ts.createProgram(names.map(n => join(source, manifest.exports[n])), { ...config.options, noEmit: false, declaration: true, emitDeclarationOnly: true, declarationMap: false, sourceMap: false, rootDir: join(root, 'packages'), outDir: join(out, 'types') })
const local = (specifier: string) => ts.resolveModuleName(specifier, join(source, 'src/index.ts'), config.options, ts.sys).resolvedModule?.resolvedFileName
const emitted = program.emit(undefined, (path, text) => {
  // The workspace's names mean nothing outside it: each becomes the way to its file
  const own = text.replace(/(['"])(@chronolog-ledger\/[^'"]+)\1/g, (_, quote: string, specifier: string) => {
    const file = local(specifier)
    need(file, 'the types name ' + specifier)
    const to = relative(dirname(path), join(out, 'types', relative(join(root, 'packages'), file!))).replaceAll('\\', '/').replace(/\.ts$/, '.js')
    return quote + (to.startsWith('.') ? to : './' + to) + quote
  })
  ts.sys.writeFile(path, own)
}, undefined, true)
need(!emitted.emitSkipped, 'no types were written\n' + ts.formatDiagnostics(emitted.diagnostics, { getCanonicalFileName: f => f, getCurrentDirectory: () => root, getNewLine: () => '\n' }))
for (const path of ts.sys.readDirectory(out, ['.ts', '.mjs'])) need(!/^(?!\s*(?:\*|\/\/|\/\*)).*@chronolog-ledger\//m.test(ts.sys.readFile(path)!), `${relative(out, path)} names a package of this workspace`)

// --- manifest and archive -----------------------------------------------------------------------------------
await cp(join(root, 'LICENSE'), join(out, 'LICENSE'))
await cp(join(source, 'README.md'), join(out, 'README.md'))
const { name, version, description } = manifest
await writeFile(join(out, 'package.json'), JSON.stringify({ name, version, description, license: 'MIT', type: 'module',
  publishConfig: { access: 'public' },
  repository: { type: 'git', url: 'git+https://github.com/werg/chronolog-ledger.git' }, engines: { node: '>=24.5' },
  exports: { ...Object.fromEntries(names.map(n => [n, { types: `./types/ledger/src/${entry(n)}.d.ts`, default: `./${entry(n)}.mjs` }])),
    // What a new ledger's log names as its rules and its money book, and the contracts of the kit; a page's own files take them from here
    './rules.wasm': './content/rules-module.wasm', './book.wasm': './content/book-module.wasm', './contracts/*.wasm': './content/contracts/*.wasm', './package.json': './package.json' },
  dependencies: pick(false), peerDependencies: pick(true), peerDependenciesMeta: Object.fromEntries(Object.keys(pick(true)).map(n => [n, { optional: true }])) }, null, 2) + '\n')
const [packed] = JSON.parse(execFileSync('npm', ['pack', '--json', '--ignore-scripts', '--offline', '--pack-destination', output], { cwd: out, encoding: 'utf8' })) as [{ filename: string; size: number; unpackedSize: number; entryCount: number }]
const archive = join(output, packed.filename)

// --- the archive as somebody has it who installed it ----------------------------------------------------------
const home = await mkdtemp(join(tmpdir(), 'ledger-package-'))
try {
  const modules = join(home, 'node_modules'), installed = join(modules, '@chronolog/ledger')
  await mkdir(installed, { recursive: true })
  execFileSync('tar', ['-xzf', archive, '-C', installed, '--strip-components=1'])
  for (const dependency of Object.keys(dependencies)) await symlink(await realpath(join(root, 'packages/runtime/node_modules', dependency)).catch(() => realpath(join(root, 'packages/page/node_modules', dependency))), join(modules, dependency))
  await writeFile(join(home, 'package.json'), '{"type":"module"}')
  await cp(join(root, 'scripts/package-consumer.ts'), join(home, 'consumer.ts'))
  const types = ts.createProgram([join(home, 'consumer.ts')], { noEmit: true, strict: true, skipLibCheck: true, target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.NodeNext, moduleResolution: ts.ModuleResolutionKind.NodeNext, types: ['node'], lib: ['lib.es2022.d.ts', 'lib.dom.d.ts'] })
  const wrong = ts.getPreEmitDiagnostics(types)
  need(!wrong.length, 'its types do not hold for a consumer\n' + ts.formatDiagnostics(wrong, { getCanonicalFileName: f => f, getCurrentDirectory: () => home, getNewLine: () => '\n' }))
  await writeFile(join(home, 'consumer.mjs'), ts.transpileModule(await readFile(join(home, 'consumer.ts'), 'utf8'), { compilerOptions: { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext } }).outputText)
  process.stdout.write(execFileSync(process.execPath, ['consumer.mjs'], { cwd: home, encoding: 'utf8' }))
  // Each entry that runs in a browser bundles for one, with all that it gives. `module` and `binaryen`: Chronolog's compiler for Node hosts asks for them, and a page does not load them
  const inBrowser = names.filter(n => !NODE.includes(n))
  await mkdir(join(home, 'browser'))
  for (const n of inBrowser) {
    const specifier = JSON.stringify(n === '.' ? name : name + n.slice(1))
    // The approval window gives nothing: it is what loading it does
    await writeFile(join(home, `browser/${entry(n).replaceAll('/', '-')}.mjs`), n === './tendriller/approve' ? `import ${specifier}\n` : `export * from ${specifier}\n`)
  }
  await build({ entryPoints: inBrowser.map(n => join(home, `browser/${entry(n).replaceAll('/', '-')}.mjs`)), outdir: join(home, 'bundled'), absWorkingDir: home, bundle: true, splitting: true, format: 'esm', platform: 'browser', target: 'es2022', external: ['module', 'binaryen'], logLevel: 'silent' })
  console.log(`consumer: ${inBrowser.length} entries bundled for a browser`)
} finally { await rm(home, { recursive: true, force: true }) }
console.log(`${name}@${version}: ${archive}\n${packed.entryCount} files, ${packed.size} bytes packed, ${packed.unpackedSize} unpacked, sha256 ${createHash('sha256').update(await readFile(archive)).digest('hex')}`)

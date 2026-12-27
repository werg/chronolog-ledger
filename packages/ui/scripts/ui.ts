/**
 * An app in Lean, from its file to a screen: `node_modules/.bin/tsx packages/ui/scripts/ui.ts <command> <module>`. All it makes lies in the folder `out` beside the module, which is in
 * formal/ui or another of the packages in formal.
 *
 *   try Board ["Tasks"]   the app by itself, for two people, whether or not it is proved yet. Open the address that it says
 *   take Board            Board.program: what the app is made of, not checked
 *   spec Board [law]      Board.spec.json: what a log asks of each release of it. The owner's `same_effect` has to be proved for it, and a second kernel (Lean's own `con-ron`) has to take all that it pins.
 *                         For the owner of a log, whenever the rules, the promise or the libraries change. With another theorem of the module than `keeps` it is Board.law.spec.json, for
 *                         whoever holds an app to a law of their own beside the log's (`verifyAlternativeUi`)
 *   release Board [law…]  Board.release: the app with its proof, held to that spec here before anybody else does it, and to those of the other theorems too
 *   page Board <folder> ["Tasks"]   take, spec and release, and of them a page's folder for Tendriller: put it in a workspace's pages/ and `tendril page publish` it. Only the
 *                         files in it that are made are written, so its tendril.json stays as it is once it is there
 *   tendriller <folder>   what Tendriller has of this package (its docs/tutorial/shared/vendor/verified-app)
 *   all                   what the tests read: the libraries, and take, spec and release of each app that is here. It fails if elements.json isn't of the libraries that are installed
 *   elements              formal/ui/Ui/elements.json: what the libraries have, by their types
 *   lists                 Ui.program: all of formal/ui's own functions, for the tests
 */
import { execFile } from 'node:child_process'
import { existsSync } from 'node:fs'
import { mkdir, mkdtemp, readdir, readFile, rm, writeFile } from 'node:fs/promises'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { fileURLToPath } from 'node:url'
import { promisify } from 'node:util'
import { gunzipSync, gzip, gzipSync } from 'node:zlib'
import { makeApp, namesOf, programOf } from '../src/app.js'
import { buildForTendriller, buildTry } from '../src/build.js'
import { radixTableOf, tableOf, written } from '../src/elements.js'
import { check } from '../src/check.js'
import { checkers, leanProgram } from '../src/lean.js'
import { pack } from '../src/pack.js'
import { KNOWN, typeOf } from '../src/translate.js'

const [command, module = '', title = module] = process.argv.slice(2), { app, keeps } = namesOf(module), formal = fileURLToPath(new URL('../../../formal/', import.meta.url))
const APPS = ['Board', 'Pay', 'Account', 'Pool', 'Stars', 'RadixStars', 'People', 'Tasks', 'Money', 'AgentControl', 'Shared'], run = promisify(execFile), self = fileURLToPath(import.meta.url), elementsFile = new URL('../../../formal/ui/Ui/elements.json', import.meta.url), radixFile = new URL('../../../formal/ui/Ui/radix.json', import.meta.url)
/** Laws that a person may ask beside the log's, for the tests: an agent's owner wants to be able to stop it, whatever app they use. */
const OWN: Readonly<Record<string, readonly string[]>> = { AgentControl: ['always_can_stop'] }
/** What an app needs on the ledger it is tried on. */
const CONTRACTS = { Pool: 'market', AgentControl: 'agent', Shared: 'account' } as const
/** The package that has the module. */
const lean = `${formal}${(await readdir(formal)).find(name => existsSync(`${formal}${name}/${module || 'Ui'}.lean`)) ?? 'ui'}/`, out = (name: string) => `${lean}out/${name}`
const lake = async (...args: string[]) => (await run('lake', args, { cwd: lean, maxBuffer: 2 ** 30, encoding: 'buffer' })).stdout
/** Whatever these rest on, for a proof checker. `all`: also what no app may need, but a runtime knows by its name. */
async function exported(module: string, roots: readonly string[], all: boolean): Promise<Uint8Array> {
  try { await lake('build', module) } catch (error) { throw new Error((error as { stdout: Buffer }).stdout.toString().split('\n').filter(l => !/^[✔ℹ]/u.test(l)).join('\n')) }
  const names = (await lake('env', 'lean', '--run', `${formal}ui/run/Names.lean`, ...(all ? ['all'] : []), module)).toString().split('\n').filter(Boolean)
  return new Uint8Array(await promisify(gzip)(await lake('env', 'leanexport', module, '--', ...new Set([...roots, ...names, ...(all ? KNOWN : [])])), { level: 1 }))
}
/** What an owner has to have proved before a log goes by their words: that the same words always have the same effect. */
async function sameEffect(module: string): Promise<void> {
  const { rules } = namesOf(module), asked = `import ${module}\nexample : (${rules}).SameEffect := ${module}.same_effect\n#print axioms ${module}.same_effect\n`
  const child = run('lake', ['env', 'lean', '--stdin'], { cwd: lean, maxBuffer: 2 ** 30 })
  child.child.stdin!.end(asked)
  const said = await child.then(({ stdout }) => stdout, (error: { stdout: string }) => { throw new Error(`${module} needs a proof \`theorem same_effect : ${rules}.SameEffect\`: two commands with the same words must do the same.\n${error.stdout}`) })
  const more = (/depends on axioms: \[([^\]]*)\]/u.exec(said)?.[1] ?? '').split(',').map(a => a.trim()).filter(a => a && !['propext', 'Classical.choice', 'Quot.sound'].includes(a))
  if (more.length > 0) throw new Error(`${module}.same_effect rests on ${more.join(', ')}`)
}
/** Whatever a spec pins, no release has to prove again. So the second kernel looks at all of it here, as `lean-program spec` does with the first. The one that a log asks is too slow for this. */
async function second(exported: Uint8Array): Promise<void> {
  const bin = (await run('lake', ['env', 'lean', '--print-prefix'], { cwd: lean })).stdout.trim(), dir = await mkdtemp(`${tmpdir()}/spec-`)
  try {
    await writeFile(`${dir}/all.ndjson`, gunzipSync(exported))
    await run(`${bin}/bin/con-ron`, ['--jobs=2', `${dir}/all.ndjson`]).catch((error: { stdout: string; stderr: string }) => { throw new Error(`The second kernel refuses this: ${(error.stderr || error.stdout || String(error)).trim().slice(0, 600)}`) })
  } finally { await rm(dir, { recursive: true, force: true }) }
}
const save = async (name: string, bytes: Uint8Array | string) => { await mkdir(out(''), { recursive: true }); await writeFile(out(name), bytes); console.log(`${out(name)}  ${Math.ceil(bytes.length / 1024)} KB`) }
/** What is asked for: theorems of the module, by their names in it. */
const theorems = (names: readonly string[]) => names.length === 0 ? [keeps] : names.map(name => `${module}.${name}`)
const specOf = (law: string) => law === keeps ? `${module}.spec.json` : `${law}.spec.json`
const take = async (module: string) => leanProgram(['take', ...programOf(module)], await exported(module, programOf(module), false))

try {
  if (command === 'all') {
    const one = async (...args: string[]) => process.stdout.write((await run(process.execPath, [...process.execArgv, self, ...args])).stdout)
    if (await readFile(elementsFile, 'utf8') !== written(tableOf())) throw new Error('formal/ui/Ui/elements.json is of other libraries than those that are installed. Make it anew: ui elements')
    if (await readFile(radixFile, 'utf8') !== written(radixTableOf())) throw new Error('formal/ui/Ui/radix.json is of other libraries than those that are installed. Make it anew: ui elements')
    // Its libraries are built once, before both need them
    await one('lists')
    // Every app is built before the lanes begin: one may import another, and two builds of one module at once lose its files
    const formalDirs = await readdir(formal)
    const homeOf = (name: string) => `${formal}${formalDirs.find(dir => existsSync(`${formal}${dir}/${name}.lean`)) ?? 'ui'}/`
    for (const cwd of new Set(APPS.map(homeOf))) await run('lake', ['build', ...APPS.filter(name => homeOf(name) === cwd)], { cwd, maxBuffer: 2 ** 30 })
    // Each `leanexport` + `lean-program` can peak at ~3 GB; cap lanes tightly (max 2, or UI_WORKERS) so the machine never OOMs
    const cap = Number(process.env['UI_WORKERS'] ?? 2)
    const left = [...APPS], lanes = Math.max(1, Math.min(left.length, cap, Math.floor(process.availableMemory() / 6e9)))
    await Promise.all(Array.from({ length: lanes }, async () => { for (let name; (name = left.shift()) !== undefined;) for (const [step, ...laws] of [['spec'], ...(OWN[name] ?? []).map(law => ['spec', law]), ['take'], ['release', ...OWN[name] ?? []]]) await one(step!, name, ...laws) }))
  } else if (command === 'take') {
    const program = await take(module)
    // So that whoever writes an app hears here of what a device would refuse
    makeApp(new TextDecoder().decode(program), module)
    await save(`${module}.program`, program)
  }
  else if (command === 'spec') {
    const law = theorems(process.argv.slice(4))[0]!, exports = await exported(module, [keeps, law, ...programOf(module)], true)
    await sameEffect(module)
    await second(exports)
    await save(specOf(law), await leanProgram(['spec', law, ...programOf(module), '--', ...KNOWN, 'Ui.'], exports))
  }
  else if (command === 'release') {
    const laws = [...new Set([keeps, ...theorems(process.argv.slice(4))])], specs = await Promise.all(laws.map(async law => new Uint8Array(await readFile(out(specOf(law)))))), roots = [...laws, ...programOf(module)]
    const release = new Uint8Array(gzipSync(pack(gunzipSync(await exported(module, roots, false)).toString(), specs.map(spec => JSON.parse(new TextDecoder().decode(spec))), roots), { level: 9 })), both = await checkers()
    for (const spec of specs) await check(both, release, spec)
    await save(`${module}.release`, release)
  } else if (command === 'lists') {
    const more = ['instBEqOfDecidableEq', 'instDecidableEqNat', 'Ui.holds', 'Ui.upTo', 'Ui.sorted']
    await save('Ui.program', await leanProgram(['take', ...KNOWN, ...more], await exported('Ui', more, true)))
  } else if (command === 'elements') {
    await writeFile(elementsFile, written(tableOf()))
    await writeFile(radixFile, written(radixTableOf()))
  } else if (command === 'try') {
    const program = new TextDecoder().decode(await take(module))
    // An app that signs is over a ledger here. Its rules are only loaded for that
    const runtime = makeApp(program, module).reducer === null ? await import('../../runtime/src/index.js') : null
    const over = runtime ? { module: fileURLToPath(new URL('../../page/src/try.ts', import.meta.url)), files: { rules: await runtime.loadLedgerProgram(), ...(module in CONTRACTS ? { contract: runtime.loadContract(CONTRACTS[module as keyof typeof CONTRACTS]).bytes } : {}) } } : null
    const files = await buildTry({ program, module, title, ...(over ? { over } : {}) })
    const server = createServer((request, response) => {
      const name = (request.url ?? '/').slice(1) || 'index.html', body = Object.hasOwn(files, name) ? files[name as keyof typeof files] : undefined
      response.writeHead(body === undefined ? 404 : 200, { 'content-type': name.endsWith('.html') ? 'text/html' : 'text/javascript', 'cache-control': 'no-store' }).end(body ?? '')
    })
    server.listen(Number(process.env['PORT'] ?? 0), '127.0.0.1', () => { const at = server.address(); console.log(`${app}: http://127.0.0.1:${typeof at === 'object' ? at!.port : ''}/`) })
  } else if (command === 'page') {
    const [, , , , folder, name = module] = process.argv, topic = module.toLowerCase()
    if (!folder) throw new Error('Say in which folder the page is to be')
    for (const step of ['take', 'spec', 'release']) process.stdout.write((await run(process.execPath, [...process.execArgv, self, step, module])).stdout)
    const program = await readFile(out(`${module}.program`), 'utf8'), { reducer, kind } = makeApp(program, module), manifest = `${folder}/tendril.json`
    if (reducer === null) throw new Error(`${module} signs for a ledger, and has no topic of its own that says who is who. For a verified page put it beside one (Ui.Together, as formal/pay/Money.lean does). An own page can have it: packages/page/src/app.ts`)
    await mkdir(`${folder}/verified`, { recursive: true })
    await writeFile(`${folder}/verified/rules.mjs`, `// @ts-nocheck Made of the app (ui page ${module}). Its log runs it.\n${reducer}`)
    for (const [from, to] of [['spec.json', 'spec.json'], ['release', 'app.release']]) await writeFile(`${folder}/verified/${to}`, await readFile(out(`${module}.${from}`)))
    const verified = { module, topic, releases: 'app', ...kind !== 'Ui.Together' ? {} : typeOf(program, 'Owner.none') === null ? { currency: 'points' } : { owner: true } }
    if (!existsSync(manifest)) await writeFile(manifest, JSON.stringify({ format: 'tendriller-page/v1', name: topic, title: name, verified }, null, 2) + '\n')
    console.log(`${folder}  a page for Tendriller`)
  } else if (command === 'tendriller') {
    // Here the first argument is the folder
    await mkdir(module, { recursive: true })
    const built = await buildForTendriller()
    for (const old of await readdir(module)) {
      if (/^tab-[A-Z0-9]+\.js$/u.test(old) && !Object.hasOwn(built, old)) {
        await rm(`${module}/${old}`, { force: true })
      }
    }
    for (const [name, bytes] of Object.entries(built)) { await writeFile(`${module}/${name}`, bytes); console.log(`${module}/${name}  ${Math.ceil(bytes.length / 1024)} KB`) }
  } else throw new Error('try, take, spec, release, page <module>, tendriller <folder>, elements, lists, or all')
} catch (error) { console.error(error instanceof Error ? error.message : error); process.exitCode = 1 }

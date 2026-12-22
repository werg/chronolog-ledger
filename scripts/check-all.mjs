#!/usr/bin/env node
// `pnpm check:all`: every check this repository has, in one command, failing closed.
//
// The repository has no CI and no remote, so this is the gate a change passes before it is
// committed. Every step must run and pass: a missing tool, a missing artifact, a skipped, todo or
// empty test, a Lean warning, `sorry` or unexpected axiom, an unpinned or irreproducible WASM build,
// or a TLC result other than the expected one exits non-zero. Nothing is skipped silently.
//
// Steps: tools, typecheck, tests (with the three-way vectors required among them), Lean build and
// axioms, WASM reproducibility, TLC over every model in formal/tla.
//
// Options: --workers=N (vitest and TLC workers, default 3).
// Environment: CHRONOLOG_LEDGER_CACHE (default $XDG_CACHE_HOME/chronolog-ledger or ~/.cache/chronolog-ledger)
// holds the pinned tla2tools.jar, fetched once and checked against its SHA-256 before every use.
import { spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, renameSync, rmSync, statSync, writeFileSync } from 'node:fs'
import { homedir, tmpdir } from 'node:os'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'

const root = join(dirname(fileURLToPath(import.meta.url)), '..')
const workers = Number((process.argv.find(a => a.startsWith('--workers=')) ?? '--workers=3').slice(10))
if (!Number.isSafeInteger(workers) || workers < 1 || workers > 4) fail('--workers must be 1 to 4')

/** The TLA+ tools: the last stable release, pinned by digest (the rolling v1.8.0 asset is rebuilt nightly). */
const TLA_TOOLS = {
  url: 'https://github.com/tlaplus/tlaplus/releases/download/v1.7.4/tla2tools.jar',
  sha256: '936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88',
}

/**
 * Every model in formal/tla and its expected result. The two violations are upstream findings, since fixed there, the
 * models exist to show (docs/reviews/2026-12-14-review.md §2.4); expecting them keeps the models
 * from passing vacuously. A model file without an entry here fails the check.
 */
const TLC_MODELS = [
  { spec: 'MixedDomainIsolation', config: 'MixedDomainIsolation', expect: 'ok' },
  { spec: 'AnchorConsumption', config: 'AnchorConsumption', expect: 'ok' },
  { spec: 'AnchorConsumption', config: 'AnchorConsumption-honest', expect: 'ok' },
  { spec: 'AnchorConsumption', config: 'AnchorConsumption-member', expect: 'ok' },
  { spec: 'AnchorConsumption', config: 'AnchorConsumption-mutant', expect: ['FullViewAgreement', 'DecisionAgreement'] },
  { spec: 'AnchorConsumption', config: 'AnchorConsumption-rawcut', expect: ['CutMonotone'] },
]

/** Theorems whose axioms are printed; each may use only these axioms. */
const THEOREMS = ['state_conservation', 'escrow_spend_sound', 'escrow_pays_only_parties',
  'transition_preserves_other_domains', 'fork_non_redemption', 'weighted_quorum_intersection']
const ALLOWED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound'])

/** The three-way vector suites (Lean oracle, TS kernel with reference and WASM CRL, reducer in Node and QuickJS). */
const VECTOR_SUITES = ['conformance/golden-vectors.test.ts', 'conformance/transition-parity.test.ts',
  'conformance/arbiter-release-cap.test.ts', 'conformance/prolly-parity.test.ts', 'conformance/phase5-proof.test.ts',
  'conformance/effect-ids.test.ts', 'conformance/native-parity.test.ts']

const env = { ...process.env, PATH: `${join(homedir(), '.cargo/bin')}:${process.env.PATH ?? ''}` }
const results = []

function fail(message) {
  console.error(`\ncheck:all FAILED: ${message}`)
  for (const r of results) console.error(`  ok  ${r}`)
  process.exit(1)
}
function ok(step, detail) {
  results.push(`${step}: ${detail}`)
  console.log(`\n== ${step}: ${detail}`)
}
function run(cmd, args, options = {}) {
  console.log(`\n$ ${[cmd, ...args].join(' ')}`)
  const r = spawnSync('nice', ['-n', '10', cmd, ...args], { cwd: options.cwd ?? root, env, encoding: 'utf8',
    maxBuffer: 256 << 20, stdio: options.capture ? ['ignore', 'pipe', 'pipe'] : 'inherit', timeout: options.timeoutMs })
  if (r.error) fail(`${cmd}: ${r.error.message}`)
  return { status: r.status, signal: r.signal, out: (r.stdout ?? '') + (r.stderr ?? '') }
}
function need(cmd, args, what) {
  const r = spawnSync(cmd, args, { env, encoding: 'utf8' })
  if (r.error || r.status !== 0) fail(`missing tool: ${what} (\`${cmd} ${args.join(' ')}\` failed)`)
  return (r.stdout + r.stderr).trim().split('\n')[0]
}

// --- tools -------------------------------------------------------------------------------------
const nodeMajor = Number(process.versions.node.split('.')[0])
if (nodeMajor < 22) fail(`node >= 22 required, found ${process.versions.node}`)
const tools = [
  `node ${process.versions.node}`,
  `pnpm ${need('pnpm', ['--version'], 'pnpm')}`,
  need('lake', ['--version'], 'lake (elan Lean toolchain)'),
  need('cargo', ['--version'], 'cargo (rustup, ~/.cargo/bin)'),
  need('java', ['-version'], 'java (for TLC)'),
  need('sha256sum', ['--version'], 'sha256sum (wasm:check)'),
]
if (!existsSync(join(root, 'node_modules'))) fail('node_modules missing: run `pnpm install --frozen-lockfile`')
ok('tools', tools.join('; '))

// --- typecheck ---------------------------------------------------------------------------------
if (run('pnpm', ['-s', 'typecheck']).status !== 0) fail('typecheck')
ok('typecheck', 'tsc --noEmit exit 0')

// --- tests and the three-way vectors -----------------------------------------------------------
const scratch = mkdtempSync(join(tmpdir(), 'check-all-'))
try {
  const report = join(scratch, 'vitest.json')
  const t = run('pnpm', ['-s', 'exec', 'vitest', 'run', `--maxWorkers=${workers}`, '--reporter=default',
    '--reporter=json', `--outputFile.json=${report}`])
  if (!existsSync(report)) fail('vitest wrote no report')
  const json = JSON.parse(readFileSync(report, 'utf8'))
  const tests = json.testResults.flatMap(f => f.assertionResults.map(a => ({ file: f.name, ...a })))
  const notPassed = tests.filter(a => a.status !== 'passed')
  const emptyFiles = json.testResults.filter(f => f.assertionResults.length === 0).map(f => f.name)
  const failedFiles = json.testResults.filter(f => f.status !== 'passed').map(f => `${f.name}: ${f.message ?? f.status}`)
  if (t.status !== 0 || !json.success || failedFiles.length) fail(`tests failed\n  ${failedFiles.join('\n  ')}`)
  if (notPassed.length) fail(`tests not run (${notPassed.length}): no skip, todo or pending counts as evidence\n  ` +
    notPassed.map(a => `${a.status}: ${a.fullName}`).join('\n  '))
  if (emptyFiles.length || tests.length === 0) fail(`empty test files: ${emptyFiles.join(', ') || '(no tests at all)'}`)
  for (const suite of VECTOR_SUITES) {
    const ran = tests.filter(a => a.file === join(root, suite))
    if (ran.length === 0) fail(`three-way vector suite did not run: ${suite}`)
  }
  ok('tests', `${json.testResults.length} files, ${tests.length}/${tests.length} passed, none skipped; ` +
    `vector suites ran: ${VECTOR_SUITES.map(s => s.slice(12, -8)).join(', ')}`)
} finally { rmSync(scratch, { recursive: true, force: true }) }

// --- Lean --------------------------------------------------------------------------------------
const lean = join(root, 'formal/lean')
const build = run('lake', ['build'], { cwd: lean, capture: true })
process.stdout.write(build.out.split('\n').slice(-5).join('\n') + '\n')
if (build.status !== 0) fail(`lake build\n${build.out.slice(-4000)}`)
const warnings = build.out.split('\n').filter(l => /\bwarning\b/i.test(l))
if (warnings.length) fail(`lake build warnings:\n  ${warnings.join('\n  ')}`)
const holes = []
const walk = dir => {
  for (const name of readdirSync(dir)) {
    const path = join(dir, name)
    if (name === '.lake') continue
    if (statSync(path).isDirectory()) walk(path)
    else if (name.endsWith('.lean')) {
      // Comments may mention the words; code may not use them
      const code = readFileSync(path, 'utf8').replace(/\/-[\s\S]*?-\//g, '').replace(/--.*$/gm, '')
      for (const word of ['sorry', 'admit', 'native_decide']) if (new RegExp(`\\b${word}\\b`).test(code)) holes.push(`${path}: ${word}`)
    }
  }
}
walk(lean)
if (holes.length) fail(`Lean holes:\n  ${holes.join('\n  ')}`)
const axioms = run('lake', ['env', 'lean', 'PrintAxioms.lean'], { cwd: lean, capture: true })
if (axioms.status !== 0) fail(`#print axioms\n${axioms.out}`)
const printed = new Map()
for (const m of axioms.out.matchAll(/'ChronologLedger\.(\w+)' depends on axioms: \[([^\]]*)\]/g))
  printed.set(m[1], m[2].split(',').map(s => s.trim()).filter(Boolean))
for (const m of axioms.out.matchAll(/'ChronologLedger\.(\w+)' does not depend on any axioms/g)) printed.set(m[1], [])
for (const theorem of THEOREMS) {
  const used = printed.get(theorem)
  if (!used) fail(`#print axioms printed nothing for ${theorem}:\n${axioms.out}`)
  const extra = used.filter(a => !ALLOWED_AXIOMS.has(a))
  if (extra.length) fail(`${theorem} uses ${extra.join(', ')}`)
}
ok('lean', `lake build 0 warnings, no sorry/admit/native_decide; axioms ⊆ {${[...ALLOWED_AXIOMS].join(', ')}} for ${THEOREMS.length} theorems`)

// --- WASM --------------------------------------------------------------------------------------
const wasm = run('scripts/check-crl-wasm.sh', [], { capture: true })
process.stdout.write(wasm.out)
if (wasm.status !== 0 || !/OK: reproducible and pinned/.test(wasm.out)) fail('wasm:check')
ok('wasm', `reproducible and pinned (${/pinned\s+([0-9a-f]{64})/.exec(wasm.out)?.[1]})`)

// --- TLC ---------------------------------------------------------------------------------------
const cache = process.env.CHRONOLOG_LEDGER_CACHE ?? join(process.env.XDG_CACHE_HOME ?? join(homedir(), '.cache'), 'chronolog-ledger')
const jar = join(cache, `tla2tools-${TLA_TOOLS.sha256.slice(0, 16)}.jar`)
const digest = path => createHash('sha256').update(readFileSync(path)).digest('hex')
if (!existsSync(jar)) {
  mkdirSync(cache, { recursive: true })
  console.log(`\nfetching ${TLA_TOOLS.url}`)
  const response = await fetch(TLA_TOOLS.url).catch(error => fail(`fetch tla2tools.jar: ${error.message}`))
  if (!response.ok) fail(`fetch tla2tools.jar: HTTP ${response.status}`)
  const bytes = new Uint8Array(await response.arrayBuffer())
  const got = createHash('sha256').update(bytes).digest('hex')
  if (got !== TLA_TOOLS.sha256) fail(`tla2tools.jar digest ${got}, pinned ${TLA_TOOLS.sha256}`)
  writeFileSync(jar + '.part', bytes)
  renameSync(jar + '.part', jar)
}
if (digest(jar) !== TLA_TOOLS.sha256) { rmSync(jar); fail(`cached ${jar} does not match the pinned digest; removed`) }

const tla = join(root, 'formal/tla')
const configs = readdirSync(tla).filter(f => f.endsWith('.cfg')).map(f => f.slice(0, -4)).sort()
const unlisted = configs.filter(c => !TLC_MODELS.some(m => m.config === c))
const missing = TLC_MODELS.filter(m => !configs.includes(m.config)).map(m => m.config)
if (unlisted.length || missing.length) fail(`TLC models out of date: unlisted ${unlisted.join(', ') || '-'}; missing ${missing.join(', ') || '-'}`)
const before = new Set(readdirSync(tla))
const tlcResults = []
try {
  for (const m of TLC_MODELS) {
    const meta = mkdtempSync(join(tmpdir(), 'tlc-'))
    try {
      // One worker for an expected violation, so the counterexample found first is deterministic
      const w = m.expect === 'ok' ? workers : 1
      const r = run('java', ['-XX:+UseParallelGC', '-cp', jar, 'tlc2.TLC', '-workers', String(w), '-metadir', meta,
        '-config', `${m.config}.cfg`, `${m.spec}.tla`], { cwd: tla, capture: true, timeoutMs: 3_600_000 })
      // TLC counts in every progress line too; the last count is the model's
      const states = [...r.out.matchAll(/(\d[\d,]*) distinct states found/g)].at(-1)?.[1] ?? '?'
      const violated = [...r.out.matchAll(/(?:Invariant|Action property|Temporal properties?) (\w+) (?:is|are|was) violated/g)].map(x => x[1])
      const clean = /Model checking completed\. No error has been found\./.test(r.out)
      if (m.expect === 'ok') {
        if (r.status !== 0 || !clean || violated.length) fail(`TLC ${m.config}: expected no error\n${r.out.slice(-3000)}`)
        tlcResults.push(`${m.config} ok (${states} states)`)
      } else {
        if (clean || violated.length === 0 || !violated.every(v => m.expect.includes(v)))
          fail(`TLC ${m.config}: expected a violation of ${m.expect.join(' or ')}, got ${violated.join(', ') || 'none'}\n${r.out.slice(-3000)}`)
        tlcResults.push(`${m.config} violates ${violated.join(', ')} (expected)`)
      }
    } finally { rmSync(meta, { recursive: true, force: true }) }
  }
} finally {
  // TLC may write trace specs next to the model; they are output, not sources
  for (const f of readdirSync(tla)) if (!before.has(f)) rmSync(join(tla, f), { recursive: true, force: true })
}
ok('tlc', `tla2tools v1.7.4 (${TLA_TOOLS.sha256.slice(0, 12)}…): ${tlcResults.join('; ')}`)

console.log('\ncheck:all OK')
for (const r of results) console.log(`  ok  ${r}`)

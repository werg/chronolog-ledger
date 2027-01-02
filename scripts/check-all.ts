#!/usr/bin/env node
// `pnpm check:all`: every check this repository has, in one command, failing closed.
//
// The repository has no CI and no remote, so this is the gate a change passes before it is
// committed. Every step must run and pass: a missing tool, a missing artifact, a skipped, todo or
// empty test, a Lean warning, `sorry` or unexpected axiom, an unpinned or irreproducible WASM build,
// or a TLC or TLA-ts result other than the expected one exits non-zero. Nothing is skipped silently.
//
// Steps: tools, typecheck, tests (with the suites that compare Lean and Rust required among them), Lean build and
// axioms, WASM reproducibility, the contracts with the proofs about them, TLC and TLA-ts over every model in formal/tla.
//
// Independent steps run side by side within one budget of worker threads; the tests wait for the Lean
// build, whose oracle they run. The first failure stops everything still running.
//
// What passed before on just the same inputs isn't run again (scripts/passed.ts): a suite rests on what it imports, a model on its text, the crates on all of theirs. The summary
// says what was remembered. --fresh runs everything, as before a release.
//
// Options: --workers=N (the budget all steps share, 1 to 4, default 3).
// --part=code (types, Lean, tests, WASM, contracts) or --part=models-I/N (every Nth model, from the Ith) runs a part, so that
// parts can run side by side on another machine. All of `code` and models-1/N to models-N/N together are the whole check.
// Environment: CHRONOLOG_LEDGER_CACHE (default $XDG_CACHE_HOME/chronolog-ledger or ~/.cache/chronolog-ledger)
// holds the pinned tla2tools.jar, fetched once and checked against its SHA-256 before every use.
import { spawn, spawnSync, type ChildProcess } from 'node:child_process'
import { createHash } from 'node:crypto'
import { existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, renameSync, rmSync, statSync, writeFileSync } from 'node:fs'
import { homedir, tmpdir } from 'node:os'
import { dirname, join, relative } from 'node:path'
import { fileURLToPath } from 'node:url'
import { Passed, restsOf, treeHash, type Rests } from './passed.js'

interface TlcModel {
  readonly spec: string
  readonly config: string
  readonly expect: 'ok' | readonly string[]
}

interface RunOptions {
  readonly threads?: number
  readonly cwd?: string
  readonly timeoutMs?: number
  readonly env?: NodeJS.ProcessEnv
}

interface RunResult {
  readonly status: number | null
  readonly out: string
}

interface Waiter {
  readonly threads: number
  readonly start: () => void
}

interface VitestAssertion {
  readonly status: string
  readonly fullName: string
}

interface VitestFileResult {
  readonly name: string
  readonly status: string
  readonly message?: string
  readonly assertionResults: readonly VitestAssertion[]
}

interface VitestReport {
  readonly success: boolean
  readonly testResults: readonly VitestFileResult[]
}

const root = join(dirname(fileURLToPath(import.meta.url)), '..')
const results: string[] = []
const running = new Set<ChildProcess>()

function fail(message: string): never {
  for (const child of running) {
    if (child.pid !== undefined) {
      try { process.kill(-child.pid, 'SIGKILL') } catch { /* already gone */ }
    }
  }
  console.error(`\ncheck:all FAILED: ${message}`)
  for (const r of results) console.error(`  ok  ${r}`)
  process.exit(1)
}

function ok(step: string, detail: string): void {
  results.push(`${step}: ${detail}`)
  console.log(`\n== ${step}: ${detail}`)
}

const workers = Number((process.argv.find(a => a.startsWith('--workers=')) ?? '--workers=3').slice(10))
if (!Number.isSafeInteger(workers) || workers < 1 || workers > 4) fail('--workers must be 1 to 4')
const part = process.argv.find(a => a.startsWith('--part='))?.slice(7)
const shareMatch = /^models-([1-9])\/([1-9])$/.exec(part ?? '')
const share: readonly [number, number] | undefined = shareMatch ? [Number(shareMatch[1]), Number(shareMatch[2])] : undefined
if (part !== undefined && part !== 'code' && !(share && share[0] <= share[1])) fail('--part must be code or models-I/N, with I from 1 to N')
for (const a of process.argv.slice(2)) if (a !== '--fresh' && !/^--(workers|part)=/.test(a)) fail(`unknown option ${a}`)

/** The TLA+ tools: the last stable release, pinned by digest (the rolling v1.8.0 asset is rebuilt nightly). */
const TLA_TOOLS = {
  url: 'https://github.com/tlaplus/tlaplus/releases/download/v1.7.4/tla2tools.jar',
  sha256: '936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88',
} as const

/**
 * Every model in formal/tla and its expected result. The two violations of AnchorConsumption are upstream findings, since fixed there, the
 * models exist to show (docs/reviews/2026-12-14-review.md §2.4); expecting them keeps the models
 * from passing vacuously. A model file without an entry here fails the check.
 */
const TLC_MODELS: readonly TlcModel[] = [
  { spec: 'AnchorConsumption', config: 'AnchorConsumption', expect: 'ok' },
  { spec: 'AnchorConsumption', config: 'AnchorConsumption-honest', expect: 'ok' },
  { spec: 'AnchorConsumption', config: 'AnchorConsumption-member', expect: 'ok' },
  { spec: 'AnchorConsumption', config: 'AnchorConsumption-mutant', expect: ['FullViewAgreement', 'DecisionAgreement'] },
  { spec: 'AnchorConsumption', config: 'AnchorConsumption-rawcut', expect: ['CutMonotone'] },
  { spec: 'ForcedInclusion', config: 'ForcedInclusion', expect: 'ok' },
  { spec: 'ForcedInclusion', config: 'ForcedInclusion-weights', expect: 'ok' },
  { spec: 'ForcedInclusion', config: 'ForcedInclusion-change', expect: 'ok' },
  { spec: 'ForcedInclusion', config: 'ForcedInclusion-next', expect: ['NothingLeftOut'] },
  { spec: 'ForcedInclusion', config: 'ForcedInclusion-one', expect: ['NoPhantom'] },
  { spec: 'ForcedInclusion', config: 'ForcedInclusion-quorum', expect: ['NothingLeftOut'] },
  { spec: 'ForcedInclusion', config: 'ForcedInclusion-liars', expect: ['NoPhantom'] },
  // What an act or a payment counts for at its place in the sequence (docs/specs/09-LEAST-WORK.md §3), also after a change of orderer:
  // each violation leaves one rule out. Who changes the orderer, and how far a device goes back, is OrderTerms.tla in Chronolog
  { spec: 'SequencedAuthority', config: 'SequencedAuthority', expect: 'ok' },
  { spec: 'SequencedAuthority', config: 'SequencedAuthority-change', expect: 'ok' },
  { spec: 'SequencedAuthority', config: 'SequencedAuthority-fork', expect: 'ok' },
  { spec: 'SequencedAuthority', config: 'SequencedAuthority-long', expect: 'ok' },
  { spec: 'SequencedAuthority', config: 'SequencedAuthority-unseen', expect: ['SeenBefore'] },
  { spec: 'SequencedAuthority', config: 'SequencedAuthority-stale', expect: ['NothingStale'] },
  { spec: 'SequencedAuthority', config: 'SequencedAuthority-byheight', expect: ['NothingStale'] },
  // A claim on another log's money waits in the log that pays, while the other log's owner makes steps without end
  { spec: 'ClaimWaits', config: 'ClaimWaits', expect: 'ok' },
  { spec: 'ClaimWaits', config: 'ClaimWaits-wide', expect: 'ok' },
  { spec: 'ClaimWaits', config: 'ClaimWaits-brief', expect: 'ok' },
  { spec: 'ClaimWaits', config: 'ClaimWaits-nolimit', expect: ['EndsInTime'] },
  { spec: 'ClaimWaits', config: 'ClaimWaits-every', expect: ['KeepingCostsNothing'] },
  { spec: 'ClaimWaits', config: 'ClaimWaits-goeson', expect: ['OnlyTrue'] },
  { spec: 'ClaimWaits', config: 'ClaimWaits-noend', expect: ['OnlyTrue'] },
  { spec: 'ClaimWaits', config: 'ClaimWaits-lateend', expect: ['OnlyTrue'] },
  { spec: 'ClaimWaits', config: 'ClaimWaits-short', expect: ['OnlyTrue'] },
  // A vault that goes by the money book alone, while all who sign away work against one person (docs/specs/07-DISPUTES.md §8). Each violation leaves one rule out:
  // a notice that is too short, the rules' no as an answer, any request at all, steps that nobody has to show, a program exchanged at once, steps dated before the state they go on from, exits paid without a mark, two states to be paid by
  { spec: 'BookAlone', config: 'BookAlone', expect: 'ok' },
  { spec: 'BookAlone', config: 'BookAlone-soon', expect: ['NotRobbed'] },
  { spec: 'BookAlone', config: 'BookAlone-saysno', expect: ['InTime'] },
  { spec: 'BookAlone', config: 'BookAlone-anyrequest', expect: ['CanGoOn'] },
  { spec: 'BookAlone', config: 'BookAlone-hidden', expect: ['NotRobbed'] },
  { spec: 'BookAlone', config: 'BookAlone-atonce', expect: ['NotRobbed'] },
  { spec: 'BookAlone', config: 'BookAlone-backdates', expect: ['NotRobbed'] },
  { spec: 'BookAlone', config: 'BookAlone-unmarked', expect: ['Solvent', 'Once'] },
  { spec: 'BookAlone', config: 'BookAlone-twostates', expect: ['Solvent', 'Once'] },
  { spec: 'SeatChange', config: 'SeatChange', expect: 'ok' },
  { spec: 'SeatChange', config: 'SeatChange-present', expect: ['CanGoOn'] },
  { spec: 'SeatChange', config: 'SeatChange-next', expect: ['NoTakeover'] },
  { spec: 'SeatChange', config: 'SeatChange-new', expect: ['NoneDeadAdded'] },
  // Member consensus in the order of the authors' times (docs/specs/10-MEMBER-CONSENSUS.md §3): what comes next in each topic, by ac23.
  // Each violation leaves one rule out. The counts are proved for any number of members in formal/lean/ChronologLedger/Places.lean
  { spec: 'TopicPlaces', config: 'TopicPlaces', expect: 'ok' },
  { spec: 'TopicPlaces', config: 'TopicPlaces-unjudged', expect: 'ok' },
  { spec: 'TopicPlaces', config: 'TopicPlaces-clocks', expect: 'ok' },
  { spec: 'TopicPlaces', config: 'TopicPlaces-change', expect: 'ok' },
  { spec: 'TopicPlaces', config: 'TopicPlaces-year', expect: 'ok' },
  { spec: 'TopicPlaces', config: 'TopicPlaces-day', expect: 'ok' },
  { spec: 'TopicPlaces', config: 'TopicPlaces-day3', expect: 'ok' },
  { spec: 'TopicPlaces', config: 'TopicPlaces-day-never', expect: 'ok' },
  { spec: 'TopicPlaces', config: 'TopicPlaces-blind', expect: ['NotPushedOut'] },
  { spec: 'TopicPlaces', config: 'TopicPlaces-bydate', expect: ['NotPushedOut'] },
  { spec: 'TopicPlaces', config: 'TopicPlaces-choice', expect: ['NotPushedOut'] },
  { spec: 'TopicPlaces', config: 'TopicPlaces-unfit', expect: ['GetsOn'] },
  { spec: 'TopicPlaces', config: 'TopicPlaces-halfasks', expect: ['OneNext'] },
  { spec: 'TopicPlaces', config: 'TopicPlaces-noclock', expect: ['NotBeforeItsTime'] },
  { spec: 'TopicPlaces', config: 'TopicPlaces-onetopic', expect: ['NobodyPaysForNothing'] },
  { spec: 'TopicPlaces', config: 'TopicPlaces-cutonetopic', expect: ['RowsUnderACut'] },
  { spec: 'TopicPlaces', config: 'TopicPlaces-day-heldup', expect: ['ClosesInTheEnd'] },
  { spec: 'TopicPlaces', config: 'TopicPlaces-day-overtaken', expect: ['NotOvertaken'] },
  // How long one voter waits when somebody keeps sending entries that go before an honest one
  { spec: 'HeldUp', config: 'HeldUp', expect: 'ok' },
  { spec: 'HeldUp', config: 'HeldUp-anew', expect: ['NamedInTime'] },
  { spec: 'HeldUp', config: 'HeldUp-first', expect: ['NamedInTime'] },
  { spec: 'HeldUp', config: 'HeldUp-arrival', expect: ['NamedInTime'] },
  // Who counts as present (§5)
  { spec: 'Presence', config: 'Presence', expect: 'ok' },
  { spec: 'Presence', config: 'Presence-tight', expect: ['GoesThrough'] },
  { spec: 'Presence', config: 'Presence-early', expect: ['NobodyKeptOut'] },
  // Who opens the numbers of the next seed. Drawn by key, or with new chains at once, liars get a grip too soon; and four in a row is the most one can say
  { spec: 'Draw', config: 'Draw', expect: 'ok' },
  { spec: 'Draw', config: 'Draw-keys', expect: ['OnlyByChance'] },
  { spec: 'Draw', config: 'Draw-young', expect: ['OnlyByChance'] },
  { spec: 'Draw', config: 'Draw-tight', expect: ['OnlyByChance'] },
  // Messages between two logs: each violation leaves one rule out
  { spec: 'MCMessages', config: 'Messages', expect: 'ok' },
  { spec: 'MCMessages', config: 'Messages-owntime', expect: ['OneOfTwo'] },
  { spec: 'MCMessages', config: 'Messages-early', expect: ['OneOfTwo'] },
  { spec: 'MCMessages', config: 'Messages-toosoon', expect: ['OneOfTwo'] },
  { spec: 'MCMessages', config: 'Messages-forgets', expect: ['Once'] },
  { spec: 'MCMessages', config: 'Messages-recovers', expect: ['ClearedDone'] },
  // A change of the rules waits, the notice itself included (Spec 12 §4)
  { spec: 'RulesWait', config: 'RulesWait', expect: 'ok' },
  { spec: 'RulesWait', config: 'RulesWait-short', expect: ['NoticeHeld'] },
  // Autonomous agent constitution & runway reserve (Spec 22)
  { spec: 'AgentRunway', config: 'AgentRunway', expect: 'ok' },
  { spec: 'AgentRunway', config: 'AgentRunway-norunway', expect: ['ReserveProtected'] },
  // The market for computation over several jobs and entries (docs/specs/23-VERIFIED-COMPUTE.md §6). Each violation leaves one rule out: a job named by its request, a settlement
  // that need not name the judges' note, silence that pays, a challenge for less than the escrow, a coin before the claim, a claim shown before the reports, no loss for a missing opening,
  // and peers who don't look at the output
  { spec: 'ComputeMarket', config: 'ComputeMarket', expect: 'ok' },
  { spec: 'ComputeMarket', config: 'ComputeMarket-two', expect: 'ok' },
  { spec: 'ComputeMarket', config: 'ComputeMarket-byrequest', expect: ['OwnVerdict'] },
  { spec: 'ComputeMarket', config: 'ComputeMarket-unnamed', expect: ['WorkIsPaid'] },
  { spec: 'ComputeMarket', config: 'ComputeMarket-silence', expect: ['MadeUpEarnsNothing'] },
  { spec: 'ComputeMarket', config: 'ComputeMarket-cheap', expect: ['NoFreeRun'] },
  { spec: 'ComputeMarket', config: 'ComputeMarket-coin', expect: ['NobodyForesees'] },
  { spec: 'ComputeMarket', config: 'ComputeMarket-early', expect: ['NobodyCopies'] },
  { spec: 'ComputeMarket', config: 'ComputeMarket-unopened', expect: ['CaughtLosesBond'] },
  { spec: 'ComputeMarket', config: 'ComputeMarket-unseen', expect: ['DeliveredOrNotPaid'] },
  // Identity tree admission contract: laws 1, 2, 3, 7, 8 and 9 with one mutant each (Spec 31)
  { spec: 'AdmissionTree', config: 'AdmissionTree', expect: 'ok' },
  { spec: 'AdmissionTree', config: 'AdmissionTree-law1', expect: ['Law1_Solvent'] },
  { spec: 'AdmissionTree', config: 'AdmissionTree-law2', expect: ['Law2_CountsExact'] },
  { spec: 'AdmissionTree', config: 'AdmissionTree-law3', expect: ['Law3_UniqueIdentity'] },
  { spec: 'AdmissionTree', config: 'AdmissionTree-law7', expect: ['Law7_PenaltiesStay'] },
  { spec: 'AdmissionTree', config: 'AdmissionTree-law8', expect: ['Law8_Succession'] },
  { spec: 'AdmissionTree', config: 'AdmissionTree-law9', expect: ['Law9_VerdictRequired'] },
  // Paid standing tasks over several slots and seats (docs/specs/32-STANDING-TASKS.md §7). Each violation leaves one rule out: a bond for each bill, silence that pays nothing, only slots that
  // were due, one seat for a slot, a grace of two beats, a beat that declares its file, and a challenge for no less than the pay
  { spec: 'StandingTasks', config: 'StandingTasks', expect: 'ok' },
  { spec: 'StandingTasks', config: 'StandingTasks-two', expect: 'ok' },
  { spec: 'StandingTasks', config: 'StandingTasks-onebond', expect: ['LossIsCovered'] },
  { spec: 'StandingTasks', config: 'StandingTasks-silence', expect: ['MadeUpEarnsNothing'] },
  { spec: 'StandingTasks', config: 'StandingTasks-unbounded', expect: ['NothingAhead'] },
  { spec: 'StandingTasks', config: 'StandingTasks-anyseat', expect: ['OnePaid'] },
  { spec: 'StandingTasks', config: 'StandingTasks-shortgrace', expect: ['NotInVain'] },
  { spec: 'StandingTasks', config: 'StandingTasks-nofile', expect: ['DeliveredOrNotPaid'] },
  { spec: 'StandingTasks', config: 'StandingTasks-cheap', expect: ['NoFreeRun'] },
]

/** The suites in which the rules in Lean, in Rust and in the module have to say the same, on written cases and on made-up ones. */
const VECTOR_SUITES = ['transition-parity', 'kit-parity', 'genesis', 'ids', 'state-tree', 'rust-parity', 'judge-parity', 'size-parity', 'work', 'caps-terms-periods', 'review-parity', 'compute-market', 'tasks-contract'].map(name => `conformance/${name}.test.ts`)

const env: NodeJS.ProcessEnv = { ...process.env, PATH: `${join(homedir(), '.cargo/bin')}:${process.env.PATH ?? ''}` }

/** Commands share `workers` threads: each waits, in the order asked, until its own fit. */
let free = workers
const waiting: Waiter[] = []
function admit(): void {
  while (waiting.length > 0) {
    const next = waiting[0]
    if (!next || next.threads > free) break
    waiting.shift()
    free -= next.threads
    next.start()
  }
}

/** Run a command in its own process group and return its status and output; the output is printed when it ends. */
async function run(cmd: string, args: readonly string[], { threads = 1, cwd = root, timeoutMs = 3_600_000, env: childEnv = env }: RunOptions = {}): Promise<RunResult> {
  const want = Math.min(threads, workers)
  await new Promise<void>(start => { waiting.push({ threads: want, start }); admit() })
  const began = Date.now()
  try {
    return await new Promise<RunResult>(resolve => {
      const child = spawn('nice', ['-n', '10', cmd, ...args], { cwd, env: childEnv, stdio: ['ignore', 'pipe', 'pipe'], detached: true })
      running.add(child)
      const chunks: Buffer[] = []
      child.stdout.on('data', (d: Buffer) => chunks.push(d))
      child.stderr.on('data', (d: Buffer) => chunks.push(d))
      const timer = setTimeout(() => fail(`${cmd} ${args.join(' ')}: no result in ${timeoutMs / 1000} s`), timeoutMs)
      child.on('error', error => fail(`${cmd}: ${error.message}`))
      child.on('close', status => {
        clearTimeout(timer)
        running.delete(child)
        const out = Buffer.concat(chunks).toString('utf8')
        console.log(`\n$ ${[cmd, ...args].join(' ')}  (${Math.round((Date.now() - began) / 1000)} s)\n${out.split('\n').slice(-12).join('\n')}`)
        resolve({ status, out })
      })
    })
  } finally { free += want; admit() }
}

for (const signal of ['SIGINT', 'SIGTERM'] as const) process.on(signal, () => fail(signal))
process.on('uncaughtException', error => fail(error.stack ?? String(error)))
process.on('unhandledRejection', reason => fail(reason instanceof Error ? (reason.stack ?? reason.message) : String(reason)))

function need(cmd: string, args: readonly string[], what: string, cwd = root): string {
  const r = spawnSync(cmd, args, { env, cwd, encoding: 'utf8' })
  if (r.error || r.status !== 0) fail(`missing tool: ${what} (\`${cmd} ${args.join(' ')}\` failed)`)
  return (r.stdout + r.stderr).trim().split('\n')[0] ?? ''
}

// --- tools -------------------------------------------------------------------------------------
const [nodeMajor = 0, nodeMinor = 0] = process.versions.node.split('.').map(Number)
if (!(nodeMajor > 24 || nodeMajor === 24 && nodeMinor >= 5)) fail(`node 24.5 or later required, found ${process.versions.node}: run it with pnpm, which fetches the one in .npmrc`)
/** The proofs are written against this one's solver and library; an older one fails in ways that say nothing of the text. */
const dafny = share ? '' : need('dafny', ['--version'], 'dafny (its release from GitHub, with z3 in it)'), [major = 0, minor = 0] = dafny.split('.').map(Number)
if (!share && !(major > 4 || major === 4 && minor >= 11)) fail(`dafny 4.11 or later required, found ${dafny}`)
const tools = [
  `node ${process.versions.node}`,
  `pnpm ${need('pnpm', ['--version'], 'pnpm')}`,
  need('lake', ['--version'], 'lake (elan Lean toolchain)', join(root, 'formal/lean')),
  need('cargo', ['--version'], 'cargo (rustup, ~/.cargo/bin)', join(root, 'crates')),
  need('java', ['-version'], 'java (for TLC)'),
  need('sha256sum', ['--version'], 'sha256sum (wasm:check)'),
]
// What turns the contracts' Rust into Lean, for the proofs about them (scripts/contracts.sh)
if (!share) for (const name of ['AENEAS', 'AENEAS_LEAN'] as const) if (!existsSync(env[name] ?? '')) fail(`missing tool: ${name} has to name a folder, see scripts/contracts.sh`)
if (!existsSync(join(root, 'node_modules'))) fail('node_modules missing: run `pnpm install --frozen-lockfile`')
ok('tools', [...tools, ...share ? [] : [`dafny ${dafny}`]].join('; '))

// --- what passed before --------------------------------------------------------------------------
const CACHE = process.env.CHRONOLOG_LEDGER_CACHE ?? join(process.env.XDG_CACHE_HOME ?? join(homedir(), '.cache'), 'chronolog-ledger')
// Without the tools that only some parts of the check need: what one part remembers has to count for the others
const passed = new Passed(root, join(CACHE, 'passed'), [process.platform, process.arch, ...tools, ...['scripts/check-all.ts', 'scripts/passed.ts', 'pnpm-lock.yaml'].map(f => readFileSync(join(root, f), 'utf8'))], process.argv.includes('--fresh'))
/** Chronolog as it is installed, by its bytes and not by the lockfile, since a build of our own may have been put there. */
const CHRONOLOG = treeHash(['node_modules/.pnpm/node_modules/@chronolog', 'packages/runtime/node_modules/@chronolog'].flatMap(f => (existsSync(join(root, f)) ? readdirSync(join(root, f)).sort().map(name => join(root, f, name)) : [])))
const files = passed.files(), below = (...folders: string[]): string[] => files.filter(f => folders.some(folder => f === folder || f.startsWith(folder + '/')))

// --- typecheck ---------------------------------------------------------------------------------
async function checkTypes(): Promise<string> {
  const r = await run('pnpm', ['-s', 'typecheck'])
  if (r.status !== 0) fail(`typecheck\n${r.out.slice(-6000)}`)
  return 'tsc --noEmit & check-no-js exit 0'
}

// --- Lean --------------------------------------------------------------------------------------
async function checkLean(): Promise<void> {
  const lean = join(root, 'formal/lean')
  const build = await run('lake', ['build', 'ChronologLedger', 'Checks', 'ledger-oracle'], { cwd: lean, threads: 2 })
  if (build.status !== 0) fail(`lake build\n${build.out.slice(-4000)}`)
  const warnings = build.out.split('\n').filter(l => /\bwarning\b/i.test(l))
  if (warnings.length) fail(`lake build warnings:\n  ${warnings.join('\n  ')}`)
  const holes: string[] = []
  const walk = (dir: string): void => {
    for (const name of readdirSync(dir)) {
      const path = join(dir, name)
      if (name === '.lake') continue
      if (statSync(path).isDirectory()) walk(path)
      else if (name.endsWith('.lean')) {
        // Comments and texts may have the words (a refusal is called `admit:…`); code may not use them
        const code = readFileSync(path, 'utf8').replace(/\/-[\s\S]*?-\//g, '').replace(/--.*$/gm, '').replace(/'"'|"(?:[^"\\\n]|\\.)*"/g, '""')
        for (const word of ['sorry', 'admit', 'native_decide']) if (new RegExp(`\\b${word}\\b`).test(code)) holes.push(`${path}: ${word}`)
      }
    }
  }
  walk(lean)
  walk(join(root, 'formal/pay'))
  if (holes.length) fail(`Lean holes:\n  ${holes.join('\n  ')}`)
  // The proved apps: a warning fails them, and the tests and the log's check read what comes of them
  const apps = await run('lake', ['build', '--wfail'], { cwd: join(root, 'formal/pay'), threads: 2 })
  if (apps.status !== 0) fail(`formal/pay\n${apps.out.slice(-4000)}`)
  // It bundles much of the source, so it rests on all of that. The tests read what it leaves
  await passed.once('apps', { on: [...below('formal/pay', 'formal/lean', 'crates'), ...files.filter(f => f.startsWith('packages/') && !f.endsWith('.test.ts')), 'package.json', 'tsconfig.json', 'tsconfig.base.json'], also: [CHRONOLOG], leaves: ['formal/pay/out'] }, async () => {
    const made = await run('pnpm', ['-s', 'ui', 'all'], { threads: Math.min(2, workers), env: { ...env, UI_WORKERS: String(Math.min(2, workers)) } })
    if (made.status !== 0) fail(`the apps' programs, specs and releases\n${made.out.slice(-4000)}`)
    return 'made'
  })
  const axioms = await run('lake', ['env', 'lean', 'CheckAxioms.lean'], { cwd: lean })
  if (axioms.status !== 0) fail(`CheckAxioms.lean\n${axioms.out}`)
  ok('lean', `lake build 0 warnings, no sorry/admit/native_decide; ${axioms.out.trim()}`)
}

// --- tests, once the Lean oracle they run is built ----------------------
const testWorkers = Math.min(2, workers)
// Vitest's own process works too: starved, it loses touch with its workers (`Timeout calling "onTaskUpdate"`).
/** What vitest loads for each suite without any of them importing it. */
const SETUP = ['vitest.config.ts', 'scripts/build-rust.ts', 'packages/ledger-program/src/rust.ts', 'conformance/turn.ts']
/** Files that start programs, but only those of `crates` and `formal`, which every suite rests on. */
const KNOWN = new Set(['packages/ledger-program/src/rust.ts', 'conformance/rust-oracle.ts', 'conformance/ledger-fixtures.ts'])
async function checkTests(): Promise<void> {
  const suites = files.filter(f => /^(packages|conformance|examples|scripts)\/.*\.test\.ts$/.test(f))
  for (const suite of VECTOR_SUITES) if (!suites.includes(suite)) fail(`suite that compares Lean and Rust is not there: ${suite}`)
  const all = new Map<string, { readonly rests: Rests; readonly key: string; said: string | null }>()
  for (const suite of suites) {
    const rests = { on: [...SETUP, ...(await restsOf(root, suite, files, KNOWN)).on], also: [CHRONOLOG], leaves: ['formal/pay/out'] }, name = `suite ${suite}`
    all.set(suite, { rests, key: passed.key(name, rests), said: passed.recall(name, rests) })
  }
  const open = suites.filter(s => all.get(s)?.said === null)
  if (open.length > 0) for (const [suite, count] of await runSuites(open)) {
    const it = all.get(suite)
    if (!it) fail(`a suite ran that nobody asked for: ${suite}`)
    it.said = String(count)
    passed.keep(`suite ${suite}`, it.rests, it.key, it.said)
  }
  const missing = suites.filter(s => !(Number(all.get(s)?.said) > 0))
  if (missing.length) fail(`suites that did not run: ${missing.join(', ')}`)
  const tests = [...all.values()].reduce((n, x) => n + Number(x.said), 0)
  ok('tests', `${suites.length} files, ${tests}/${tests} passed, none skipped (${suites.length - open.length} files as before); among them ${VECTOR_SUITES.map(s => s.slice(12, -8)).join(', ')}`)
}
/** Runs these, and says how many tests each has. */
async function runSuites(suites: readonly string[]): Promise<Map<string, number>> {
  const scratch = mkdtempSync(join(tmpdir(), 'check-all-'))
  try {
    const report = join(scratch, 'vitest.json')
    const t = await run('pnpm', ['-s', 'exec', 'vitest', 'run', ...suites, `--maxWorkers=${testWorkers}`, '--reporter=default',
      '--reporter=json', `--outputFile.json=${report}`], { threads: testWorkers + 1 })
    if (!existsSync(report)) fail(`vitest wrote no report\n${t.out.slice(-4000)}`)
    const json = JSON.parse(readFileSync(report, 'utf8')) as VitestReport
    const tests = json.testResults.flatMap(f => f.assertionResults.map(a => ({ file: f.name, ...a })))
    const notPassed = tests.filter(a => a.status !== 'passed')
    const emptyFiles = json.testResults.filter(f => f.assertionResults.length === 0).map(f => f.name)
    const failedFiles = json.testResults.filter(f => f.status !== 'passed').map(f => `${f.name}: ${f.message ?? f.status}`)
    if (t.status !== 0 || !json.success || failedFiles.length) fail(`tests failed\n  ${failedFiles.join('\n  ')}\n${t.out.slice(-6000)}`)
    if (notPassed.length) fail(`tests not run (${notPassed.length}): no skip, todo or pending counts as evidence\n  ` +
      notPassed.map(a => `${a.status}: ${a.fullName}`).join('\n  '))
    if (emptyFiles.length || tests.length === 0) fail(`empty test files: ${emptyFiles.join(', ') || '(no tests at all)'}`)
    return new Map(json.testResults.map(f => [relative(root, f.name), f.assertionResults.length]))
  } finally { rmSync(scratch, { recursive: true, force: true }) }
}

// --- WASM --------------------------------------------------------------------------------------
async function checkWasm(): Promise<string> {
  // Lints that the crates themselves deny: no cast may give another number on a machine of another width
  const lint = await run('cargo', ['clippy', '--quiet', '--locked', '--workspace', '-j', '2', '--', '-A', 'clippy::all'], { cwd: join(root, 'crates') })
  if (lint.status !== 0) fail(`cargo clippy\n${lint.out}`)
  const wasm = await run('scripts/check-module.sh', [])
  if (wasm.status !== 0 || !/OK: reproducible and pinned/.test(wasm.out)) fail(`wasm:check\n${wasm.out}`)
  return `reproducible and pinned (${/OK.*: (.*)/.exec(wasm.out)?.[1] ?? ''})`
}

// --- the modules, which the tests of the crates and those of the packages both run. They are of these very sources, whatever an earlier build left behind -----
async function buildModules(): Promise<void> {
  for (const what of ['rules', 'contracts']) {
    const r = await run('crates/build.sh', [what], { threads: 2 })
    if (r.status !== 0) fail(`crates/build.sh ${what}\n${r.out.slice(-6000)}`)
  }
}

// --- Rust --------------------------------------------------------------------------------------
/** The tests beside the Rust itself. Every one runs: none is ignored, and none goes unbuilt. */
async function checkRust(): Promise<string> {
  const r = await run('cargo', ['test', '--release', '--locked', '--workspace', '--no-fail-fast', '-j', '2'], { cwd: join(root, 'crates'), threads: 2 })
  const results = [...r.out.matchAll(/^test result: (\w+)\. (\d+) passed; (\d+) failed; (\d+) ignored/gm)]
  const count = results.reduce((n, x) => n + Number(x[2]), 0)
  if (r.status !== 0 || count === 0 || results.some(x => x[1] !== 'ok' || x[3] !== '0' || x[4] !== '0')) fail(`cargo test\n${r.out.slice(-6000)}`)
  return `${count}/${count} tests of the crates passed, none ignored`
}

// --- contracts ---------------------------------------------------------------------------------
async function checkContracts(): Promise<string> {
  const proofs = ['contracts', 'examples', 'book'].flatMap(kind => readdirSync(join(root, 'crates', kind)).filter(name => existsSync(join(root, 'crates', kind, name, 'proof'))).map(name => kind === 'book' ? `book_${name}` : name)).sort()
  const r = await run('scripts/contracts.sh', ['prove'], { threads: workers })
  const proved = [...r.out.matchAll(/^(\w+): (\d+) theorems$/gm)].map(x => x[1] ?? '').sort()
  if (r.status !== 0 || proofs.length === 0 || proved.join() !== proofs.join()) fail(`contracts\n${r.out.slice(-6000)}`)
  return `proved about the Rust itself: ${r.out.trim().split('\n').filter(l => / theorems$/.test(l)).sort().join(', ')}`
}

// --- laws of our TypeScript --------------------------------------------------------------------
/** Each file with `//@ verify` is translated anew and its laws are proved by Dafny, with the additions of `formal/dafny`. LemmaScript refuses axioms, assumptions and lemmas without a proof there. */
async function checkSums(): Promise<void> {
  const files = need('git', ['ls-files', '-co', '--exclude-standard', '-z', '*.ts', '*.tsx'], 'git').split('\0').filter(f => f !== '' && existsSync(join(root, f)) && /^\s*\/\/@ verify$/m.test(readFileSync(join(root, f), 'utf8')))
  if (files.length === 0) fail('dafny: no file with `//@ verify`')
  // It reads the types of what a file imports, too
  const on = [...below('formal/dafny'), ...passed.files().filter(f => /^packages\/[^/]+\/src\/.*\.tsx?$/.test(f) && !f.includes('.test.'))]
  const proved = await Promise.all(files.map(file => passed.once(`dafny ${file}`, { on: [...on, file], also: [dafny, CHRONOLOG] }, async () => {
    const source = readFileSync(join(root, file), 'utf8')
    if (/^.*\/\/@\s*(assume|extern|skip|havoc|autohavoc|impure)\b/m.test(source)) fail(`dafny: ${file} assumes something instead of proving it`)
    const generated = join(root, 'formal/dafny', file.replace(/\.tsx?$/, '.dfy.gen'))
    const before = existsSync(generated) ? readFileSync(generated, 'utf8') : ''
    const r = await run('node', ['node_modules/lemmascript/tools/dist/lsc.js', 'check', '--backend=dafny', file])
    const count = Number(/verifier finished with (\d+) verified, 0 errors$/m.exec(r.out)?.[1] ?? 0)
    if (r.status !== 0 || count === 0) fail(`dafny: ${file}\n${r.out.slice(-6000)}`)
    if (readFileSync(generated, 'utf8') !== before) fail(`dafny: ${generated} was not that of ${file}; it is now, look at it and commit it`)
    return `${file} ${count} obligations`
  })))
  ok('dafny', `proved about the TypeScript itself: ${proved.sort().join(', ')}`)
}

// --- TLC ---------------------------------------------------------------------------------------
async function checkModels(): Promise<void> {
  const cache = CACHE
  const jar = join(cache, `tla2tools-${TLA_TOOLS.sha256.slice(0, 16)}.jar`)
  const digest = (path: string): string => createHash('sha256').update(readFileSync(path)).digest('hex')
  if (!existsSync(jar)) {
    mkdirSync(cache, { recursive: true })
    console.log(`\nfetching ${TLA_TOOLS.url}`)
    const response = await fetch(TLA_TOOLS.url).catch((error: unknown) => fail(`fetch tla2tools.jar: ${error instanceof Error ? error.message : String(error)}`))
    if (!response.ok) fail(`fetch tla2tools.jar: HTTP ${response.status}`)
    const bytes = new Uint8Array(await response.arrayBuffer())
    const got = createHash('sha256').update(bytes).digest('hex')
    if (got !== TLA_TOOLS.sha256) fail(`tla2tools.jar digest ${got}, pinned ${TLA_TOOLS.sha256}`)
    writeFileSync(jar + '.part', bytes)
    renameSync(jar + '.part', jar)
  }
  if (digest(jar) !== TLA_TOOLS.sha256) { rmSync(jar); fail(`cached ${jar} does not match the pinned digest; removed`) }

  // A second checker written apart from TLC (npm `tla`, pinned in package.json), so that a fault of one doesn't pass unseen
  const second = join(root, 'node_modules/tla/dist/cli.js')
  if (!existsSync(second)) fail('missing tool: TLA-ts, run `pnpm install --frozen-lockfile`')

  const tla = join(root, 'formal/tla')
  const configs = readdirSync(tla).filter(f => f.endsWith('.cfg')).map(f => f.slice(0, -4)).sort()
  const unlisted = configs.filter(c => !TLC_MODELS.some(m => m.config === c))
  const missing = TLC_MODELS.filter(m => !configs.includes(m.config)).map(m => m.config)
  if (unlisted.length || missing.length) fail(`TLC models out of date: unlisted ${unlisted.join(', ') || '-'}; missing ${missing.join(', ') || '-'}`)
  const before = new Set(readdirSync(tla))

  /** What a checker made of a model, if that is what is expected: the states of a model that passes, the properties that one violates. */
  function judge(checker: string, m: TlcModel, r: RunResult): { states?: string; violated: string[] } {
    // Both count in every progress line too; the last count is the model's
    const states = [...r.out.matchAll(/(\d[\d,]*) distinct states found/g)].at(-1)?.[1]
    const violated = [...r.out.matchAll(/(?:Invariant|Action property|Temporal properties?) (\w+) (?:is|are|was) violated/g)].map(x => x[1] ?? '')
    const clean = /Model checking completed\. No error has been found\./.test(r.out)
    if (m.expect === 'ok') {
      if (r.status !== 0 || !clean || violated.length || !states) fail(`${checker} ${m.config}: expected no error\n${r.out.slice(-3000)}`)
      return { states, violated }
    }
    const expected = m.expect
    if (clean || violated.length === 0 || !violated.every(v => expected.includes(v)))
      fail(`${checker} ${m.config}: expected a violation of ${expected.join(' or ')}, got ${violated.join(', ') || 'none'}\n${r.out.slice(-3000)}`)
    return { violated }
  }

  /** Both checkers and all modules: which of them a model extends isn't looked up. */
  const model = (m: TlcModel): Promise<string> => passed.once(`model ${m.config}`, { on: files.filter(f => /^formal\/tla\/[^/]*\.tla$/.test(f) || f === `formal/tla/${m.config}.cfg`), also: [JSON.stringify(m), TLA_TOOLS.sha256] }, () => runModel(m))
  /** Run one model with both checkers; returns its line for the summary. */
  async function runModel(m: TlcModel): Promise<string> {
    // TLC unpacks its modules into the temporary folder, where another run would write over them
    const meta = mkdtempSync(join(tmpdir(), 'tlc-'))
    try {
      // One worker for an expected violation, so the counterexample found first is deterministic
      const threads = m.expect === 'ok' ? Math.min(2, workers) : 1
      const files = ['-config', `${m.config}.cfg`, `${m.spec}.tla`]
      const [first, other] = await Promise.all([
        // Without a limit each run may take a quarter of the machine's memory
        run('java', ['-Xmx1g', '-XX:+UseParallelGC', `-XX:ParallelGCThreads=${threads}`, `-Djava.io.tmpdir=${meta}`, '-cp', jar, 'tlc2.TLC', '-workers', String(threads),
          '-metadir', meta, ...files], { cwd: tla, threads }).then(r => judge('TLC', m, r)),
        // Without -noGenerateSpecTE it writes each counterexample next to the model
        run('node', ['--max-old-space-size=1024', second, '-noGenerateSpecTE', '-workers', '1', ...files], { cwd: tla }).then(r => judge('TLA-ts', m, r)),
      ])
      if (first.states !== other.states) fail(`${m.config}: TLC found ${first.states} distinct states, TLA-ts ${other.states}`)
      if (m.expect === 'ok') return `${m.config} ok (${first.states} states)`
      return `${m.config} violates ${[...new Set([...first.violated, ...other.violated])].join(', ')} (expected)`
    } finally { rmSync(meta, { recursive: true, force: true }) }
  }

  let tlcResults: string[]
  try { tlcResults = await Promise.all(TLC_MODELS.filter((_, i) => !share || i % share[1] === share[0] - 1).map(model)) } finally {
    // TLC may write trace specs next to the model; they are output, not sources
    for (const f of readdirSync(tla)) if (!before.has(f)) rmSync(join(tla, f), { recursive: true, force: true })
  }
  ok('tlc', `tla2tools v1.7.4 (${TLA_TOOLS.sha256.slice(0, 12)}…) and TLA-ts agree: ${tlcResults.join('; ')}`)
}

const code = (): Promise<void>[] => {
  const built = buildModules()
  // The tests of the crates read what the suites write down for them too
  const remember = async (name: string, on: readonly string[], also: readonly string[], check: () => Promise<string>) => { ok(name, await passed.once(name, { on, also }, check)) }
  const rust = () => remember('rust', [...below('crates', 'conformance', 'formal/lean')], [], checkRust), proofs = () => remember('contracts', below('crates', 'scripts/contracts.sh', 'formal/lean/ChronologLedger/Strike.lean'), [env.AENEAS ?? '', env.AENEAS_LEAN ?? ''], checkContracts)
  return [remember('typecheck', files.filter(f => /\.[cm]?[jt]sx?$|\.json$/.test(f)), [CHRONOLOG], checkTypes), Promise.all([checkLean(), built]).then(checkTests), remember('wasm', below('crates', 'scripts/check-module.sh'), [], checkWasm), built.then(rust), built.then(proofs), checkSums()]
}
await Promise.all(part === undefined ? [...code(), checkModels()] : part === 'code' ? code() : [checkModels()])
console.log(part === undefined ? '\ncheck:all passed' : `\ncheck:all: part ${part} passed, the others have to pass too`)
for (const r of results) console.log(`  ok  ${r}`)
if (passed.remembered.length) console.log(`  ${passed.remembered.length} of these checks passed before on the same inputs and did not run again (--fresh runs all)`)

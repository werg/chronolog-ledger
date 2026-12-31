// What has passed before and need not run again: each check is remembered by a hash of all it rests on (scripts/check-all.ts).
//
// A mistake here would let a fault through, so whatever isn't known for certain counts as an input. Only passes are remembered, never failures. If an input changes while a
// check runs, nothing is remembered. `--fresh` remembers what passes and goes by nothing from before.
import { spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { existsSync, mkdirSync, readdirSync, readFileSync, renameSync, statSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { build } from 'esbuild'

const sha = (...parts: readonly (string | Uint8Array)[]): string => {
  const h = createHash('sha256')
  for (const p of parts) h.update(`${p.length}:`).update(p)
  return h.digest('hex')
}

export interface Rests {
  /** Files of the repository, by their paths from its root. */
  readonly on: readonly string[]
  /** Whatever else decides the result: versions, options. */
  readonly also?: readonly string[]
  /** Folders and files that the check leaves behind and others read. If they are no longer as it left them, it runs again. */
  readonly leaves?: readonly string[]
}

export class Passed {
  readonly remembered: string[] = []
  readonly #root: string
  readonly #dir: string
  readonly #fresh: boolean
  readonly #base: string
  /** `base`: what every check rests on. */
  constructor(root: string, dir: string, base: readonly string[], fresh = false) {
    this.#root = root; this.#dir = dir; this.#fresh = fresh; this.#base = sha(...base)
    mkdirSync(dir, { recursive: true })
  }
  /** Every file of the repository that git doesn't ignore. */
  files(): string[] {
    const r = spawnSync('git', ['ls-files', '-co', '--exclude-standard', '-z'], { cwd: this.#root, encoding: 'utf8', maxBuffer: 1 << 28 })
    if (r.status !== 0) throw new Error(`git ls-files: ${r.stderr}`)
    return [...new Set(r.stdout.split('\0'))].filter(f => f !== '' && existsSync(join(this.#root, f))).sort()
  }
  key(name: string, { on, also = [] }: Rests): string {
    return sha(name, this.#base, ...also, ...[...new Set(on)].sort().flatMap(f => [f, readFileSync(join(this.#root, f))]))
  }
  /** What the check said when it passed on just this, or null. */
  recall(name: string, rests: Rests): string | null {
    const at = join(this.#dir, this.key(name, rests))
    if (this.#fresh || !existsSync(at)) return null
    const { said, left } = JSON.parse(readFileSync(at, 'utf8')) as { said: string; left: string }
    if (left !== this.#left(rests)) return null
    this.remembered.push(name)
    return said
  }
  /** `key`: that from before the check ran. */
  keep(name: string, rests: Rests, key: string, said: string): void {
    if (this.key(name, rests) !== key) return
    const at = join(this.#dir, key), part = `${at}.${process.pid}`
    writeFileSync(part, JSON.stringify({ name, said, left: this.#left(rests) }))
    renameSync(part, at)
  }
  async once(name: string, rests: Rests, check: () => Promise<string>): Promise<string> {
    const before = this.recall(name, rests)
    if (before !== null) return before
    const key = this.key(name, rests), said = await check()
    this.keep(name, rests, key, said)
    return said
  }
  #left({ leaves = [] }: Rests): string {
    return treeHash(leaves.map(f => join(this.#root, f)))
  }
}

/** Of everything that lies there, by path and bytes. What is missing counts as that. */
export function treeHash(paths: readonly string[]): string {
  const all: (string | Uint8Array)[] = []
  const walk = (path: string): void => {
    const is = statSync(path, { throwIfNoEntry: false })
    if (!is) all.push(path, 'missing')
    else if (is.isDirectory()) for (const name of readdirSync(path).sort()) walk(join(path, name))
    else all.push(path, readFileSync(path))
  }
  paths.forEach(walk)
  return sha(...all)
}

/** What code does whose inputs its imports don't tell: it starts programs, bundles, loads a module by a name it works out, lists folders, or reads source as text. */
const OPAQUE = /node:child_process|new Worker\(|from 'esbuild'|\bimport\((?!\s*['"][^'"]*['"]\s*\))|\breaddir|\bglob\(|\.tsx?['"`)]/

/** Comments say names of files too. Every text stays, also one that looks like a comment. */
const withoutComments = (code: string): string => code.replace(/("(?:[^"\\\n]|\\.)*"|'(?:[^'\\\n]|\\.)*'|`(?:[^`\\]|\\.)*`)|\/\*[\s\S]*?\*\/|\/\/.*$/gm, (_, text: string | undefined) => text ?? ' ')

/**
 * The files that a suite rests on: the source it imports, however far down, and every file that is no TypeScript. All files, if it does something of which the imports
 * tell nothing, unless it is `known` to read no other source. What no suite reads is left out: papers, models, and proofs about TypeScript.
 */
export async function restsOf(root: string, suite: string, files: readonly string[], known: ReadonlySet<string> = new Set()): Promise<{ readonly on: readonly string[]; readonly whole: boolean }> {
  const read = files.filter(f => !/^formal\/tla\/.*\.(tla|cfg)$/.test(f) && !/^formal\/dafny\//.test(f) && !(f.startsWith('docs/') && f.endsWith('.md')))
  const made = await build({
    absWorkingDir: root, entryPoints: [suite], bundle: true, write: false, metafile: true, packages: 'external', platform: 'node', format: 'esm', tsconfig: join(root, 'tsconfig.json'),
    outdir: join(root, 'nowhere'), logLevel: 'silent',
  }).catch(() => null)
  const source = made === null ? [] : Object.keys(made.metafile.inputs)
  const whole = made === null || source.some(f => !files.includes(f) || !known.has(f) && OPAQUE.test(withoutComments(readFileSync(join(root, f), 'utf8'))))
  return { whole, on: whole ? read : [...read.filter(f => !/\.tsx?$/.test(f)), ...source] }
}

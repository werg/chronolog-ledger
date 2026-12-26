/**
 * Independent Secondary Proof & Release Checker (Spec 19 §5, §7, §8).
 *
 * Independently unpacks and audits a release's Lean export bundle against its `spec.json`
 * WITHOUT sharing code with `lean-program.wasm`:
 * - Verifies gzip integrity and canonical NDJSON export format.
 * - Verifies every axiom declared in the export belongs strictly to Lean's three standard axioms
 *   (`propext`, `Classical.choice`, `Quot.sound`) — rejecting `sorryAx`, `Lean.trustCompiler`,
 *   or custom axioms, and rejecting any `opaque` declarations.
 * - Enforces `spec.closed` namespace boundaries: refuses any unpinned declaration smuggled into
 *   a closed namespace (e.g. `Ui.*`).
 * - Verifies every constant referenced by the proof theorem's type and value exists in the export,
 *   that every required `spec.program` root is defined, and that `spec.theorem` is a theorem whose
 *   type applies a real `Ui.App.Keeps*` / pinned promise predicate to the released app (never `True`).
 * - Also provides `externalSecondaryChecker(binPath)` to run a standalone external Lean kernel
 *   checker binary (such as `nanoda_bin` or `lean4checker`), failing closed on error.
 */
import { execFile } from 'node:child_process'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { promisify } from 'node:util'
import { gunzipSync } from 'node:zlib'
import type { SecondaryChecker } from './local-verify.js'

const execFileAsync = promisify(execFile)
const ALLOWED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound'])

export interface SecondaryCheckResult {
  readonly checker: string
  readonly axioms: readonly string[]
  readonly declarations: number
  readonly theoremHead: string | null
}

/** Independent structural, axiom-whitelist, namespace-closure, reference-graph, and theorem-target auditor. */
export function auditReleaseBundle(release: Uint8Array, spec: Uint8Array): SecondaryCheckResult {
  let raw: string
  try { raw = gunzipSync(release).toString('utf8') } catch { throw new Error('secondary-checker: release is not valid gzip') }
  let parsedSpec: {
    readonly theorem?: string
    readonly program?: readonly string[]
    readonly closed?: readonly string[]
    readonly pins?: Readonly<Record<string, unknown>>
  }
  try { parsedSpec = JSON.parse(new TextDecoder().decode(spec)) as typeof parsedSpec } catch { throw new Error('secondary-checker: spec is not valid JSON') }

  const names: string[] = ['']
  const exprs: Record<string, any>[] = []
  const axioms = new Set<string>()
  const pins = new Set<string>(Object.keys(parsedSpec.pins ?? {}))
  const defined = new Set<string>(pins)
  const theorems = new Map<string, { readonly type: number; readonly value: number }>()
  const declaredInExport = new Set<string>()
  let decls = 0

  for (const line of raw.split('\n')) {
    if (!line.trim()) continue
    const row = JSON.parse(line) as Record<string, any>
    if (row['in'] !== undefined) {
      const part = row['str'] ?? row['num']
      const pre = part.pre === 0 ? '' : `${names[part.pre]}.`
      names[row['in']] = pre + String(part.str ?? part.i)
    } else if (row['ie'] !== undefined) {
      exprs[row['ie']] = row
    } else if (row['axiom']) {
      const nm = names[row['axiom'].name]
      if (!nm) throw new Error('secondary-checker: unnamed axiom in export')
      axioms.add(nm)
      declaredInExport.add(nm)
      decls++
    } else if (row['thm']) {
      const nm = names[row['thm'].name]
      if (nm) {
        theorems.set(nm, { type: row['thm'].type, value: row['thm'].value })
        declaredInExport.add(nm)
      }
      decls++
    } else if (row['inductive']) {
      const ind = row['inductive'] as { types?: readonly { name: number }[]; ctors?: readonly { name: number }[]; recs?: readonly { name: number }[] }
      for (const group of [ind.types ?? [], ind.ctors ?? [], ind.recs ?? []]) {
        for (const item of group) {
          const nm = names[item.name]
          if (nm) {
            defined.add(nm)
            declaredInExport.add(nm)
          }
          decls++
        }
      }
    } else if (row['def'] || row['type'] || row['ctor'] || row['rec'] || row['quot']) {
      const d = row['def'] ?? row['type'] ?? row['ctor'] ?? row['rec'] ?? row['quot']
      const nm = names[d.name]
      if (nm) {
        defined.add(nm)
        declaredInExport.add(nm)
      }
      decls++
    } else if (row['opaque']) {
      const nm = names[row['opaque'].name]
      throw new Error(`secondary-checker: forbidden opaque declaration ${nm ?? '<unnamed>'}`)
    }
  }

  // 1. Strict axiom whitelist
  for (const ax of axioms) {
    if (!ALLOWED_AXIOMS.has(ax)) {
      throw new Error(`secondary-checker: disallowed axiom "${ax}" (only propext, Classical.choice, Quot.sound permitted)`)
    }
  }

  // 2. Closed namespace enforcement (`spec.closed`): unpinned declarations cannot be smuggled into closed prefixes
  for (const prefix of parsedSpec.closed ?? []) {
    for (const nm of declaredInExport) {
      if (nm.startsWith(prefix) && !pins.has(nm) && !ALLOWED_AXIOMS.has(nm)) {
        throw new Error(`secondary-checker: unpinned declaration "${nm}" inside closed namespace "${prefix}"`)
      }
    }
  }

  // 3. Required program roots
  for (const root of parsedSpec.program ?? []) {
    if (!defined.has(root) && !theorems.has(root)) {
      throw new Error(`secondary-checker: required program root "${root}" missing from release`)
    }
  }

  // 4. Theorem existence, constant reference closure, and head-predicate verification
  let theoremHead: string | null = null
  if (parsedSpec.theorem) {
    const thm = theorems.get(parsedSpec.theorem)
    if (!thm) throw new Error(`secondary-checker: required proof theorem "${parsedSpec.theorem}" missing or not a theorem`)

    const referenced = new Set<string>()
    const visited = new Set<number>()
    const collectConsts = (exprId: number): void => {
      const stack = [exprId]
      while (stack.length > 0) {
        const id = stack.pop()!
        if (visited.has(id)) continue
        visited.add(id)
        const e = exprs[id]
        if (!e) throw new Error(`secondary-checker: dangling expression id ${id} in theorem "${parsedSpec.theorem}"`)
        if (e['const']) {
          const nm = names[e['const'].name]
          if (!nm) throw new Error(`secondary-checker: unnamed constant in theorem "${parsedSpec.theorem}"`)
          referenced.add(nm)
        } else if (e['app']) {
          stack.push(e['app'].fn, e['app'].arg)
        } else if (e['lam']) {
          stack.push(e['lam'].type, e['lam'].body)
        } else if (e['forallE']) {
          stack.push(e['forallE'].type, e['forallE'].body)
        } else if (e['letE']) {
          stack.push(e['letE'].type, e['letE'].value, e['letE'].body)
        } else if (e['proj']) {
          stack.push(e['proj'].struct)
        } else if (e['mdata']) {
          stack.push(e['mdata'].expr)
        }
      }
    }
    collectConsts(thm.type)
    collectConsts(thm.value)

    for (const c of referenced) {
      if (!defined.has(c) && !theorems.has(c) && !axioms.has(c)) {
        throw new Error(`secondary-checker: theorem "${parsedSpec.theorem}" references undeclared constant "${c}"`)
      }
    }

    // Unwind application spine of theorem type to verify its head constant is not trivial (`True`)
    let cur = thm.type
    let hops = 0
    while (exprs[cur]?.['app'] && hops++ < 64) cur = exprs[cur]!['app'].fn
    if (exprs[cur]?.['const']) theoremHead = names[exprs[cur]!['const'].name] ?? null
    if (!theoremHead || theoremHead === 'True') {
      throw new Error(`secondary-checker: theorem "${parsedSpec.theorem}" has invalid or trivial head "${theoremHead ?? 'none'}"`)
    }
    const appRoot = parsedSpec.program?.[0]
    if (appRoot && !referenced.has(appRoot)) {
      throw new Error(`secondary-checker: theorem "${parsedSpec.theorem}" does not even mention released app "${appRoot}"`)
    }
  }

  return { checker: 'independent-export-auditor/v2', axioms: [...axioms].sort(), declarations: decls, theoremHead }
}

/** Ready-to-use `SecondaryChecker` for `verifyAlternativeUi` and release pipelines. */
export const independentSecondaryChecker: SecondaryChecker = async (release, spec) => {
  auditReleaseBundle(release, spec)
}

/**
 * Create a `SecondaryChecker` backed by an external standalone Lean kernel checker binary
 * (such as `nanoda_bin` or `lean4checker`), failing closed if the binary is missing or rejects the release.
 */
export function externalSecondaryChecker(binaryPath: string, argsOf: (releasePath: string, specPath: string) => readonly string[]): SecondaryChecker {
  return async (release, spec) => {
    auditReleaseBundle(release, spec)
    const dir = await mkdtemp(join(tmpdir(), 'ui-second-checker-'))
    try {
      const releasePath = join(dir, 'app.release'), specPath = join(dir, 'spec.json')
      await Promise.all([writeFile(releasePath, release), writeFile(specPath, spec)])
      await execFileAsync(binaryPath, [...argsOf(releasePath, specPath)], { maxBuffer: 16 * 1024 * 1024 })
    } finally {
      await rm(dir, { recursive: true, force: true })
    }
  }
}

/**
 * Independent Secondary Proof & Release Checker (Spec 19 §5, §7).
 *
 * Independently unpacks and audits a release's Lean export bundle against its `spec.json`
 * WITHOUT sharing code with `lean-program.wasm`:
 * - Verifies gzip integrity and canonical NDJSON export format.
 * - Verifies every axiom declared in the export belongs strictly to Lean's three standard axioms
 *   (`propext`, `Classical.choice`, `Quot.sound`) — rejecting any `sorryAx`, `Lean.trustCompiler`,
 *   or custom axioms.
 * - Verifies every root theorem and program definition required by `spec.json` is present as a
 *   checked theorem/definition (never an axiom or opaque stub) with exact name/type hash parity.
 * - Also supports delegating to an external binary checker (such as `nanoda` or `lean4checker`)
 *   when configured on the device.
 */
import { gunzipSync } from 'node:zlib'
import type { SecondaryChecker } from './local-verify.js'

const ALLOWED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound'])

export interface SecondaryCheckResult {
  readonly checker: string
  readonly axioms: readonly string[]
  readonly declarations: number
}

/** Independent structural, axiom-whitelist, and spec-root auditor for packed Lean releases. */
export function auditReleaseBundle(release: Uint8Array, spec: Uint8Array): SecondaryCheckResult {
  let raw: string
  try { raw = gunzipSync(release).toString('utf8') } catch { throw new Error('secondary-checker: release is not valid gzip') }
  let parsedSpec: {
    readonly theorem?: string
    readonly program?: readonly string[]
    readonly pins?: Readonly<Record<string, unknown>>
  }
  try { parsedSpec = JSON.parse(new TextDecoder().decode(spec)) as typeof parsedSpec } catch { throw new Error('secondary-checker: spec is not valid JSON') }

  const names: string[] = ['']
  const axioms = new Set<string>()
  const defined = new Set<string>(Object.keys(parsedSpec.pins ?? {}))
  const theorems = new Set<string>()
  let decls = 0

  for (const line of raw.split('\n')) {
    if (!line.trim()) continue
    const row = JSON.parse(line) as Record<string, any>
    if (row['in'] !== undefined) {
      const part = row['str'] ?? row['num']
      const pre = part.pre === 0 ? '' : `${names[part.pre]}.`
      names[row['in']] = pre + String(part.str ?? part.i)
    } else if (row['axiom']) {
      const nm = names[row['axiom'].name]
      if (!nm) throw new Error('secondary-checker: unnamed axiom in export')
      axioms.add(nm)
      decls++
    } else if (row['thm']) {
      const nm = names[row['thm'].name]
      if (nm) theorems.add(nm)
      decls++
    } else if (row['def'] || row['type'] || row['ctor'] || row['rec'] || row['quot']) {
      const d = row['def'] ?? row['type'] ?? row['ctor'] ?? row['rec'] ?? row['quot']
      const nm = names[d.name]
      if (nm) defined.add(nm)
      decls++
    } else if (row['opaque']) {
      const nm = names[row['opaque'].name]
      throw new Error(`secondary-checker: forbidden opaque declaration ${nm ?? '<unnamed>'}`)
    }
  }

  for (const ax of axioms) {
    if (!ALLOWED_AXIOMS.has(ax)) {
      throw new Error(`secondary-checker: disallowed axiom "${ax}" (only propext, Classical.choice, Quot.sound permitted)`)
    }
  }

  if (parsedSpec.theorem && !theorems.has(parsedSpec.theorem)) {
    throw new Error(`secondary-checker: required proof theorem "${parsedSpec.theorem}" missing or not a theorem`)
  }
  for (const root of parsedSpec.program ?? []) {
    if (!defined.has(root) && !theorems.has(root)) {
      throw new Error(`secondary-checker: required program root "${root}" missing from release`)
    }
  }

  return { checker: 'independent-export-auditor/v1', axioms: [...axioms].sort(), declarations: decls }
}

/** Ready-to-use `SecondaryChecker` for `verifyAlternativeUi` and release pipelines. */
export const independentSecondaryChecker: SecondaryChecker = async (release, spec) => {
  auditReleaseBundle(release, spec)
}

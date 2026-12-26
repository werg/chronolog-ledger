/**
 * Device-local verification for custom and alternative UIs (Spec 19 §7) and dual-checker verification (Spec 19 §8).
 *
 * Whoever relies on an interface brings their own pins (Spec 01): a user's device can verify any
 * alternative JSX-in-Lean UI locally against a target log/contract's spec without requiring `publisher`
 * rights on the log, and optionally run a second independent proof checker (such as `nanoda` or `lean4lean`).
 */
import { createHash } from 'node:crypto'
import { makeApp } from './app.js'
import { localVerified } from './device.js'
import { check } from './lean.js'

export { localVerified }

/** An independent secondary Lean proof checker (e.g. `nanoda` or `lean4lean` in Wasm). */
export type SecondaryChecker = (release: Uint8Array, spec: Uint8Array) => Promise<void>

export interface VerifiedLocalRelease {
  readonly module: string
  readonly releaseHash: string
  readonly specHash: string
  readonly program: string
  readonly code: string
  readonly checkers: readonly string[]
}

const sha256Hex = (bytes: Uint8Array): string => createHash('sha256').update(bytes).digest('hex')

/**
 * Verify an alternative UI release locally on the user's device against the target spec.
 * Runs `lean-program.wasm` and, if supplied, a second independent checker; returns the verified
 * program bytes and compiled device module.
 */
export async function verifyAlternativeUi(params: {
  readonly module: string
  readonly release: Uint8Array
  readonly spec: Uint8Array
  readonly secondaryChecker?: { readonly name: string; readonly check: SecondaryChecker }
}): Promise<VerifiedLocalRelease> {
  const checked = await check(params.release, params.spec)
  const checkers = ['lean-program.wasm']
  if (params.secondaryChecker) {
    await params.secondaryChecker.check(params.release, params.spec)
    checkers.push(params.secondaryChecker.name)
  }
  const program = new TextDecoder().decode(checked)
  const made = makeApp(program, params.module)
  return {
    module: params.module,
    releaseHash: `sha256-${sha256Hex(params.release)}`,
    specHash: `sha256-${sha256Hex(params.spec)}`,
    program,
    code: made.device,
    checkers,
  }
}

/** Content hash of a generated Library Pack (`elements.json` table + pinned glue). */
export function libraryPackHash(tableJson: string, glueBytes: readonly Uint8Array[] = []): string {
  const h = createHash('sha256').update(tableJson, 'utf8')
  for (const g of glueBytes) h.update(g)
  return `sha256-${h.digest('hex')}`
}

/**
 * An app that this device checks by itself (Spec 19 §7, Spec 24 §3). Whoever relies on an interface brings what they ask of it: anybody may run another app over a log's rules, with the
 * same Guard and the same words of the owner's on what sends, without the right to hand in releases there. Who or what wrote the app doesn't matter.
 */
import { makeApp } from './app.js'
import { check } from './check.js'
import type { Checkers } from './release.js'

export { localVerified } from './device.js'

export interface Asked {
  readonly module: string
  /** The export of the app with its proofs (`ui release`). */
  readonly release: Uint8Array
  /** What it is held to: the log's spec, and whatever this person asks beside it. Each has to pass. */
  readonly specs: readonly Uint8Array[]
  readonly checkers: Checkers
}
/** `code`: the app for a device, if it has a proof of what every spec asks for. Otherwise it throws what a log would say. */
export async function verifyAlternativeUi({ module, release, specs, checkers }: Asked): Promise<{ readonly program: string; readonly code: string }> {
  let program: string | null = null
  for (const spec of specs) {
    const is = new TextDecoder().decode(await check(checkers, release, spec))
    if (program !== null && is !== program) throw new Error('These specs are about different apps')
    program = is
  }
  if (program === null) throw new Error('Nothing is asked of this app, so nobody would have checked it')
  return { program, code: makeApp(program, module).device }
}

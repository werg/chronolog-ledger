/**
 * An app that this device checks by itself (Spec 19 §7). Whoever relies on an interface brings what they ask of it: anybody may run another app over a log's rules, with the same Guard
 * and the same words of the owner's on what sends, without the right to hand in releases there.
 */
import { makeApp } from './app.js'
import { check } from './lean.js'

export { localVerified } from './device.js'

/** `code`: the app for a device, if its proof is one of what `spec` asks for. Otherwise it throws what a log would say. */
export async function verifyAlternativeUi({ module, release, spec }: { readonly module: string; readonly release: Uint8Array; readonly spec: Uint8Array }): Promise<{ readonly program: string; readonly code: string }> {
  const program = new TextDecoder().decode(await check(release, spec))
  return { program, code: makeApp(program, module).device }
}

/** `lean-program` (Chronolog's specs/lean/program) on this computer, for whoever makes an app. It is run as a log runs it. */
import { readFile } from 'node:fs/promises'
import { casRef, ContentAddressedStore, evaluateDerivation, MemoryBytesStore, parseCasRef, putBlobDag, putTreeDag, putWasiProcV3Derivation, QuickJsSandbox, readBlobDag } from '@chronolog/peer-session/kernel'
import { putChecker } from './release.js'

export const checker = async (): Promise<Uint8Array> => new Uint8Array(await readFile(new URL('../wasm/lean-program.wasm', import.meta.url)))

/** `exported`: an export of Lean's, compressed (gzip). `spec`: for `check`. */
export async function leanProgram(args: readonly string[], exported: Uint8Array, spec: Uint8Array = new Uint8Array()): Promise<Uint8Array> {
  const cas = new ContentAddressedStore({ store: new MemoryBytesStore() }), sandbox = new QuickJsSandbox()
  try {
    const { ref } = await putTreeDag(cas, { 'export.gz': exported }, 'public'), fn = await putChecker(cas, await checker(), spec)
    const run = await putWasiProcV3Derivation(cas, { fn, inputs: { args: ['lean-program', '--in', '/pkg/in/export.gz', ...args], env: {}, packages: { in: ref } } })
    const { outputRef } = await evaluateDerivation({ drvRefOrHash: run.ref, cas, sandbox })
    const said = JSON.parse(new TextDecoder().decode((await readBlobDag(cas, parseCasRef(outputRef), 'public'))!)) as { exitCode: number; stdout: string; stderr: string; stdoutRef?: string }
    if (said.exitCode !== 0) throw new Error(said.stderr.trim())
    return said.stdoutRef === undefined ? new TextEncoder().encode(said.stdout) : (await readBlobDag(cas, parseCasRef(said.stdoutRef), 'public'))!
  } finally { sandbox.dispose() }
}
/** The program of a release if it passes. What it says otherwise is what a log would say. */
export const check = (exported: Uint8Array, spec: Uint8Array): Promise<Uint8Array> => leanProgram(['check', '/pkg/spec/spec.json'], exported, spec)

import { ContentAddressedStore, MemoryBytesStore, putBlobDag } from '@chronolog/peer-session/kernel'
import { verifyWasiProcessProof, wasiProcessFuel, wasiProcessOutput, type WasiProcessProof } from '@chronolog/peer-session/proofs'
import { fromHex } from '@chronolog-ledger/core'

/** A proof of a program's run as somebody hands it over (Chronolog's docs/WASI_PROCESS_PROOFS.md): the certificate, and the receipt and the open fields that it names, in base64. */
export interface HandedProof { readonly certificate: WasiProcessProof; readonly blobs: Readonly<Record<string, string>> }

/** What a proved run printed, what it took, and by which name anybody can speak of it. */
export interface ProvedRun { readonly stdout: string; readonly fuelUsed: bigint; readonly run: Uint8Array }

/** The name by which a run says which program it was of: Chronolog's for the module's bytes. */
export async function programRef(module: Uint8Array): Promise<Uint8Array> {
  return fromHex((await putBlobDag(new ContentAddressedStore({ store: new MemoryBytesStore() }), module, 'public')).hash)
}

const NOTHING = new Uint8Array()
/**
 * Checks a proof that somebody made elsewhere, with nothing of theirs but that proof, and says what the run came to. It throws if the proof doesn't hold, if it is of another
 * program or for another `place`, if the program could start others or write anything, if it read a file or an account, or if it didn't end well. So all that it was told is its input, its arguments, its environment and the time.
 *
 * **What the proof keeps closed is unknown here,** and whoever made it chose it: the input and whatever else they left closed. So a program whose answer is to be
 * believed prints hashes of all that the answer rests on. `place` is for what the proof is asked for: with the question in it, nobody hands in the answer to another one.
 */
export async function provedRun({ certificate, blobs }: HandedProof, { program, place }: { readonly program: Uint8Array; readonly place: Uint8Array }): Promise<ProvedRun> {
  const cas = new ContentAddressedStore({ store: new MemoryBytesStore() })
  for (const bytes of Object.values(blobs)) await putBlobDag(cas, Uint8Array.from(atob(bytes), c => c.charCodeAt(0)), 'public')
  const { run, open } = await verifyWasiProcessProof(cas, certificate, { place, expect: { program, grants: NOTHING, reads: NOTHING } })
  const { exitCode, stdout } = wasiProcessOutput(open) as { readonly exitCode?: number; readonly stdout?: string }
  if (exitCode !== 0 || stdout === undefined) throw new Error('RUN_FAILED: the program gave no answer')
  return { stdout, fuelUsed: BigInt(wasiProcessFuel(open).used), run: run.run }
}
/** The fields that `provedRun` needs open. The input and the arguments may stay closed. */
export const PROVED_RUN_OPEN = ['program', 'grants', 'outcome', 'stdout', 'stderr', 'effects', 'reads', 'fuel'] as const

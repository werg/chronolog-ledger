import { casRef, ContentAddressedStore, MemoryBytesStore, putBlobDag } from '@chronolog/peer-session/kernel'
import {
  checkWasmNative, installProcessProofVerifier, parseModuleRoots, processProofVerifier, proveWasmNative,
  putWasiProcessProof, runWasiProcessForProof, showWasiProcessRun, slicesHold, verifyHandedWasiProcessProofSync,
  verifyWasiProcessProof, WASM_NATIVE_CHECKER_CAS_REF, WASM_NATIVE_CHECKER_METERED_SHA256,
  WASM_NATIVE_CHECKER_SHA256, wasmNativeAsk, wasiProcessFuel, wasiProcessOutput, wasiProcessProofBundle,
  type HandedRun, type ModuleRoots, type OpenFields, type ProcessProofVerifier, type PutWasiProcessProof,
  type RunField, type VerifiedHandedRun, type VerifyWasiProcessProofOptions, type WasiProcessProof,
  type WasiProcessRun, type WasiProcessVerdict, type WasmNativeProved,
} from '@chronolog/peer-session/proofs'
import {
  encodeBalanceStatement, encodeMapMessageStatement, encodeMessageStatement, encodeSeatStatement, encodeTotalStatement,
  verifyBalanceProof, verifyMapMessageProof, verifyMessageProof, verifySeatProof, verifyTotalProof,
  type BalanceStatementInput, type MapMessageStatementInput, type MessageStatementInput, type SeatStatementInput, type TotalStatementInput, type ZkSeatRuntime,
} from '@chronolog/peer-session/zk-seat'
import { equalBytes, fromHex } from '@chronolog-ledger/core'

export {
  checkWasmNative, installProcessProofVerifier, parseModuleRoots, processProofVerifier, proveWasmNative,
  putWasiProcessProof, runWasiProcessForProof, showWasiProcessRun, slicesHold, verifyHandedWasiProcessProofSync,
  WASM_NATIVE_CHECKER_CAS_REF, WASM_NATIVE_CHECKER_METERED_SHA256, WASM_NATIVE_CHECKER_SHA256,
  wasmNativeAsk, wasiProcessProofBundle,
  encodeBalanceStatement, encodeMapMessageStatement, encodeMessageStatement, encodeSeatStatement, encodeTotalStatement,
  verifyBalanceProof, verifyMapMessageProof, verifyMessageProof, verifySeatProof, verifyTotalProof,
  type BalanceStatementInput, type HandedRun, type MapMessageStatementInput, type MessageStatementInput,
  type ModuleRoots, type OpenFields, type ProcessProofVerifier, type PutWasiProcessProof, type RunField,
  type SeatStatementInput, type TotalStatementInput, type VerifiedHandedRun, type WasiProcessProof,
  type WasiProcessRun, type WasiProcessVerdict, type WasmNativeProved, type ZkSeatRuntime,
}

/** A proof of a program's run as somebody hands it over (Chronolog's docs/WASI_PROCESS_PROOFS.md): the certificate, and the receipt and the open fields that it names, in base64. */
export interface HandedProof { readonly certificate: WasiProcessProof; readonly blobs: Readonly<Record<string, string>> }

/** What a proved run printed, what it took, its opened fields, and by which name anybody can speak of it. */
export interface ProvedRun {
  readonly stdout: string
  readonly stderr: string
  readonly exitCode: number
  readonly fuelUsed: bigint
  readonly run: Uint8Array
  readonly open: OpenFields
}

/** Options for verifying a `wasm-native/v1` process proof (`provedRun`). */
export interface ProvedRunOptions {
  /** Expected public program CAS digest (32 bytes). Only a hidden program listed in `hiddenPrograms` goes without: for any other proof it throws `RUN_NO_PROGRAM`. */
  readonly program?: Uint8Array
  /** Expected 32-byte `place` commitment binding this proof to a specific question / ledger / contract. */
  readonly place: Uint8Array
  /**
   * Additional expected open fields (`grants`, `reads`, `args`, etc.).
   * By default, `grants` and `reads` are required to be empty (`new Uint8Array()`) so the program could neither
   * spawn children nor read external files/accounts; pass explicit overrides when verifying runs that read mounted inputs.
   */
  readonly expect?: OpenFields
  /** Trusted hidden-program identifiers (hex), when `certificate.proof.engine === 'hidden-program'`. */
  readonly hiddenPrograms?: ReadonlySet<string>
  /** Pre-computed module roots for modules exceeding `WASM_NATIVE_MAX_MODULE_BYTES` (1 MiB). */
  readonly moduleRoots?: ModuleRoots
  /** Optional upper bound on metered Wasm instructions (`fuelUsed <= maxFuel`). */
  readonly maxFuel?: bigint
  /** Allow non-zero exit codes instead of throwing `RUN_FAILED` (default `false`). */
  readonly allowNonZeroExit?: boolean
  /** Shared cache of already-verified multi-run batches across calls. */
  readonly verifiedBatches?: Set<string>
  /** Optional verifier fuel meter forwarded to `verifyWasiProcessProof`. */
  readonly fuel?: VerifyWasiProcessProofOptions['fuel']
}

/** One shard of a multi-shard L2 ZK evaluation (`verifyProvedRuns`). */
export interface ProvedShardInput {
  readonly proof: HandedProof
  readonly program?: Uint8Array
  readonly place: Uint8Array
  readonly expect?: OpenFields
  readonly maxFuel?: bigint
}

/** Aggregate result of verifying an ordered list of shard proofs. */
export interface VerifiedShards {
  readonly runs: readonly ProvedRun[]
  readonly totalFuelUsed: bigint
}

/** The name by which a run says which program it was of: Chronolog's for the module's bytes. */
export async function programRef(module: Uint8Array): Promise<Uint8Array> {
  return fromHex((await putBlobDag(new ContentAddressedStore({ store: new MemoryBytesStore() }), module, 'public')).hash)
}

const NOTHING = new Uint8Array()

function decodeBase64(b64: string): Uint8Array {
  const raw = atob(b64), out = new Uint8Array(raw.length)
  for (let i = 0; i < raw.length; i++) out[i] = raw.charCodeAt(i)
  return out
}

function encodeBase64(bytes: Uint8Array): string {
  let out = ''
  for (let i = 0; i < bytes.length; i++) out += String.fromCharCode(bytes[i]!)
  return btoa(out)
}

/** Options for producing a self-contained `wasm-native/v1` `HandedProof` bundle (`proveWasiRun`). */
export interface ProveWasiRunOptions {
  /** WASI Wasm module bytes to execute and prove. */
  readonly module: Uint8Array
  /** 32-byte `place` commitment binding the proof to a specific ledger/contract question. */
  readonly place: Uint8Array
  /** Optional stdin bytes fed to the process (kept private/closed by default). */
  readonly stdin?: Uint8Array
  /** Optional argv arguments (default `[]`). */
  readonly args?: readonly string[]
  /** Deterministic process clock in ms (default `0`). */
  readonly timeMs?: number
  /** Instruction budget for the metered WASI execution. */
  readonly maxFuel: number
  /** Maximum Wasm linear memory in bytes (e.g. `16 * 1024 * 1024`). */
  readonly maxMemoryBytes: number
  /** Optional 32-byte random salt (defaults to fresh `crypto.getRandomValues`). */
  readonly salt?: Uint8Array
  /** Fields opened in the certificate (defaults to `PROVED_RUN_OPEN`). */
  readonly open?: readonly RunField[]
}

/** Output of `proveWasiRun`: the portable `HandedProof` bundle (ready for CAS / `state.zk_verify` / `provedRun`) plus run telemetry. */
export interface ProvedWasiRun {
  readonly bundle: HandedProof
  readonly certificate: WasiProcessProof
  readonly run: Uint8Array
  readonly stdout: string
  readonly stderr: string
  readonly exitCode: number
  readonly fuelUsed: bigint
  readonly proofBytes: number
}

/**
 * Executes a WASI Wasm program in a clean in-memory CAS, generates a real `wasm-native/v1` proof via Chronolog's
 * Wasm-native prover, and packages a self-contained `HandedProof` bundle ready for `provedRun` or on-chain `state.zk_verify`.
 */
export async function proveWasiRun(options: ProveWasiRunOptions): Promise<ProvedWasiRun> {
  const cas = new ContentAddressedStore({ store: new MemoryBytesStore() })
  const programHash = (await putBlobDag(cas, options.module, 'public')).hash
  const salt = options.salt ?? crypto.getRandomValues(new Uint8Array(32))
  const run = await runWasiProcessForProof({
    cas,
    partition: 'public',
    context: {},
    salt,
    place: options.place,
    inputs: {
      args: [...(options.args ?? [])],
      timeMs: options.timeMs ?? 0,
      ...(options.stdin !== undefined ? { stdinBase64: encodeBase64(options.stdin) } : {}),
    },
    descriptor: {
      format: 'chronolog-wasi-process-descriptor/v4',
      profile: 'wasi-proc-v3',
      program: casRef(programHash),
      maxFuel: options.maxFuel,
      maxMemoryBytes: options.maxMemoryBytes,
    },
  })
  const { run: provedId, proof } = await proveWasmNative(wasmNativeAsk(run, options.module))
  if (!equalBytes(provedId, run.stated.run)) throw new Error('WASM_NATIVE_PROVER_MISMATCH: proof run id differs from execution')
  const certificate = await putWasiProcessProof(cas, { proof, run, open: options.open ?? PROVED_RUN_OPEN })
  const bundle = await wasiProcessProofBundle(cas, certificate)
  const out = run.output as { readonly exitCode?: number; readonly stdout?: string; readonly stderr?: string; readonly usage?: { readonly wasmOps?: number } }
  return {
    bundle,
    certificate,
    run: run.stated.run,
    stdout: out.stdout ?? '',
    stderr: out.stderr ?? '',
    exitCode: out.exitCode ?? 0,
    fuelUsed: BigInt(out.usage?.wasmOps ?? 0),
    proofBytes: proof.length,
  }
}

/**
 * Checks a proof that somebody made elsewhere, with nothing of theirs but that proof, and says what the run came to.
 *
 * By default it throws if the proof doesn't hold, if it is of another program or for another `place`, if the program
 * could start others (`grants`) or read files/accounts (`reads`), if it exited non-zero, or if it exceeded `maxFuel`.
 * Pass `expect`, `hiddenPrograms`, `moduleRoots`, or `allowNonZeroExit` to verify expressive runs with mounted VFS
 * inputs, hidden programs, or large modules.
 *
 * **What the proof keeps closed is unknown here,** and whoever made it chose it: the input and whatever else they left closed.
 * So a program whose answer is to be believed prints hashes of all that the answer rests on. `place` is for what the proof is
 * asked for: with the question in it, nobody hands in the answer to another one.
 */
export async function provedRun({ certificate, blobs }: HandedProof, options: ProvedRunOptions): Promise<ProvedRun> {
  // Else a proof of any program at all would do
  if (certificate.proof.engine !== 'hidden-program' && (options.expect?.program ?? options.program) === undefined) throw new TypeError('RUN_NO_PROGRAM: say of which program the proof has to be')
  const cas = new ContentAddressedStore({ store: new MemoryBytesStore() })
  for (const bytes of Object.values(blobs)) await putBlobDag(cas, decodeBase64(bytes), 'public')
  const expect: OpenFields = {
    grants: NOTHING,
    reads: NOTHING,
    // A run that went by other proofs says so here, and nobody checks those: a log refuses one that does
    given: NOTHING,
    ...(options.program !== undefined ? { program: options.program } : {}),
    ...options.expect,
  }
  const { run, open } = await verifyWasiProcessProof(cas, certificate, {
    place: options.place,
    expect,
    ...(options.hiddenPrograms !== undefined ? { hiddenPrograms: options.hiddenPrograms } : {}),
    ...(options.moduleRoots !== undefined ? { moduleRoots: options.moduleRoots } : {}),
    ...(options.verifiedBatches !== undefined ? { verifiedBatches: options.verifiedBatches } : {}),
    ...(options.fuel !== undefined ? { fuel: options.fuel } : {}),
  })
  const { exitCode, stdout, stderr } = wasiProcessOutput(open) as { readonly exitCode?: number; readonly stdout?: string; readonly stderr?: string }
  if (exitCode === undefined || stdout === undefined || (!options.allowNonZeroExit && exitCode !== 0)) {
    throw new Error('RUN_FAILED: the program gave no answer')
  }
  const fuelUsed = BigInt(wasiProcessFuel(open).used)
  if (options.maxFuel !== undefined && fuelUsed > options.maxFuel) {
    throw new RangeError(`RUN_FUEL_EXCEEDED: ${fuelUsed} > ${options.maxFuel}`)
  }
  return { stdout, stderr: stderr ?? '', exitCode, fuelUsed, run: run.run, open }
}

/**
 * Verifies an ordered set of L2 ZK shard proofs (e.g. parallel evaluation shards, Spec 25 §5),
 * sharing one `verifiedBatches` cache so a single folded batch proof covering multiple shards is verified once,
 * and enforcing an optional aggregate `maxTotalFuel` budget across all shards.
 */
export async function verifyProvedRuns(
  shards: readonly ProvedShardInput[],
  options: Omit<ProvedRunOptions, 'place' | 'expect' | 'maxFuel'> & { readonly maxTotalFuel?: bigint } = {},
): Promise<VerifiedShards> {
  if (shards.length === 0) throw new RangeError('SHARDS_EMPTY: at least one shard proof is required')
  const verifiedBatches = options.verifiedBatches ?? new Set<string>()
  const runs: ProvedRun[] = []
  let totalFuelUsed = 0n
  for (const shard of shards) {
    const run = await provedRun(shard.proof, {
      ...options,
      verifiedBatches,
      program: shard.program ?? options.program,
      place: shard.place,
      ...(shard.expect !== undefined ? { expect: shard.expect } : {}),
      ...(shard.maxFuel !== undefined ? { maxFuel: shard.maxFuel } : {}),
    })
    totalFuelUsed += run.fuelUsed
    if (options.maxTotalFuel !== undefined && totalFuelUsed > options.maxTotalFuel) {
      throw new RangeError(`RUN_TOTAL_FUEL_EXCEEDED: ${totalFuelUsed} > ${options.maxTotalFuel}`)
    }
    runs.push(run)
  }
  return { runs, totalFuelUsed }
}

/** The fields that `provedRun` needs open. The input and the arguments may stay closed. */
export const PROVED_RUN_OPEN = ['program', 'grants', 'outcome', 'stdout', 'stderr', 'effects', 'reads', 'fuel', 'given'] as const

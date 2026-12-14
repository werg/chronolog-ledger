import { execFileSync } from 'node:child_process'
import { existsSync, lstatSync, mkdirSync, readdirSync, readFileSync, readlinkSync, renameSync, rmSync, symlinkSync, writeFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { tsImport } from 'tsx/esm/api'
import { describe, expect, it } from 'vitest'
import {
  concatBytes, sha256, txId, uint32be, utf8, verifyMLDSA65Sync, type SignatureVerifier,
} from '@chronolog-ledger/core'
import { escrow_v1 } from '@chronolog-ledger/ledger-program'
import { materializeOutputs, predicateContext, readObject } from '@chronolog-ledger/ledger-program'
import { assertFloatFreeWasm, encodeCrlRequest } from '@chronolog-ledger/runtime'
import { batchContext, makeAgreement, makeFund, makeGenesis } from './ledger-fixtures.js'

/**
 * Bit-for-bit parity with Chronolog main at a pinned revision.
 *
 * The sources come from the git objects of that revision, not from the checkout's working tree,
 * which other work moves and edits. They are extracted once into node_modules/.cache, with the
 * checkout's installed dependencies linked in; the lockfile must be the pinned one. A missing
 * repository or revision fails these tests; they never skip.
 */
const CHRONOLOG_REPO = process.env.CHRONOLOG_MAIN_DIR ?? '/home/werg/chronolog-worktrees/batch2'
const PINNED_REVISION = 'a20f857a8d4112d5434aea0b3ea20cec9175096d'
/** Chronolog tier-r-replay: the finality certificate, not on main yet. */
const CERTIFICATE_REVISION = '542bbc31cd0b50f223dc81f827da4ea016567015'
const git = (...args: string[]) => execFileSync('git', ['-C', CHRONOLOG_REPO, ...args], { encoding: 'utf8' }).trim()
const CHRONOLOG_MAIN = join(fileURLToPath(new URL('../node_modules/.cache/', import.meta.url)), 'chronolog-' + PINNED_REVISION) + '/'

/** Extract `packages/` at the pinned revision and recreate each package's dependency links. */
function materializePinned(): void {
  if (existsSync(CHRONOLOG_MAIN + '.complete')) return
  git('cat-file', '-e', PINNED_REVISION + '^{commit}')
  if (git('diff', '--name-only', PINNED_REVISION, '--', 'pnpm-lock.yaml') !== '')
    throw new Error('the checkout\'s lockfile differs from the pinned revision; its node_modules cannot stand in')
  const staging = CHRONOLOG_MAIN.slice(0, -1) + '.staging'
  rmSync(staging, { recursive: true, force: true })
  mkdirSync(staging, { recursive: true })
  execFileSync('sh', ['-c', 'git -C "$0" archive "$1" packages | tar -x -C "$2"', CHRONOLOG_REPO, PINNED_REVISION, staging])
  symlinkSync(join(CHRONOLOG_REPO, 'node_modules'), join(staging, 'node_modules'))
  for (const pkg of readdirSync(join(CHRONOLOG_REPO, 'packages'))) {
    const modules = join(CHRONOLOG_REPO, 'packages', pkg, 'node_modules')
    if (!existsSync(join(staging, 'packages', pkg)) || !existsSync(modules)) continue
    const walk = (dir: string, depth: number) => {
      for (const entry of readdirSync(join(modules, dir))) {
        const rel = join(dir, entry), from = join(modules, rel), to = join(staging, 'packages', pkg, 'node_modules', rel)
        if (lstatSync(from).isSymbolicLink()) {
          mkdirSync(dirname(to), { recursive: true })
          symlinkSync(readlinkSync(from), to)   // relative targets: workspace siblings resolve inside the extract
        } else if (depth === 0 && entry.startsWith('@')) walk(rel, 1)
      }
    }
    walk('', 0)
  }
  writeFileSync(join(staging, '.complete'), PINNED_REVISION + '\n')
  rmSync(CHRONOLOG_MAIN, { recursive: true, force: true })
  renameSync(staging, CHRONOLOG_MAIN)
}
materializePinned()
const upstream = (source: string) => tsImport('file://' + CHRONOLOG_MAIN + 'packages/' + source, import.meta.url)

const wasmBytes = new Uint8Array(readFileSync(new URL(
  '../crates/crl-interpreter/target/wasm32-unknown-unknown/release/crl_interpreter.wasm', import.meta.url)))

/** Deterministic test bytes: SHA-256 of a label and counter. */
const bytesAt = (label: string, i: number) => sha256(concatBytes(utf8(label), uint32be(i)))

interface Signer { publicKey: Uint8Array; signingSeed: Uint8Array }
async function chronolog() {
  const [anchors, primitives] = await Promise.all([
    upstream('peer-session/src/log-anchors.ts'),
    upstream('protocol/src/primitives.ts'),
  ])
  const signer = (i: number): Signer => {
    const signingSeed = bytesAt('signer', i)
    return { signingSeed, publicKey: primitives.mldsa65PublicKeyFromSeedSync(signingSeed) }
  }
  const upstreamVerify: SignatureVerifier = (pk, msg, sig) => primitives.verifyMLDSA65Sync(pk, msg, sig)
  return { anchors, primitives, signer, upstreamVerify }
}

describe('Chronolog main parity (a20f857a)', () => {
  it('reads the pinned revision from git objects', () => {
    const extracted = readFileSync(CHRONOLOG_MAIN + 'packages/peer-session/src/log-anchors.ts')
    expect(extracted).toEqual(Buffer.from(execFileSync('git', ['-C', CHRONOLOG_REPO, 'show',
      PINNED_REVISION + ':packages/peer-session/src/log-anchors.ts'])))
  })

  it('keeps byte-identical copies of @chronolog/canonical, kernel CBOR and @chronolog/prolly until the tarball exports them', () => {
    // Temporary: delete packages/core/src/chronolog-{canonical,kernel,prolly} when the vendored tarball exports them.
    const copies: Record<string, readonly string[]> = {
      'chronolog-canonical': ['cbor', 'bytes', 'errors', 'perf', 'json-limits', 'hash', 'sync-hash', 'schema', 'strings', 'index'].map(f => `canonical/src/${f}`),
      'chronolog-kernel': ['kernel/src/cbor-helper'],
      'chronolog-prolly': ['chunker', 'tree', 'sync', 'proof', 'memory-tree', 'index'].map(f => `prolly/src/${f}`),
    }
    for (const [dir, files] of Object.entries(copies)) for (const file of files) {
      const local = readFileSync(new URL(`../packages/core/src/${dir}/${file.split('/').at(-1)}.ts`, import.meta.url), 'utf8')
      expect(local, file).toBe(git('show', `${PINNED_REVISION}:packages/${file}.ts`) + '\n')
    }
    const pinned = JSON.parse(git('show', `${PINNED_REVISION}:packages/canonical/package.json`))
    const core = JSON.parse(readFileSync(new URL('../packages/core/package.json', import.meta.url), 'utf8'))
    expect(core.dependencies['@noble/hashes']).toBe(pinned.dependencies['@noble/hashes'])
  })

  it('keeps the finality certificate codec byte-identical to Chronolog 542bbc31 until main exports it', () => {
    // Lines 31-237 of the upstream module: constants, types, codec, decided sets and held facts.
    const upstream = git('show', `${CERTIFICATE_REVISION}:packages/peer-session/src/finality-certificate.ts`).split('\n')
    expect(upstream[30]).toMatch(/^export const FINALITY_CERTIFICATE_FORMAT /)
    expect(upstream[237]).toMatch(/^\/\/ ── The reference decision/)
    const local = readFileSync(new URL('../packages/core/src/chronolog-finality/finality-certificate.ts', import.meta.url), 'utf8')
    const from = local.indexOf('export const FINALITY_CERTIFICATE_FORMAT ')
    expect(local.slice(from)).toBe(upstream.slice(30, 237).join('\n') + '\n')
  })

  it('verifies ML-DSA-65 with the vendored package built from the pinned revision', () => {
    const vendored = new URL('../packages/core/node_modules/@chronolog/peer-session/', import.meta.url)
    const provenance = JSON.parse(readFileSync(new URL('provenance.json', vendored), 'utf8'))
    expect(provenance).toMatchObject({ source: PINNED_REVISION, dirty: false })
    expect(sha256(readFileSync(new URL('wasm/mldsa65.wasm', vendored))))
      .toEqual(sha256(readFileSync(CHRONOLOG_MAIN + 'packages/protocol/wasm/mldsa65.wasm')))
  })

  it('agrees with Chronolog\'s ML-DSA-65 source module on valid, altered and misdirected signatures', async () => {
    const { primitives, signer } = await chronolog()
    const check = (pk: Uint8Array, msg: Uint8Array, sig: Uint8Array) => {
      const expected: boolean = primitives.verifyMLDSA65Sync(pk, msg, sig)
      expect(verifyMLDSA65Sync(pk, msg, sig)).toBe(expected)
      return expected
    }
    for (let k = 0; k < 3; k++) {
      const key = signer(10 + k), wrong = signer(20 + k)
      for (const length of [0, 1, 32, 1000]) {
        const msg = Uint8Array.from({ length }, (_, i) => bytesAt('msg', k * 1000 + i)[0]!)
        const sig: Uint8Array = primitives.signMLDSA65Sync(key.signingSeed, msg)
        expect(check(key.publicKey, msg, sig)).toBe(true)
        expect(check(wrong.publicKey, msg, sig)).toBe(false)
        expect(check(key.publicKey, concatBytes(msg, Uint8Array.of(0)), sig)).toBe(false)
        for (const at of [0, 47, 48, 700, 2000, 3247, 3248, 3300, 3308]) {
          const altered = new Uint8Array(sig)
          altered[at] = altered[at]! ^ 0x10
          check(key.publicKey, msg, altered)
        }
      }
    }
  })

  it('keeps the interpreter\'s results under Chronolog\'s instrumentation, which adds float scratch locals', async () => {
    const { instrumentWasmModule, WASM_FUEL_GLOBAL_EXPORT } = await upstream('materializer/src/wasm-instrumentation.ts')
    const instrumented = instrumentWasmModule(wasmBytes, { memoryMaxBytes: 64 * 1024 * 1024 })
    // DIVERGENCE (CR-6 not on main): main declares an unused f32 and f64 scratch local in every
    // function for NaN canonicalization. No float instruction is added, but the ledger's gate
    // refuses float locals, so a ledger replica must run the pinned uninstrumented module.
    assertFloatFreeWasm(wasmBytes)
    expect(() => assertFloatFreeWasm(instrumented.bytes)).toThrow(/float_forbidden/)
    expect(WebAssembly.Module.imports(new WebAssembly.Module(instrumented.bytes))).toEqual([])

    const agreement = makeAgreement()
    const ctx = batchContext({ agreements: [agreement] })
    const init = makeFund(agreement), b = init.body, r = b.redeemersByTarget[0]!
    const state = makeGenesis(agreement)
    const view = predicateContext(b, ctx, txId(b), b.consumedInputs.map(x => readObject(state, x, true)),
      materializeOutputs(b), [], [], r.target, escrow_v1, r.redeemer, true)
    const request = encodeCrlRequest(escrow_v1, view, r.redeemer, r.fuelLimit)

    const run = (bytes: Uint8Array<ArrayBuffer>, fuel?: bigint) => {
      const exports = new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports as Record<string, unknown> & {
        memory: WebAssembly.Memory; alloc(n: number): number; reset(): void; eval_crl(p: number, n: number): bigint
      }
      if (fuel !== undefined) (exports[WASM_FUEL_GLOBAL_EXPORT] as WebAssembly.Global).value = fuel
      exports.reset()
      const ptr = exports.alloc(request.length)
      new Uint8Array(exports.memory.buffer, ptr, request.length).set(request)
      const out = BigInt.asUintN(64, exports.eval_crl(ptr, request.length))
      return new Uint8Array(exports.memory.buffer, Number(out >> 32n), Number(out & 0xffffffffn)).slice()
    }
    const plain = run(wasmBytes)
    expect(run(instrumented.bytes, 1n << 40n)).toEqual(plain)
    expect(() => run(instrumented.bytes, 10n)).toThrow()
  })

  it('accepts float modules upstream, so the ledger keeps its own float gate (CR-6 not on main)', async () => {
    const { instrumentWasmModule } = await upstream('materializer/src/wasm-instrumentation.ts')
    // One function: (f64.const 0) drop.
    const header = [0, 97, 115, 109, 1, 0, 0, 0]
    const floatOp = Uint8Array.of(...header, 1, 4, 1, 96, 0, 0, 3, 2, 1, 0, 5, 4, 1, 1, 1, 1,
      10, 14, 1, 12, 0, 0x44, 0, 0, 0, 0, 0, 0, 0, 0, 0x1a, 0x0b)
    expect(WebAssembly.validate(floatOp)).toBe(true)
    expect(() => instrumentWasmModule(floatOp, { memoryMaxBytes: 65536 })).not.toThrow()
    expect(() => assertFloatFreeWasm(floatOp)).toThrow(/float_forbidden/)
  })
})

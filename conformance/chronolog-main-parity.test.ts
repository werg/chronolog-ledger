import { execFileSync } from 'node:child_process'
import { existsSync, lstatSync, mkdirSync, readdirSync, readFileSync, readlinkSync, renameSync, rmSync, symlinkSync, writeFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { tsImport } from 'tsx/esm/api'
import { describe, expect, it } from 'vitest'
import {
  anchorStatementHash, anchorStatementProblem, concatBytes, sha256, toHex, txId, uint32be, utf8,
  verifyAnchorChain, verifyAnchorStatement, verifyMLDSA65Sync, type AnchorStatement, type AnchorStatementBody,
  committeeAnchorPolicy, decideFinalPrefix, notaryAnchorPolicy, ownersAnchorPolicy, type AnchorPolicy,
  type SignatureVerifier,
} from '@chronolog-ledger/core'
import {
  escrow_v1, materializeOutputs, orderAuthoredFacts, predicateContext, type BatchContext,
} from '@chronolog-ledger/crl-ref'
import { assertFloatFreeWasm, encodeCrlRequest } from '@chronolog-ledger/runtime'
import { fixed, makeAgreement, makeAuthority, makeFoldConfig, makeFund, makeGenesis } from './ledger-fixtures.js'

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
  const [anchors, entries, primitives] = await Promise.all([
    upstream('peer-session/src/log-anchors.ts'), upstream('peer-session/src/log-entries.ts'),
    upstream('protocol/src/primitives.ts'),
  ])
  const signer = (i: number): Signer => {
    const signingSeed = bytesAt('signer', i)
    return { signingSeed, publicKey: primitives.mldsa65PublicKeyFromSeedSync(signingSeed) }
  }
  const upstreamVerify: SignatureVerifier = (pk, msg, sig) => primitives.verifyMLDSA65Sync(pk, msg, sig)
  return { anchors, entries, primitives, signer, upstreamVerify }
}

describe('Chronolog main parity (a20f857a)', () => {
  it('reads the pinned revision from git objects', () => {
    const extracted = readFileSync(CHRONOLOG_MAIN + 'packages/peer-session/src/log-anchors.ts')
    expect(extracted).toEqual(Buffer.from(execFileSync('git', ['-C', CHRONOLOG_REPO, 'show',
      PINNED_REVISION + ':packages/peer-session/src/log-anchors.ts'])))
  })

  it('orders authored facts exactly as compareAuthored: author time, then fact id', async () => {
    const { entries } = await chronolog()
    // Few distinct times force many ties; principals are drawn independently of fact ids.
    const facts = Array.from({ length: 300 }, (_, i) => ({
      factId: bytesAt('fact', i), principalId: bytesAt('author', i % 7), effectiveTimeMs: BigInt(bytesAt('time', i)[0]! % 5),
    }))
    const ours = orderAuthoredFacts(facts).map(f => toHex(f.factId))
    const theirs = facts.map(f => ({ t: Number(f.effectiveTimeMs), id: toHex(f.factId) }))
      .sort(entries.compareAuthored).map((r: { id: string }) => r.id)
    expect(ours).toEqual(theirs)
  })

  it('computes anchor preimages and hashes and verifies anchors exactly as log-anchors.ts', async () => {
    const { anchors, signer, upstreamVerify } = await chronolog()
    const key = signer(1), other = signer(2)
    const logId = toHex(bytesAt('log', 0)), id = (i: number) => toHex(bytesAt('entry', i))
    const bodies: Omit<AnchorStatementBody, 'signer'>[] = [
      { logId, domain: 'escrow', seq: 0, prev: null, atMs: 0, covers: [] },
      { logId, domain: 'escrow', seq: 0, prev: null, atMs: 1_734_000_000_000, covers: [[id(1), 5], [id(2), null], [id(3), 2 ** 40]] },
      { logId, domain: 'dömain ✓', seq: 7, prev: id(9), atMs: 1e15 - 1, covers: Array.from({ length: 40 }, (_, i) => [id(i + 10), i]) },
    ]
    for (const body of bodies) {
      const s: AnchorStatement = anchors.signAnchorStatement(key, body)
      expect(anchorStatementHash(s)).toBe(anchors.anchorStatementHash(s))
      expect(verifyAnchorStatement(s, verifyMLDSA65Sync)).toBe(true)
      expect(verifyAnchorStatement(s, upstreamVerify)).toBe(true)
      expect(anchors.verifyAnchorStatement(s)).toBe(true)
      const flipped = new Uint8Array(s.signature)
      flipped[100] = flipped[100]! ^ 1
      const tampered: AnchorStatement[] = [
        { ...s, seq: s.seq + 1, prev: s.prev ?? id(0) }, { ...s, atMs: s.atMs + 1 }, { ...s, domain: s.domain + '.' },
        { ...s, logId: id(99) }, { ...s, signer: toHex(other.publicKey) }, { ...s, signature: flipped },
        ...(s.covers.length ? [{ ...s, covers: [[s.covers[0]![0], (s.covers[0]![1] ?? 0) + 1] as const, ...s.covers.slice(1)] }] : []),
      ]
      for (const t of tampered) {
        expect(anchors.verifyAnchorStatement(t)).toBe(false)
        expect(verifyAnchorStatement(t, verifyMLDSA65Sync)).toBe(false)
        expect(anchorStatementHash(t)).toBe(anchors.anchorStatementHash(t))
      }
    }
    // Malformed fields are named the same way.
    const s: AnchorStatement = anchors.signAnchorStatement(key, bodies[1]!)
    const malformed: AnchorStatement[] = [
      { ...s, v: 2 as 1 }, { ...s, logId: logId.toUpperCase() }, { ...s, domain: '' }, { ...s, domain: 'x'.repeat(257) },
      { ...s, signer: s.signer.slice(2) }, { ...s, seq: -1 }, { ...s, prev: id(0) }, { ...s, seq: 1, prev: null },
      { ...s, atMs: 1e15 }, { ...s, atMs: 1.5 }, { ...s, covers: [...s.covers].reverse() },
      { ...s, covers: [[id(1), -1]] }, { ...s, covers: [[id(1), 1], [id(1), 2]] }, { ...s, signature: [] as unknown as Uint8Array },
    ]
    for (const m of malformed) {
      expect(anchorStatementProblem(m)).not.toBeNull()
      expect(anchorStatementProblem(m)).toBe(anchors.anchorStatementProblem(m))
    }
  })

  it('accepts a signer chain that Chronolog builds and refuses a broken or reordered one', async () => {
    const { anchors, signer } = await chronolog()
    const key = signer(3), logId = toHex(bytesAt('log', 1))
    const chain: AnchorStatement[] = []
    for (let seq = 0; seq < 4; seq++) {
      chain.push(anchors.signAnchorStatement(key, { logId, domain: 'escrow', seq, atMs: 1000 + seq * 60_000,
        prev: seq ? anchors.anchorStatementHash(chain[seq - 1]) : null, covers: [[toHex(bytesAt('entry', seq)), seq]] }))
    }
    const book = new anchors.AnchorBook(logId, 'escrow')
    for (const s of chain) expect(book.add(s)).toBe('added')
    const ok = verifyAnchorChain(chain, verifyMLDSA65Sync)
    expect(ok).toEqual({ ok: true, hashes: chain.map(s => anchors.anchorStatementHash(s)) })
    expect(verifyAnchorChain([chain[0]!, chain[2]!], verifyMLDSA65Sync)).toEqual({ ok: false, code: 'anchor:gap', seq: 1 })
    const relinked = anchors.signAnchorStatement(key, { logId, domain: 'escrow', seq: 1, atMs: 61_000,
      prev: anchors.anchorStatementHash(chain[1]), covers: [] })
    expect(verifyAnchorChain([chain[0]!, relinked], verifyMLDSA65Sync)).toEqual({ ok: false, code: 'anchor:broken_link', seq: 1 })
    // A second statement at seq 1 is an equivocation in Chronolog's book.
    expect(book.add(relinked)).toBe('equivocation')
    const backwards = anchors.signAnchorStatement(key, { logId, domain: 'escrow', seq: 1, atMs: 999,
      prev: anchors.anchorStatementHash(chain[0]), covers: [] })
    expect(verifyAnchorChain([chain[0]!, backwards], verifyMLDSA65Sync)).toEqual({ ok: false, code: 'anchor:broken_link', seq: 1 })
    const foreign = anchors.signAnchorStatement(signer(4), { logId, domain: 'escrow', seq: 1, atMs: 61_000,
      prev: anchors.anchorStatementHash(chain[0]), covers: [] })
    expect(verifyAnchorChain([chain[0]!, foreign], verifyMLDSA65Sync)).toEqual({ ok: false, code: 'anchor:foreign', seq: 1 })
  })

  it('decides facts and the final cut exactly as decideDomain for notary, owners and committee policies', async () => {
    const { anchors, signer } = await chronolog()
    const logId = toHex(bytesAt('log', 2)), domain = 'escrow', slackMs = 1000
    const keys = Array.from({ length: 5 }, (_, i) => signer(30 + i))
    const hex = keys.map(k => toHex(k.publicKey))
    let draws = 0
    const rand = (n: number) => { const b = bytesAt('draw', draws++); return ((b[0]! << 8) | b[1]!) % n }
    const policies: [AnchorPolicy, unknown][] = [
      [notaryAnchorPolicy(hex[0]!, slackMs), anchors.notaryPolicy(hex[0]!, { slackMs })],
      [ownersAnchorPolicy(hex.slice(0, 2), 'majority', slackMs), anchors.committeePolicy(hex.slice(0, 2), 'majority', { slackMs })],
      [ownersAnchorPolicy(hex.slice(0, 3), 'all', slackMs), anchors.committeePolicy(hex.slice(0, 3), 'all', { slackMs })],
      [committeeAnchorPolicy(hex.slice(0, 4), 3n, slackMs), anchors.committeePolicy(hex.slice(0, 4), 3, { slackMs })],
      [committeeAnchorPolicy(hex, 'any', slackMs), anchors.committeePolicy(hex, 'any', { slackMs })],
    ]
    let decided = 0, refused = 0, cuts = 0
    for (let trial = 0; trial < 30; trial++) {
      const [ledgerPolicy, mainPolicy] = policies[trial % policies.length]!
      const facts = Array.from({ length: 6 }, (_, i) => ({ id: toHex(bytesAt('fact', trial * 100 + i)), authorTime: 1000 * (1 + rand(5)) }))
      const unheld = toHex(bytesAt('unheld', trial))
      const chains: AnchorStatement[][] = []
      const book = new anchors.AnchorBook(logId, domain)
      for (const [k, key] of keys.entries()) {
        if (!ledgerPolicy.signers.some(x => x.key === hex[k]) || rand(5) === 0) continue
        const chain: AnchorStatement[] = []
        let atMs = 500 + rand(1500)
        const statements = 2 + rand(4)
        const seen = new Set<string>()
        for (let seq = 0; seq < statements; seq++) {
          const covers: [string, number | null][] = []
          for (const f of facts) if (!seen.has(f.id) && rand(4) === 0) {
            seen.add(f.id)
            covers.push([f.id, rand(8) === 0 ? null : rand(10) === 0 ? f.authorTime + 1 : f.authorTime])
          }
          if (trial % 7 === 3 && seq === 0 && k === 0) covers.push([unheld, 2500])
          covers.sort((a, b) => (a[0] < b[0] ? -1 : 1))
          chain.push(anchors.signAnchorStatement(key, { logId, domain, seq, atMs,
            prev: seq ? anchors.anchorStatementHash(chain[seq - 1]) : null, covers }))
          atMs += rand(2500)
        }
        for (const st of chain) expect(book.add(st)).toBe('added')
        chains.push(chain)
      }
      const ours = decideFinalPrefix({ logId, domain, policy: ledgerPolicy, chains, facts, verify: verifyMLDSA65Sync })
      if (!ours.ok) throw new Error(ours.code)
      const signers = ledgerPolicy.signers.map(x => x.key)
      const theirs = anchors.decideDomain({ book, policy: anchors.resolveSettlement(mainPolicy), signersKnownThrough: Infinity,
        facts: facts.map(f => ({ id: f.id, aliases: [f.id], t: f.authorTime })), segments: [{ from: -Infinity, signers }] })
      expect(ours.value.finalThroughMs).toBe(theirs.finalThroughMs)
      expect(new Map(ours.value.decisions)).toEqual(new Map(theirs.decisions))
      decided += [...theirs.decisions.values()].filter(d => d !== 'undecided').length
      refused += [...theirs.decisions.values()].filter(d => d === 'refused').length
      if (theirs.finalThroughMs !== null) cuts++
    }
    // The random cases exercise acceptance, refusal and both final and empty cuts.
    expect(decided).toBeGreaterThan(20)
    expect(refused).toBeGreaterThan(3)
    expect(cuts).toBeGreaterThan(5)
    expect(cuts).toBeLessThan(30)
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

    const agreement = makeAgreement(), authority = makeAuthority()
    const ctx: BatchContext = {
      ...makeFoldConfig([authority]), authority, authorityCut: authority, height: 1n, batchIndex: 0,
      factId: fixed(16), effectiveTimeMs: 200n, remainingStatementFuel: 120000n,
      orderingMode: 'settled-sequence', agreements: [agreement],
    }
    const init = makeFund(agreement), b = init.body, r = b.redeemersByTarget[0]!
    const state = makeGenesis(agreement)
    const view = predicateContext(b, ctx, txId(b), b.consumedInputs.map(x => state.read(x, true)),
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

import { execFileSync } from 'node:child_process'
import { homedir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { beforeAll, describe, expect, it } from 'vitest'
import { asRecord, decodeLedgerCbor, encodeLedgerCbor, fromHex, record, toCbor, toHex, U64_MAX } from '@chronolog-ledger/core'
import { evalProgram, staticMaxSteps, type Expr, type Program } from '@chronolog-ledger/crl-ref'
import { escrow } from '@chronolog-ledger/kit'
import { decodeCrlResponse, encodeCrlRequest } from '@chronolog-ledger/ledger-program'
import { CRL_INTERPRETER_SHA256, CrlWasmInterpreter } from '@chronolog-ledger/runtime'
import { binary, escrowLedger, invocations, leanAnswers, nodeInvokeJson, type EncodedCase } from './interpreter-fixture.js'
import { native as rules } from './rust-oracle.js'

/**
 * `crates/crl-interpreter/core` built for this machine answers every request byte for byte as the pinned wasm
 * module built from the same source, and as the reference evaluator decides it.
 *
 * `CRL_NATIVE_BIN` runs another build in its place: any program that reads one hex request per line
 * and writes one hex response per line, such as crl-core compiled by Rattle (docs/RATTLE.md).
 */
const crate = fileURLToPath(new URL('../crates/crl-interpreter/', import.meta.url))
let bin = process.env.CRL_NATIVE_BIN
beforeAll(() => {
  if (bin) return
  execFileSync('cargo', ['build', '--quiet', '--locked', '--release', '-p', 'crl-core', '--example', 'answer'],
    { cwd: crate, env: { ...process.env, PATH: join(homedir(), '.cargo/bin') + ':' + process.env.PATH } })
  bin = crate + 'target/release/examples/answer'
}, 60_000)
const native = (requests: readonly Uint8Array[]) =>
  execFileSync(bin!, { input: requests.map(r => toHex(r) + '\n').join(''), encoding: 'utf8', maxBuffer: 64 << 20 }).trimEnd().split('\n')

const world = escrowLedger(), { view, redeemer } = invocations(world.ledger, world.lock)[0]!
const withBody = (body: Expr): Program => ({ version: 1, datumTy: escrow.datumTy, redeemerTy: escrow.redeemerTy, body })

describe('crl-core natively', () => {
  it('is compared with the pinned wasm build', () => { new CrlWasmInterpreter(binary, CRL_INTERPRETER_SHA256) })

  it('decides escrow and constant programs at every kind of fuel limit as the wasm module and the reference do', () => {
    const programs = [escrow, withBody({ tag: 'accept' }), withBody({ tag: 'reject', code: 0xffff_ffff })]
    const full = evalProgram(escrow, view, redeemer, U64_MAX).fuelUsed
    const limits = [0n, 1n, full / 2n, full - 1n, full, BigInt(staticMaxSteps(escrow)), U64_MAX]
    const cases = programs.flatMap(program => limits.map(limit => ({ program, limit })))
    const requests = cases.map(c => encodeCrlRequest(c.program, view, redeemer, c.limit))
    const answers = native(requests)
    expect(answers).toHaveLength(cases.length)
    cases.forEach((c, i) => {
      expect(answers[i], 'wasm ' + i).toBe(nodeInvokeJson('', 'eval_crl_json', toHex(requests[i]!)))
      expect(decodeCrlResponse(fromHex(answers[i]!), c.limit), 'reference ' + i).toEqual(evalProgram(c.program, view, redeemer, c.limit))
    })
  })

  it('refuses a number in a program past 2^32 - 1, though this machine could hold it', () => {
    // The encoder refuses such a program, so the largest one is made larger by hand
    const good = toHex(encodeCrlRequest(withBody({ tag: 'reject', code: 0xffff_ffff }), view, redeemer, U64_MAX)), largest = '1affffffff'
    expect(good.split(largest)).toHaveLength(2)
    for (const more of ['1b0000000100000000', '1bffffffffffffffff']) {
      const request = fromHex(good.replace(largest, more)), [answer] = native([request])
      expect(answer).toBe(nodeInvokeJson('', 'eval_crl_json', toHex(request)))
      expect(decodeCrlResponse(fromHex(answer!), U64_MAX)).toMatchObject({ ok: false })
    }
  })

  it('refuses malformed requests alike: truncated, extended, bit-flipped and of the wrong shape', () => {
    const good = encodeCrlRequest(escrow, view, redeemer, U64_MAX)
    const requests = [new Uint8Array([0xa0]), new Uint8Array([0xff]), encodeLedgerCbor(record({})), good.slice(0, -1), Uint8Array.from([...good, 0])]
    // A flip anywhere: some are refused by the codec, some by the checker, some change the decision
    for (let i = 0; i < 200; i++) {
      const at = Math.floor(i * good.length / 200), flipped = new Uint8Array(good)
      flipped[at] = flipped[at]! ^ (1 << (i % 8))
      requests.push(flipped)
    }
    const answers = native(requests)
    requests.forEach((q, i) => expect(answers[i], 'request ' + i).toBe(nodeInvokeJson('', 'eval_crl_json', toHex(q))))
    expect(new Set(answers).size).toBeGreaterThan(2)
  })
  // Random types and bodies, numbers at their edges, and sound requests with one thing changed
  // (`crates/ledger/oracle/src/programs.rs`). `CRL_SEEDS=1000000:50000` starts at another number and makes more.
  it('decides programs nobody would write as the wasm module and Lean do, to the last step', async () => {
    const [first, count] = (process.env.CRL_SEEDS ?? '1:4000').split(':').map(Number) as [number, number]
    const base = encodeCrlRequest(escrow, view, redeemer, U64_MAX)
    const requests = rules('crl-request', Array.from({ length: count }, (_, i) => encodeLedgerCbor(toCbor([BigInt(first + i), base])))).map(fromHex)
    const answers = native(requests), decided = answers.map(a => decodeCrlResponse(fromHex(a), U64_MAX))
    requests.forEach((q, i) => expect(answers[i], 'seed ' + (first + i)).toBe(nodeInvokeJson('', 'eval_crl_json', toHex(q))))
    // Lean's evaluator takes the parts of a request, and nothing beside its context says the redeemer again
    const asked: [number, EncodedCase][] = []
    requests.forEach((q, i) => {
      try {
        const { program, context, redeemer, fuelLimit } = asRecord(decodeLedgerCbor(q))
        const given = context?.tag === 'array' ? context.items[1] : undefined
        if (!program || !context || !given || fuelLimit?.tag !== 'uint' || redeemer?.tag !== 'bytes' || toHex(redeemer.value) !== toHex(encodeLedgerCbor(given))) return
        asked.push([i, [encodeLedgerCbor(program), encodeLedgerCbor(context), fuelLimit.value]])
      } catch { /* no request at all */ }
    })
    const lean = await leanAnswers(asked.map(([, c]) => c))
    asked.forEach(([i], j) => expect(decided[i], 'Lean, seed ' + (first + i)).toEqual(lean[j]))
    const seen: Record<string, number> = {}
    for (const d of decided) { const k = d.ok ? 'accept' : d.code.split('(')[0]!; seen[k] = (seen[k] ?? 0) + 1 }
    console.info('programs made up', JSON.stringify(seen), 'of', count, 'put to Lean', asked.length)
    expect(asked.length).toBeGreaterThan(count * 0.8)
    for (const k of ['accept', 'predicate:rejected', 'fuel:exhausted', 'type:mismatch']) expect(seen[k], k).toBeGreaterThan(count / 100)
  }, 240_000)
})

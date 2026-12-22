import { execFileSync } from 'node:child_process'
import { homedir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { beforeAll, describe, expect, it } from 'vitest'
import { encodeLedgerCbor, fromHex, record, toHex, txId, U64_MAX } from '@chronolog-ledger/core'
import { evalProgram, staticMaxSteps, type Expr, type Program } from '@chronolog-ledger/crl-ref'
import { escrow_v1, materializeOutputs, predicateContext, readObject } from '@chronolog-ledger/ledger-program'
import { decodeCrlResponse, encodeCrlRequest } from '@chronolog-ledger/ledger-program'
import { CRL_INTERPRETER_SHA256, CrlWasmInterpreter } from '@chronolog-ledger/runtime'
import { batchContext, makeAgreement, makeFund, makeGenesis } from './ledger-fixtures.js'
import { binary, nodeInvokeJson } from './interpreter-fixture.js'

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

const agreement = makeAgreement(), init = makeFund(agreement), state = makeGenesis(agreement)
const b = init.body, r = b.redeemersByTarget[0]!
const view = predicateContext(b, batchContext({ agreements: [agreement] }), txId(b), b.consumedInputs.map(ref => readObject(state, ref, true)),
  materializeOutputs(b), [], [], r.target, escrow_v1, r.redeemer, true)
const withBody = (body: Expr): Program => ({ version: 1, datumTy: escrow_v1.datumTy, redeemerTy: escrow_v1.redeemerTy, body })

describe('crl-core natively', () => {
  it('is compared with the pinned wasm build', () => { new CrlWasmInterpreter(binary, CRL_INTERPRETER_SHA256) })

  it('decides escrow and constant programs at every kind of fuel limit as the wasm module and the reference do', () => {
    const programs = [escrow_v1, withBody({ tag: 'accept' }), withBody({ tag: 'reject', code: 0xffff_ffff })]
    const full = evalProgram(escrow_v1, view, r.redeemer, U64_MAX).fuelUsed
    const limits = [0n, 1n, full / 2n, full - 1n, full, BigInt(staticMaxSteps(escrow_v1)), U64_MAX]
    const cases = programs.flatMap(program => limits.map(limit => ({ program, limit })))
    const requests = cases.map(c => encodeCrlRequest(c.program, view, r.redeemer, c.limit))
    const answers = native(requests)
    expect(answers).toHaveLength(cases.length)
    cases.forEach((c, i) => {
      expect(answers[i], 'wasm ' + i).toBe(nodeInvokeJson('', 'eval_crl_json', toHex(requests[i]!)))
      expect(decodeCrlResponse(fromHex(answers[i]!), c.limit), 'reference ' + i).toEqual(evalProgram(c.program, view, r.redeemer, c.limit))
    })
  })

  it('refuses malformed requests alike: truncated, extended, bit-flipped and of the wrong shape', () => {
    const good = encodeCrlRequest(escrow_v1, view, r.redeemer, U64_MAX)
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
})

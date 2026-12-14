import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { describe, expect, it } from 'vitest'
import {
  asRecord, decodeLedgerCbor, encodeLedgerCbor, expectTag, record, sha256, toCbor, toHex,
  txId, U256_MAX, U64_MAX, type ObjectRef, type TransitionIntent,
} from '@chronolog-ledger/core'
import {
  escrow_v1, executeTransition, materializeOutputs, predicateContext, evalProgram, staticMaxSteps,
  Bool, programRef, recordTy, variantTy, U64Ty, UnitTy, type BatchContext, type Expr, type LedgerState, type Program,
} from '@chronolog-ledger/crl-ref'
import {
  assertFloatFreeWasm, CRL_INTERPRETER_SHA256, CrlWasmInterpreter, encodeCrlProgram, encodeCrlRequest, encodeTransitionContext,
  encodeTransitionWitness, generateTransitionWitness, loadDefaultCrlInterpreter, verifyStep,
  type WasmEvaluation,
} from '@chronolog-ledger/runtime'
import {
  ALICE, ALICE_REF, BOB, LOG_ID, USD, fixed, makeAgreement, makeAuthority, makeFoldConfig, makeFund, makeGenesis,
  makeSpend, makeTransfer, signIntent,
} from './ledger-fixtures.js'

const artifact = new URL('../crates/crl-interpreter/target/wasm32-unknown-unknown/release/crl_interpreter.wasm', import.meta.url)
const binary = new Uint8Array(readFileSync(artifact))
// The build must reproduce the committed digest; a self-computed pin would accept any binary.
const wasm = new CrlWasmInterpreter(binary, CRL_INTERPRETER_SHA256)
const agreement = makeAgreement(), authority = makeAuthority()
const ctx: BatchContext = {
  ...makeFoldConfig([authority]), authority, authorityCut: authority, height: 1n, batchIndex: 0,
  factId: fixed(16), effectiveTimeMs: 200n, remainingStatementFuel: 120000n,
  orderingMode: 'settled-sequence', agreements: [agreement],
}
const next = { ...ctx, height: 2n, effectiveTimeMs: 300n, factId: fixed(17) }
const init = makeFund(agreement)
const fundedOutput = materializeOutputs(init.body)[0]!
const escrowRef: ObjectRef = { objectId: fundedOutput.objectId, version: fundedOutput.version }
const release = { kind: 'Release', agreementSignedByBoth: false } as const
const seller = { kind: 'ownedByPrincipal', principalId: BOB } as const
const payout = makeSpend(escrowRef, release, seller)
const refund = makeSpend(escrowRef, { kind: 'Refund' }, { kind: 'ownedByPrincipal', principalId: ALICE })

function invocation(state: LedgerState, intent: TransitionIntent, batch: BatchContext) {
  const b = intent.body, r = b.redeemersByTarget[0]!
  const inputs = b.consumedInputs.map(ref => state.read(ref, true))
  const view = predicateContext(b, batch, txId(b), inputs, materializeOutputs(b), [], [],
    r.target, escrow_v1, r.redeemer, true)
  return { view, redeemer: r.redeemer, limit: r.fuelLimit, program: escrow_v1 }
}
type Invocation = ReturnType<typeof invocation>

function reference({ view, limit, program, redeemer }: Invocation): WasmEvaluation {
  const result = evalProgram(program, view, redeemer, limit)
  expect(result.fuelUsed).toBeLessThanOrEqual(staticMaxSteps(program))
  return result
}

// Interpret the same wire programs in Lean, including GV-11 and GV-12 whose
// transaction-level guards can otherwise reject before invoking a predicate.
function leanEvaluations(cases: Invocation[]): WasmEvaluation[] {
  const cwd = fileURLToPath(new URL('../formal/lean/', import.meta.url))
  const input = encodeLedgerCbor(toCbor(cases.map(c =>
    [encodeCrlProgram(c.program), encodeTransitionContext(c.view), c.limit])))
  const output = execFileSync('lean', ['--run', 'Oracle/Parity.lean'], {
    cwd, env: { ...process.env, LEAN_PATH: cwd + '.lake/build/lib/lean' }, input, encoding: 'utf8',
  })
  return output.trim().split('\n').map((line): WasmEvaluation => {
    const [code, n] = line.split(' ')
    const fuelUsed = BigInt(n!)
    return code === 'accept' ? { ok: true, value: { tag: 'accept' }, fuelUsed } : { ok: false, code: code!, fuelUsed }
  })
}

type RawAbi = { memory: WebAssembly.Memory; alloc(n: number): number; eval_crl(p: number, n: number): bigint; eval_crl_json(p: number, n: number): bigint }
// Each call on a fresh instance, as Chronolog's `chronolog:wasm` invokes it.
function rawCall(exportName: 'eval_crl' | 'eval_crl_json', data: Uint8Array): Uint8Array {
  const abi = new WebAssembly.Instance(new WebAssembly.Module(binary)).exports as unknown as RawAbi
  const ptr = abi.alloc(data.length)
  new Uint8Array(abi.memory.buffer, ptr, data.length).set(data)
  const out = abi[exportName](ptr, data.length)
  return new Uint8Array(abi.memory.buffer, Number(out >> 32n), Number(out & 0xffffffffn)).slice()
}
const jsonText = (s: string) => new TextEncoder().encode(JSON.stringify(s))
function jsonAbi(data: Uint8Array): Uint8Array {
  const text = new TextDecoder().decode(rawCall('eval_crl_json', jsonText(toHex(data))))
  const hex = JSON.parse(text) as string
  expect(hex).toMatch(/^([0-9a-f]{2})*$/)
  return Uint8Array.from(hex.match(/../g) ?? [], h => parseInt(h, 16))
}

function checkParity(cases: Invocation[]) {
  const lean = leanEvaluations(cases)
  expect(lean).toHaveLength(cases.length)
  return cases.map((c,i) => {
    const expected = reference(c)
    expect(lean[i], 'Lean case ' + i).toEqual(expected)
    const actual = wasm.evalProgram(c.program, c.view, c.redeemer, c.limit)
    expect(actual, 'WASM case ' + i).toEqual(expected)
    // The JSON ABI answers byte for byte what the CBOR ABI answers.
    const request = encodeCrlRequest(c.program, c.view, c.redeemer, c.limit)
    expect(toHex(jsonAbi(request)), 'JSON ABI case ' + i).toBe(toHex(rawCall('eval_crl', request)))
    return actual
  })
}

describe('Phase 3 interpreter', () => {
  it('accepts the pinned standalone artifact and a static module with no imports', async () => {
    assertFloatFreeWasm(binary)
    const module = new WebAssembly.Module(binary)
    expect(WebAssembly.Module.imports(module)).toEqual([])
    expect(() => new CrlWasmInterpreter(binary, fixed(0))).toThrow(/SHA-256/)
    const c = invocation(makeGenesis(agreement), init, ctx)
    for (const runner of [new CrlWasmInterpreter(module), await loadDefaultCrlInterpreter()]) {
      expect(runner.evalProgram(c.program, c.view, c.redeemer, c.limit)).toEqual(reference(c))
    }
  })

  it('rejects float types, locals, unreachable operations and conversions while skipping immediates', () => {
    const header = [0, 97, 115, 109, 1, 0, 0, 0]
    const fn = (body: number[]) => Uint8Array.from([...header, 1, 4, 1, 96, 0, 0, 3, 2, 1, 0,
      10, body.length + 3, 1, body.length + 1, ...body, 11])
    assertFloatFreeWasm(fn([0, 0x41, 0x7d, 0x1a]))
    for (const mutant of [
      Uint8Array.from([...header, 1, 5, 1, 96, 1, 0x7c, 0]),
      fn([1, 1, 0x7d]), fn([0, 0, 0x92, 0x1a]), fn([0, 0, 0xaa, 0x1a]), fn([0, 0, 0xfc, 0, 0x1a]),
    ]) {
      expect(WebAssembly.validate(mutant)).toBe(true)
      expect(() => assertFloatFreeWasm(mutant)).toThrow(/float_forbidden/)
    }
  })

  it('refuses malformed JSON-ABI requests canonically and traps on a refused request buffer', () => {
    const code = (bytes: Uint8Array) => {
      const r = asRecord(decodeLedgerCbor(Uint8Array.from(
        (JSON.parse(new TextDecoder().decode(rawCall('eval_crl_json', bytes))) as string).match(/../g)!, h => parseInt(h, 16))))
      expect(expectTag(r.fuelUsed, 'uint').value).toBe(0n)
      return expectTag(r.code, 'text').value
    }
    const c = invocation(makeGenesis(agreement), init, ctx)
    const hex = toHex(encodeCrlRequest(c.program, c.view, c.redeemer, c.limit))
    // Uppercase digits, an odd digit count, a bare (unquoted) string and a JSON object are not requests.
    for (const bad of [hex.toUpperCase(), hex.slice(1)]) expect(code(jsonText(bad))).toBe('cbor:invalid')
    expect(code(new TextEncoder().encode(hex))).toBe('cbor:invalid')
    expect(code(new TextEncoder().encode(JSON.stringify({ request: hex })))).toBe('cbor:invalid')
    expect(code(jsonText(''))).toBe('cbor:invalid')
    // The arena cannot hold the request: alloc traps rather than handing out address 0.
    const abi = new WebAssembly.Instance(new WebAssembly.Module(binary)).exports as unknown as RawAbi & { arena_status(): bigint }
    expect(() => abi.alloc(4 << 20)).toThrow(WebAssembly.RuntimeError)
    expect(abi.arena_status() >> 32n).toBe(1n)
  })

  it('returns canonical ABI errors for malformed CBOR and invalid dead branches', () => {
    const instance = new WebAssembly.Instance(new WebAssembly.Module(binary))
    const { memory, alloc, reset, eval_crl } = instance.exports as unknown as {
      memory: WebAssembly.Memory; alloc(n: number): number; reset(): void; eval_crl(p: number, n: number): bigint
    }
    function send(data: Uint8Array) {
      reset()
      const ptr = alloc(data.length)
      new Uint8Array(memory.buffer, ptr, data.length).set(data)
      const out = eval_crl(ptr, data.length)
      const r = asRecord(decodeLedgerCbor(new Uint8Array(memory.buffer, Number(out >> 32n), Number(out & 0xffffffffn))))
      expect(expectTag(r.fuelUsed, 'uint').value).toBe(0n)
      return expectTag(r.code, 'text').value
    }
    expect(send(Uint8Array.of(0x18, 1))).toBe('cbor:invalid')
    expect(send(Uint8Array.of(0xa2, 0, 0, 0, 0))).toBe('cbor:invalid')
    const c = invocation(makeGenesis(agreement), init, ctx)
    const program = ['chronolog-crl-ast/v1', 1, escrow_v1.datumTy, escrow_v1.redeemerTy,
      ['ite', 'litBool', true, 'accept', 'var', 999]]
    // Type-checking precedes evaluation even on a raw call bypassing encodeProgram.
    const wire = asRecord(toCbor({ program, redeemer: c.redeemer, fuelLimit: 100 }))
    wire.context = decodeLedgerCbor(encodeTransitionContext(c.view))
    expect(send(encodeLedgerCbor(record(wire)))).toBe('type:mismatch')
    for (const redeemer of [Uint8Array.of(0xff), Uint8Array.of(0xf6)]) {
      const expected = reference({ ...c, redeemer })
      expect(expected.ok).toBe(false)
      expect(wasm.evalProgram(c.program, c.view, redeemer, c.limit)).toEqual(expected)
    }
  })

  it('matches Lean and TypeScript for GV-09 through GV-13 and exact fuel cutoffs', () => {
    const genesis = makeGenesis(agreement)
    const funded = executeTransition(genesis, init, ctx)
    if (!funded.ok) throw new Error(funded.code)
    const state = funded.state
    const cases = [invocation(genesis, init, ctx), invocation(state, payout, next)]
    for (const effectiveTimeMs of [499n, 500n, 501n]) {
      for (const intent of [payout, refund]) cases.push(invocation(state, intent, { ...next, effectiveTimeMs }))
    }
    const second = { objectId: fixed(50), version: 0n }
    const double = state.fork()
    double.objects.set(toHex(second.objectId), { ...fundedOutput, ...second })
    cases.push(invocation(double, makeSpend(escrowRef, release, seller, { second }), next))
    cases.push(invocation(state, makeSpend(escrowRef, release, {
      kind: 'ownedByPredicate', predicateRef: ['cas',fixed(7)], paramsDigest: fixed(8), checkOnInit: false,
    }), next))
    const exact = reference(cases[1]!).fuelUsed
    for (const limit of [0n, exact-1n, exact]) cases.push({ ...cases[1]!, limit })
    const results = checkParity(cases)
    expect(results.map(r => r.ok ? 'accept' : r.code)).toEqual([
      'accept', 'accept', 'accept', 'predicate:rejected(1007)', 'predicate:rejected(1005)', 'accept',
      'predicate:rejected(1005)', 'accept', 'predicate:rejected(1008)', 'predicate:rejected(1009)',
      'fuel:exhausted', 'fuel:exhausted', 'accept',
    ])
  })

  it('matches checked arithmetic options, wide products, SHA blocks and canonical datum decoding', () => {
    const c = invocation(makeGenesis(agreement), init, ctx)
    const wide = (n: bigint): Expr => ({ tag: 'litU256', n })
    const small = (n: bigint): Expr => ({ tag: 'litU64', n })
    const accept: Expr = { tag: 'accept' }, reject: Expr = { tag: 'reject', code: 42 }
    const test = (cond: Expr): Expr => ({ tag: 'ite', cond, thenE: accept, elseE: reject })
    const match = (scrutinee: Expr, someBody: Expr = accept): Expr =>
      ({ tag: 'matchOption', scrutinee, noneE: reject, someBody })
    const data = new Uint8Array(65).fill(7)
    const ty = recordTy({ aa: U64Ty, b: Bool })
    const variant = variantTy({ Right: U64Ty, Wrong: Bool })
    const payload: Expr = { tag: 'getField', fieldIdx: 0, recE: {
      tag: 'mkRecord', ty, fields: [small(17n), { tag: 'litBool', b: false }],
    } }
    const bodies: Expr[] = [
      match({ tag: 'addChecked', a: wide(U256_MAX), b: wide(1n) }),
      match({ tag: 'mulChecked', a: small(U64_MAX), b: small(2n) }),
      match({ tag: 'subChecked', a: wide(0n), b: wide(1n) }),
      match({ tag: 'divFloor', a: wide(1n), b: wide(0n) }),
      match({ tag: 'decodeDatum', targetTy: U64Ty, bytesE: { tag: 'litBytes', b: Uint8Array.of(24,1), maxLen: 2 } }),
      match({ tag: 'mulDivFloor', a: wide(U256_MAX), b: wide(U256_MAX), denom: wide(U256_MAX) },
        test({ tag: 'eq', a: { tag: 'var', idx: 0 }, b: wide(U256_MAX) })),
      test({ tag: 'eq', a: { tag: 'sha256', bytesE: { tag: 'litBytes', b: data, maxLen: 65 } },
        b: { tag: 'litBytes32', b: sha256(data) } }),
      match({ tag: 'decodeDatum', targetTy: U64Ty, bytesE: { tag: 'encodeCanonical', e: small(U64_MAX) } },
        test({ tag: 'eq', a: { tag: 'widenU64ToU256', e: { tag: 'var', idx: 0 } }, b: wide(U64_MAX) })),
      { tag: 'matchVariant', scrutinee: { tag: 'mkVariant', variantTy: variant, tagIdx: 0, payloadE: payload },
        branches: [test({ tag: 'eq', a: { tag: 'var', idx: 0 }, b: small(17n) }), reject] },
      { tag: 'letBind', e1: { tag: 'emptyVec', elemTy: U64Ty, maxLen: 1 },
        body: test({ tag: 'eq', a: { tag: 'noneOf', innerTy: U64Ty },
          b: { tag: 'vecGet', vecE: { tag: 'var', idx: 0 }, idxE: small(U64_MAX) } }) },
      match({ tag: 'someOf', e: { tag: 'ctxAuthorityHeight' } },
        test({ tag: 'eq', a: { tag: 'var', idx: 0 }, b: small(ctx.authorityCut.authorityHeight) })),
      test({ tag: 'eq', a: { tag: 'sha256', bytesE: { tag: 'ctxTxId' } },
        b: { tag: 'litBytes32', b: sha256(c.view.txId) } }),
      test({ tag: 'eq', a: { tag: 'vecLen', vecE: { tag: 'ctxCertifiedExports' } }, b: small(0n) }),
      test({ tag: 'ctxHasCap', principalE: { tag: 'litBytes32', b: ALICE },
        capTagE: { tag: 'litBytes', b: fixed(3), maxLen: 64 } }),
    ]
    c.view.caps = [[ALICE, fixed(3)], [BOB, fixed(4)]]
    const results = checkParity(bodies.map(body => ({ ...c, program: { ...escrow_v1, body } })))
    expect(results.map(r => r.ok)).toEqual(bodies.map((_, i) => i >= 5))
  })
})

function compareStep(label: string, state: LedgerState, intent: TransitionIntent, batch: BatchContext) {
  const root = state.domainStateRoot
  const expected = executeTransition(state, intent, batch)
  const w = generateTransitionWitness(state, intent, batch)
  const size = encodeTransitionWitness(w).length
  console.info(`${label} witness ${size} bytes`)
  expect(state.domainStateRoot).toEqual(root)
  for (const wasmInterpreter of [undefined, wasm]) {
    const result = verifyStep(root, structuredClone(w), intent, { ...batch, wasmInterpreter })
    if (!expected.ok) expect(result).toEqual({ ok: false, code: expected.code, stage: expected.stage })
    else expect(result).toEqual({ ok: true, postDomainStateRoot: expected.state.domainStateRoot,
      txId: expected.txId, effects: expected.effects, fuelUsed: expected.fuelUsed, witnessBytes: size })
  }
  return expected
}

describe('stateless ledger verification', () => {
  it('preserves untouched leaves and coalesces successors across GV-07 and GV-08', () => {
    const state = makeGenesis(agreement), transfer = makeTransfer()
    const first = compareStep('GV-07', state, transfer, ctx)
    if (!first.ok) throw new Error(first.code)
    expect(compareStep('GV-08', first.state, transfer, next)).toMatchObject({ ok: false, code: 'object:already_consumed' })
    const command = makeTransfer(true, 1n, fixed(42))
    const accepted = compareStep('command', state, command, ctx)
    if (!accepted.ok) throw new Error(accepted.code)
    expect(compareStep('duplicate command', accepted.state, command, next)).toMatchObject({
      ok: false, code: 'intent:duplicate_already_committed',
    })
  })

  it('preserves syntax and conservation rejection stages from proven state', () => {
    const state = makeGenesis(agreement)
    const malformed = makeTransfer().body
    malformed.proposedOutputs[1]!.identity = { kind: 'successor', inputIndex: 9 }
    expect(compareStep('malformed successor', state, signIntent(malformed), ctx)).toMatchObject({
      ok: false, code: 'intent:malformed_inputs', stage: 1,
    })
    const unknown = makeTransfer().body
    unknown.proposedOutputs[0]!.resources[0]!.resourceId = fixed(77)
    expect(compareStep('unknown resource', state, signIntent(unknown), ctx)).toMatchObject({
      ok: false, code: 'conservation:unknown_resource', stage: 4,
    })
  })

  it('recomputes heads, escrow state and outbox for GV-09 and GV-10', () => {
    const first = compareStep('GV-09', makeGenesis(agreement), init, ctx)
    if (!first.ok) throw new Error(first.code)
    const second = compareStep('GV-10', first.state, payout, next)
    expect(second.ok && second.effects[0]?.effectKind).toBe('escrow.released')
    const body = structuredClone(payout.body)
    body.redeemersByTarget[0]!.fuelLimit = 1n
    expect(compareStep('exhausted', first.state, signIntent(body), next)).toMatchObject({
      ok: false, stage: 5, code: 'predicate:fuel_exhausted',
    })
  })

  it('replays a mint with a read-only capability and a closure-supplied policy program', () => {
    const state = makeGenesis(agreement)
    const cap = { objectId: fixed(88), version: 0n }
    state.objects.set(toHex(cap.objectId), {
      ...state.read(ALICE_REF, false), ...cap, resources: [],
      capability: {
        capId: fixed(89), spec: { kind: 'MintCap', resourceIds: [USD] },
        quantitativeCap: null, delegationDepth: 0,
        temporalBound: { validFromHeight: null, expiresAtHeight: null, expiresAtAuthorityHeight: null },
        revocationAnchor: { authorityLogId: LOG_ID, revocationKey: fixed(90), minAuthorityHeight: 1n },
      },
    })
    const policy: Program = {
      version: 1, datumTy: UnitTy, redeemerTy: UnitTy,
      body: { tag: 'ite', cond: { tag: 'eq', a: { tag: 'vecLen', vecE: { tag: 'ctxResourceDeltas' } },
        b: { tag: 'litU64', n: 1n } }, thenE: { tag: 'accept' }, elseE: { tag: 'reject', code: 1 } },
    }
    const ref = programRef(policy)
    state.definitions.get(toHex(USD))!.policyPredicateRef = ref
    const body = makeTransfer().body
    body.readOnlyRefs.push({ kind: 'object', objectRef: cap })
    body.resourceDeltas.push({ resourceId: USD, direction: 'mint', fungibleAmount: 5n, authorizingCapRef: cap })
    body.proposedOutputs[0]!.resources[0]!.fungibleAmount += 5n
    body.declaredBounds.maxFuel = 50n
    body.redeemersByTarget.push({ target: { kind: 'resourceDelta', index: 0 }, fuelLimit: 50n,
      redeemer: encodeLedgerCbor(toCbor({ _unit: true })) })
    const signed = signIntent(body)
    const batch = { ...ctx, programs: new Map([[toHex(ref[1]), policy]]) }
    const result = compareStep('mint', state, signed, batch)
    if (!result.ok) throw new Error(result.code)
    expect(result.state.supply.get(toHex(USD))!.circulating).toBe(105n)
    const w = generateTransitionWitness(state, signed, batch)
    expect(verifyStep(state.domainStateRoot, w, signed, { ...ctx, programs: undefined, wasmInterpreter: wasm }))
      .toMatchObject({ ok: true, postDomainStateRoot: result.state.domainStateRoot })
  })

  it('fails closed on forged, missing, misbound and oversized proofs', () => {
    const state = makeGenesis(agreement), root = state.domainStateRoot
    const w = generateTransitionWitness(state, init, ctx)
    expect(verifyStep(fixed(0), w, init, ctx)).toMatchObject({ ok: false, code: 'ERR_PRESTATE_HEADER_MISMATCH' })
    expect(verifyStep(root, w, init, { ...ctx, maxWitnessBytes: encodeTransitionWitness(w).length - 1 }))
      .toMatchObject({ ok: false, code: 'WITNESS_BUDGET_EXCEEDED' })
    const tampered = structuredClone(w)
    tampered.consumedInputs[0]!.objectProof.leaves[0]![1].fill(0)
    for (const forged of [tampered, { ...w, definitions: [] }, { ...w, supply: [] },
      { ...w, readOnlyObjects: [] }, { ...w, programs: [] }, { ...w, existingOutputs: [] },
      { ...w, ledgerTopicProof: { ...w.ledgerTopicProof, domain: 'other' } },
      { ...w, topicHeadProof: { ...w.topicHeadProof, key: fixed(1) } }]) {
      expect(verifyStep(root, forged, init, ctx)).toMatchObject({ ok: false, stage: 0 })
    }
  })
})

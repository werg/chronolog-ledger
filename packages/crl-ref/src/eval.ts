import {
  array, asRecord, bool, bytes, bytesToU256, decodeLedgerCbor, encodeLedgerCbor, equalBytes,
  expectTag, fixedBytes, map, nil, sha256, text, U64_MAX, U256_MAX, u256ToBytes, uint,
  type CborVal,
} from '../../core/src/index.js'
import {
  checkProgram, MAX_CAPS_SNAPSHOT, MAX_ENCODED_CONTEXT_BYTES, ObjectView, OutputView, ImportView, StatementView, ActView,
  MAX_TX_ACTS, MAX_TX_STATEMENTS, MAX_TX_ACCOUNTS, AccountView,
  ResourceDeltaView, SHA_BLOCK_STEPS, stepCost, TargetView, type Expr, type Program, type Ty,
} from './ast.js'
export { staticMaxSteps } from './ast.js'

export type Val =
  | { tag: 'bool'; b: boolean }
  | { tag: 'u64' | 'u256'; n: bigint }
  | { tag: 'bytes' | 'bytes32'; b: Uint8Array }
  | { tag: 'none' }
  | { tag: 'some'; value: Val }
  | { tag: 'record'; names: readonly string[]; fields: readonly Val[] }
  | { tag: 'variant'; tagIdx: number; name: string; payload: Val }
  | { tag: 'vec'; elems: readonly Val[] }

export type Outcome = { tag: 'accept' } | { tag: 'reject'; code: number }
export type EvalResult = { tag: 'ok'; value: Val } | { tag: 'done'; outcome: Outcome } | { tag: 'typeErr' }
export interface TransitionContext {
  target: { tag: 'input' | 'outputInit' | 'resourceDelta' | 'withdrawal' | 'grant' | 'revocation'; idx: bigint }
  redeemerVal: Val
  targetDatumVal: Val
  logId: Uint8Array
  domainIdHash: Uint8Array
  txId: Uint8Array
  planId: Uint8Array
  /** The digest of the program being run: how a predicate knows the objects it guards. */
  programRef: Uint8Array
  authorityCutMs: bigint
  effectiveTimeMs: bigint
  inputs: readonly Val[]
  refInputs: readonly Val[]
  outputs: readonly Val[]
  resourceDeltas: readonly Val[]
  signers: readonly Uint8Array[]
  caps: readonly (readonly [Uint8Array, Uint8Array])[]
  imports: readonly Val[]
  statements: readonly Val[]
  acts: readonly Val[]
  accounts: readonly Val[]
}
const none: Val = { tag: 'none' }
const some = (value: Val): Val => ({ tag: 'some', value })
const truth = (b: boolean): Val => ({ tag: 'bool', b })
const u64 = (n: bigint): Val => ({ tag: 'u64', n })
const digest = (b: Uint8Array): Val => ({ tag: 'bytes32', b })
const vector = (elems: readonly Val[]): Val => ({ tag: 'vec', elems })
function invalid(): never { throw new TypeError('CRL value mismatch') }

export function encodeVal(v: Val): CborVal {
  switch (v.tag) {
    case 'bool': return bool(v.b)
    case 'bytes': return bytes(v.b)
    case 'bytes32': return bytes(fixedBytes(v.b))
    case 'u64': return uint(v.n)
    case 'u256': return bytes(u256ToBytes(v.n))
    case 'none': return nil
    case 'some': return array([uint(1n), encodeVal(v.value)])
    case 'vec': return array(v.elems.map(encodeVal))
    case 'record': return map(v.fields.map((x, i) => [text(v.names[i]!), encodeVal(x)]))
    case 'variant': return array([text(v.name), encodeVal(v.payload)])
  }
}

export function decodeVal(t: Ty, c: CborVal): Val {
  switch (t.tag) {
    case 'bool': return truth(expectTag(c, 'bool').value)
    case 'u64': return u64(expectTag(c, 'uint').value)
    case 'u256': return { tag: 'u256', n: bytesToU256(expectTag(c, 'bytes').value) }
    case 'bytes32': return digest(fixedBytes(expectTag(c, 'bytes').value))
    case 'bytes': {
      const b = expectTag(c, 'bytes').value
      return b.length <= t.maxLen ? { tag: 'bytes', b } : invalid()
    }
    case 'option': {
      if (c.tag === 'null') return none
      const a = expectTag(c, 'array').items
      if (a.length !== 2 || expectTag(a[0], 'uint').value !== 1n) invalid()
      return some(decodeVal(t.inner, a[1]!))
    }
    case 'vec': {
      const a = expectTag(c, 'array').items
      if (a.length > t.maxLen) invalid()
      return vector(a.map(x => decodeVal(t.elem, x)))
    }
    case 'record': {
      const fields = asRecord(c)
      if (Object.keys(fields).length !== t.fields.length) invalid()
      return { tag: 'record', names: t.fields.map(([k]) => k), fields: t.fields.map(([k, ty]) => decodeVal(ty, fields[k]!)) }
    }
    case 'variant': {
      const items = expectTag(c, 'array').items
      const name = expectTag(items[0], 'text').value
      const tagIdx = t.cases.findIndex(([k]) => k === name)
      if (items.length !== 2 || tagIdx < 0) invalid()
      return { tag: 'variant', name, tagIdx, payload: decodeVal(t.cases[tagIdx]![1], items[1]!) }
    }
    case 'outcome': return invalid()
  }
}
export function decodeDatum(t: Ty, raw: Uint8Array): Val | null {
  try { return decodeVal(t, decodeLedgerCbor(raw, 4096)) } catch { return null }
}
function targetValue(ctx: TransitionContext): Val {
  const name = { input: 'Input', outputInit: 'OutputInit', resourceDelta: 'ResourceDelta', withdrawal: 'Withdrawal', grant: 'Grant', revocation: 'Revocation' }[ctx.target.tag]
  return decodeVal(TargetView, array([text(name), uint(ctx.target.idx)]))
}

export function encodeTransitionContext(ctx: TransitionContext): Uint8Array {
  const views: [readonly Val[], Ty, number][] = [
    [ctx.inputs, ObjectView, 32], [ctx.refInputs, ObjectView, 32], [ctx.outputs, OutputView, 32],
    [ctx.resourceDeltas, ResourceDeltaView, 16], [ctx.imports, ImportView, 8],
    [ctx.statements, StatementView, MAX_TX_STATEMENTS], [ctx.acts, ActView, MAX_TX_ACTS],
    [ctx.accounts, AccountView, MAX_TX_ACCOUNTS],
  ]
  if (ctx.signers.length > 16 || ctx.caps.length > MAX_CAPS_SNAPSHOT) invalid()
  const collections = views.map(([xs, t, n]) => {
    if (xs.length > n) invalid()
    return array(xs.map(x => {
      const encoded = encodeVal(x)
      decodeVal(t, encoded)
      return encoded
    }))
  })
  return encodeLedgerCbor(array([
    encodeVal(targetValue(ctx)), encodeVal(ctx.redeemerVal), encodeVal(ctx.targetDatumVal),
    ...[ctx.logId, ctx.domainIdHash, ctx.txId, ctx.planId, ctx.programRef].map(b => bytes(fixedBytes(b))),
    uint(ctx.authorityCutMs), uint(ctx.effectiveTimeMs), ...collections,
    array(ctx.signers.map(id => bytes(fixedBytes(id)))),
    array(ctx.caps.map(([id, tag]) => {
      if (tag.length > 64) invalid()
      return array([bytes(fixedBytes(id)), bytes(tag)])
    })),
  ]), MAX_ENCODED_CONTEXT_BYTES)
}

// Charge equality by the larger canonical operand, bounded by maxSerializedSize.
export function valEqWork(a: Val, b: Val): bigint {
  return BigInt(Math.max(encodeLedgerCbor(encodeVal(a)).length, encodeLedgerCbor(encodeVal(b)).length))
}

type Charge = (steps: bigint) => void
const ok = (value: Val): EvalResult => ({ tag: 'ok', value })
const typeErr: EvalResult = { tag: 'typeErr' }

/** The optional cost observer never supplies evaluation fuel or selects a branch. */
function interpret(ctx: TransitionContext, env: readonly Val[], e: Expr, charge?: Charge): EvalResult {
  charge?.(stepCost(e.tag))
  const run = (x: Expr, ...bindings: Val[]) => interpret(ctx, bindings.length ? [...bindings, ...env] : env, x, charge)
  function read(x: Expr): Val {
    const r = run(x)
    return r.tag === 'ok' ? r.value : invalid()
  }
  switch (e.tag) {
    case 'litBool': return ok(truth(e.b))
    case 'litU64': return ok(u64(e.n))
    case 'litU256': return ok({ tag: 'u256', n: e.n })
    case 'litBytes32': return ok(digest(e.b))
    case 'litBytes': return ok({ tag: 'bytes', b: e.b })
    case 'var': return env[e.idx] ? ok(env[e.idx]!) : typeErr
    case 'letBind': {
      const v = run(e.e1)
      return v.tag === 'ok' ? run(e.body, v.value) : v
    }
    case 'ite': {
      const c = read(e.cond)
      return c.tag === 'bool' ? run(c.b ? e.thenE : e.elseE) : typeErr
    }
    case 'matchOption': {
      const v = read(e.scrutinee)
      return v.tag === 'none' ? run(e.noneE) : v.tag === 'some' ? run(e.someBody, v.value) : typeErr
    }
    case 'matchVariant': {
      const v = read(e.scrutinee)
      if (v.tag !== 'variant') return typeErr
      const branch = e.branches[v.tagIdx]
      return branch ? run(branch, v.payload) : typeErr
    }
    case 'noneOf': return ok(none)
    case 'someOf': return ok(some(read(e.e)))
    case 'mkRecord':
      return e.ty.tag === 'record' ? ok({ tag: 'record', names: e.ty.fields.map(([k]) => k), fields: e.fields.map(read) }) : typeErr
    case 'getField': {
      const v = read(e.recE)
      return v.tag === 'record' && v.fields[e.fieldIdx] ? ok(v.fields[e.fieldIdx]!) : typeErr
    }
    case 'mkVariant': {
      if (e.variantTy.tag !== 'variant') return typeErr
      const c = e.variantTy.cases[e.tagIdx]
      return c ? ok({ tag: 'variant', name: c[0], tagIdx: e.tagIdx, payload: read(e.payloadE) }) : typeErr
    }
    case 'emptyVec': return ok(vector([]))
    case 'vecLen': case 'vecGet': case 'fold': {
      const v = read(e.vecE)
      if (v.tag !== 'vec') return typeErr
      if (e.tag === 'vecLen') return ok(u64(BigInt(v.elems.length)))
      if (e.tag === 'vecGet') {
        const i = read(e.idxE)
        if (i.tag !== 'u64') return typeErr
        const x = v.elems[Number(i.n)]
        return ok(x ? some(x) : none)
      }
      let acc = read(e.initE)
      for (const item of v.elems) {
        charge?.(2n)
        const step = run(e.stepBody, item, acc)
        if (step.tag !== 'ok') return step
        acc = step.value
      }
      return ok(acc)
    }
    case 'not': case 'and': case 'or': {
      const a = read(e.a)
      if (a.tag !== 'bool') return typeErr
      if (e.tag === 'not') return ok(truth(!a.b))
      return (e.tag === 'and') === a.b ? run(e.b) : ok(a)
    }
    case 'eq': {
      const a = read(e.a), b = read(e.b)
      charge?.(valEqWork(a, b))
      return ok(truth(a.tag === b.tag && equalBytes(encodeLedgerCbor(encodeVal(a)), encodeLedgerCbor(encodeVal(b)))))
    }
    case 'widenU64ToU256': {
      const a = read(e.e)
      return a.tag === 'u64' ? ok({ tag: 'u256', n: a.n }) : typeErr
    }
    case 'lt': case 'le': case 'addChecked': case 'subChecked':
    case 'mulChecked': case 'divFloor': case 'mulDivFloor': {
      const a = read(e.a), b = read(e.b)
      if (!('n' in a) || !('n' in b) || a.tag !== b.tag) return typeErr
      let n: bigint
      switch (e.tag) {
        case 'lt': return ok(truth(a.n < b.n))
        case 'le': return ok(truth(a.n <= b.n))
        case 'addChecked': n = a.n + b.n; break
        case 'subChecked': n = a.n - b.n; break
        case 'mulChecked': n = a.n * b.n; break
        case 'divFloor':
          if (b.n === 0n) return ok(none)
          n = a.n / b.n
          break
        case 'mulDivFloor': {
          const d = read(e.denom)
          if (!('n' in d) || d.tag !== a.tag) return typeErr
          if (d.n === 0n) return ok(none)
          n = (a.n * b.n) / d.n
          break
        }
      }
      return ok(n < 0n || n > (a.tag === 'u64' ? U64_MAX : U256_MAX) ? none : some({ tag: a.tag, n }))
    }
    case 'sha256': {
      const v = read(e.bytesE)
      if (v.tag !== 'bytes' && v.tag !== 'bytes32') return typeErr
      charge?.(SHA_BLOCK_STEPS * BigInt(v.tag === 'bytes32' ? 1 : Math.ceil(v.b.length / 64) + 1))
      return ok(digest(sha256(v.b)))
    }
    case 'encodeCanonical': {
      const b = encodeLedgerCbor(encodeVal(read(e.e)), 4096)
      charge?.(BigInt(b.length))
      return ok({ tag: 'bytes', b })
    }
    case 'decodeDatum': {
      const v = read(e.bytesE)
      if (v.tag !== 'bytes') return typeErr
      charge?.(2n * BigInt(v.b.length))
      const x = decodeDatum(e.targetTy, v.b)
      return ok(x ? some(x) : none)
    }
    case 'ctxTarget': return ok(targetValue(ctx))
    case 'ctxRedeemer': return ok(ctx.redeemerVal)
    case 'ctxInputs': return ok(vector(ctx.inputs))
    case 'ctxRefInputs': return ok(vector(ctx.refInputs))
    case 'ctxOutputs': return ok(vector(ctx.outputs))
    case 'ctxSigners': return ok(vector(ctx.signers.map(digest)))
    case 'ctxResourceDeltas': return ok(vector(ctx.resourceDeltas))
    case 'ctxImports': return ok(vector(ctx.imports))
    case 'ctxStatements': return ok(vector(ctx.statements))
    case 'ctxActs': return ok(vector(ctx.acts))
    case 'ctxAccounts': return ok(vector(ctx.accounts))
    case 'ctxEffectiveTimeMs': return ok(u64(ctx.effectiveTimeMs))
    case 'ctxAuthorityCutMs': return ok(u64(ctx.authorityCutMs))
    case 'ctxTxId': return ok(digest(ctx.txId))
    case 'ctxPlanId': return ok(digest(ctx.planId))
    case 'ctxProgramRef': return ok(digest(ctx.programRef))
    case 'ctxDomainIdHash': return ok(digest(ctx.domainIdHash))
    case 'ctxLogId': return ok(digest(ctx.logId))
    case 'ctxHasCap': {
      const id = read(e.principalE), tag = read(e.capTagE)
      if (id.tag !== 'bytes32' || tag.tag !== 'bytes') return typeErr
      charge?.(BigInt(ctx.caps.length))
      return ok(truth(ctx.caps.some(([p, t]) => equalBytes(id.b, p) && equalBytes(tag.b, t))))
    }
    case 'accept': return { tag: 'done', outcome: { tag: 'accept' } }
    case 'reject': return { tag: 'done', outcome: { tag: 'reject', code: e.code } }
  }
}

export function evalExpr(ctx: TransitionContext, env: readonly Val[], expr: Expr): EvalResult {
  try { return interpret(ctx, env, expr) } catch (error) {
    if (error instanceof TypeError || error instanceof RangeError) return typeErr
    throw error
  }
}
export type MeteredEvaluation =
  | { ok: true; value: Extract<Outcome, { tag: 'accept' }>; fuelUsed: bigint }
  | { ok: false; code: string; fuelUsed: bigint }

/** Keep the original total two-argument semantics. At the wire boundary
 * authenticate the duplicate redeemer representation before charging steps. */
export function evalProgram(p: Program, ctx: TransitionContext): EvalResult
export function evalProgram(p: Program, ctx: TransitionContext, redeemer: Uint8Array, limit: bigint): MeteredEvaluation
export function evalProgram(p: Program, ctx: TransitionContext, redeemer?: Uint8Array, limit = U64_MAX):
    EvalResult | MeteredEvaluation {
  if (redeemer === undefined) return evalExpr(ctx, [ctx.redeemerVal, ctx.targetDatumVal], p.body)
  const mismatch = { ok: false as const, code: 'type:mismatch', fuelUsed: 0n }
  try {
    uint(limit)
    checkProgram(p)
    encodeTransitionContext(ctx)
    const value = encodeVal(ctx.redeemerVal)
    decodeVal(p.redeemerTy, value)
    decodeVal(p.datumTy, encodeVal(ctx.targetDatumVal))
    try { decodeLedgerCbor(redeemer, 4096) } catch {
      return { ok: false, code: 'cbor:invalid', fuelUsed: 0n }
    }
    if (!equalBytes(redeemer, encodeLedgerCbor(value))) return mismatch
  } catch (error) {
    if (error instanceof TypeError || error instanceof RangeError ||
        (error instanceof Error && error.message === 'CRL_TYPE_ERROR')) return mismatch
    throw error
  }
  const { result, steps: fuelUsed } = runProgram(p, ctx, limit)
  if (result.tag === 'fuelExhausted') return { ok: false, code: 'fuel:exhausted', fuelUsed }
  if (result.tag !== 'done') return { ...mismatch, fuelUsed }
  return result.outcome.tag === 'accept' ? { ok: true, value: result.outcome, fuelUsed }
    : { ok: false, code: 'predicate:rejected(' + result.outcome.code + ')', fuelUsed }
}
export function stepCostExpr(ctx: TransitionContext, env: readonly Val[], expr: Expr): bigint {
  let total = 0n
  interpret(ctx, env, expr, n => { total += n })
  return total
}
export function runProgram(p: Program, ctx: TransitionContext, limit = U64_MAX) {
  checkProgram(p)
  encodeTransitionContext(ctx)
  let steps = 0n
  const exhausted = Symbol()
  try {
    const result = interpret(ctx, [ctx.redeemerVal, ctx.targetDatumVal], p.body, n => {
      steps += n
      if (steps > limit) throw exhausted
    })
    return { result, steps }
  } catch (error) {
    if (error !== exhausted) throw error
    return { result: { tag: 'fuelExhausted' as const }, steps: limit }
  }
}

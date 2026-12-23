import {
  array, asRecord, bytes, bytesToU256, checkedU256, checkedUint, compareBytes, concatBytes,
  decodeLedgerCbor, encodeLedgerCbor, encodeUtf8LenPrefixed, equalBytes, expectTag, fixedBytes,
  sha256, text, toCbor, u256ToBytes, utf8, type CasRef, type CborVal,
} from '../../core/src/index.js'

export const MAX_TYPE_DEPTH = 8, MAX_SERIALIZED_TYPE_BYTES = 16384, MAX_DATUM_BYTES = 4096
export const MAX_ENCODE_CANONICAL_BYTES = 4096, MAX_ENCODED_CONTEXT_BYTES = 65536
export const MAX_SCRATCH_BYTES = 1048576, MAX_AST_NODES = 4096, MAX_AST_DEPTH = 64
export const MAX_FOLD_NESTING = 3, MAX_CAPS_SNAPSHOT = 256
/** Bounds the wire program so that the request, its decoded tree and the evaluation scratch fit the
 * interpreter's fixed arena. Untaken branches cost no scratch but still occupy the request. */
export const MAX_ENCODED_PROGRAM_BYTES = 32768
export const MAX_TX_INPUTS = 32, MAX_TX_REFS = 32, MAX_TX_OUTPUTS = 32
export const MAX_TX_TAKES = 32, MAX_TX_SIGNERS = 16, MAX_TX_IMPORTS = 8
export const MAX_TX_STATEMENTS = 16, MAX_TX_ACTS = 16, MAX_TX_ACCOUNTS = 64

export type Fields = readonly (readonly [string, Ty])[]
export type Ty =
  | { tag: 'bool' | 'u64' | 'u256' | 'bytes32' | 'outcome' }
  | { tag: 'bytes'; maxLen: number }
  | { tag: 'option'; inner: Ty }
  | { tag: 'vec'; elem: Ty; maxLen: number }
  | { tag: 'record'; fields: Fields }
  | { tag: 'variant'; cases: Fields }

export const Bool: Ty = { tag: 'bool' }, U64Ty: Ty = { tag: 'u64' }, U256Ty: Ty = { tag: 'u256' }
export const Bytes32Ty: Ty = { tag: 'bytes32' }, OutcomeTy: Ty = { tag: 'outcome' }
export const bytesTy = (maxLen: number): Ty => ({ tag: 'bytes', maxLen })
export const option = (inner: Ty): Ty => ({ tag: 'option', inner })
export const vec = (elem: Ty, maxLen: number): Ty => ({ tag: 'vec', elem, maxLen })
const ordered = (fields: Record<string, Ty>): Fields =>
  Object.entries(fields).sort(([a], [b]) => compareBytes(utf8(a), utf8(b)))
export const recordTy = (fields: Record<string, Ty>): Ty => ({ tag: 'record', fields: ordered(fields) })
export const variantTy = (cases: Record<string, Ty>): Ty => ({ tag: 'variant', cases: ordered(cases) })
export const UnitTy = recordTy({ _unit: Bool })
export const OwnershipView = variantTy({
  Immutable: UnitTy,
  OwnedByPredicate: recordTy({ checkOnInit: Bool, paramsDigest: Bytes32Ty, predicateRef: Bytes32Ty }),
  OwnedByPrincipal: Bytes32Ty,
  SharedByPredicate: recordTy({ domainIdHash: Bytes32Ty, paramsDigest: Bytes32Ty, predicateRef: Bytes32Ty }),
})
export const ProposedIdentityView = variantTy({ Fresh: UnitTy, Successor: U64Ty })
export const TargetView = variantTy({ Grant: U64Ty, Input: U64Ty, OutputInit: U64Ty, Revocation: U64Ty, Supply: U64Ty, Take: U64Ty })
export const ProvenanceView = recordTy({ createdTxId: Bytes32Ty, originDomainIdHash: Bytes32Ty, originLogId: Bytes32Ty })
const objectFields = {
  datumBytes: bytesTy(MAX_DATUM_BYTES), datumHash: Bytes32Ty, hasCapability: Bool, objectId: Bytes32Ty,
  ownership: OwnershipView, version: U64Ty,
}
export const ObjectView = recordTy({ ...objectFields, provenance: ProvenanceView })
export const OutputView = recordTy({ ...objectFields, identity: ProposedIdentityView })
/** A supply that a take makes something from or gives something back to. `unit`: that of a collection. */
export const SupplyView = recordTy({ resourceId: Bytes32Ty, unit: option(Bytes32Ty) })
/**
 * A take: so much of `resourceId`, from an account, a row that was laid or a supply, to somebody or back to a supply, on the word of `by`.
 * `laidHash` is that of the terms under which it lies there, as the transition has them; none for what lies free.
 */
export const TakeView = recordTy({
  amount: U256Ty, by: Bytes32Ty, from: variantTy({ Balance: Bytes32Ty, Row: recordTy({ owner: Bytes32Ty, rowId: Bytes32Ty }), Supply: SupplyView }),
  laidHash: option(Bytes32Ty), resourceId: Bytes32Ty, to: variantTy({ One: Bytes32Ty, Supply: SupplyView }),
})
/** A statement the intent names, every signature verified (`SignedStatement`). */
export const StatementView = recordTy({
  digest: Bytes32Ty, payload: bytesTy(MAX_DATUM_BYTES), signers: vec(Bytes32Ty, MAX_TX_SIGNERS), typeId: Bytes32Ty,
})
/** One exercised use of an `ActCap`: `holder` is the signer holding it, or none when a predicate does. */
export const ActView = recordTy({
  amount: U256Ty, boundDigest: option(Bytes32Ty), grantor: Bytes32Ty, holder: option(Bytes32Ty), scope: bytesTy(64), target: TargetView,
  targetObjectId: option(Bytes32Ty),
})
/**
 * One account the transition touches. `balance` is what it held before, and none where it is only paid into and is no guarded object's of this
 * transaction; `takenOut` and `paidIn` what takes take from it and add; `object` is the object read or consumed here whose account it is.
 */
export const AccountView = recordTy({ balance: option(U256Ty), object: option(Bytes32Ty), owner: Bytes32Ty, paidIn: U256Ty, resourceId: Bytes32Ty, takenOut: U256Ty })
/** What an import is called by (`importId`): its row without what the row says. */
export const ImportNameTy = recordTy({ row: variantTy({ Account: recordTy({ owner: Bytes32Ty, resourceId: Bytes32Ty, throughMs: U64Ty }),
  Object: recordTy({ objectId: Bytes32Ty, version: U64Ty }), Unused: recordTy({ actor: Bytes32Ty, importId: Bytes32Ty }) }),
  sourceDomainIdHash: Bytes32Ty, sourceLogId: Bytes32Ty })
/**
 * Something of another ledger (`LedgerImport`), as a committee attested it in the state `stateRoot` at
 * `throughMs` of that log. Only the predicate at `target` acts on it, and it must refuse an import it
 * does not act on, since the transition uses it up. Any committee can attest anything: a predicate
 * that acts on an import must require either `committee` or `configured`.
 */
export const ImportView = recordTy({ committee: Bytes32Ty, configured: Bool, importId: Bytes32Ty, row: variantTy({
  Account: recordTy({ balance: U256Ty, owner: Bytes32Ty, resourceId: Bytes32Ty }), Object: recordTy(objectFields),
  Unused: recordTy({ actor: Bytes32Ty, importId: Bytes32Ty }) }),
  sourceDomainIdHash: Bytes32Ty, sourceLogId: Bytes32Ty, stateRoot: Bytes32Ty, target: TargetView, throughMs: U64Ty })

export const contextTypes = {
  ctxTarget: TargetView, ctxInputs: vec(ObjectView, MAX_TX_INPUTS), ctxRefInputs: vec(ObjectView, MAX_TX_REFS),
  ctxOutputs: vec(OutputView, MAX_TX_OUTPUTS), ctxTakes: vec(TakeView, MAX_TX_TAKES),
  ctxSigners: vec(Bytes32Ty, MAX_TX_SIGNERS), ctxEffectiveTimeMs: U64Ty, ctxAuthorityCutMs: U64Ty,
  ctxLogId: Bytes32Ty, ctxDomainIdHash: Bytes32Ty, ctxTxId: Bytes32Ty, ctxPlanId: Bytes32Ty, ctxProgramRef: Bytes32Ty, ctxImports: vec(ImportView, MAX_TX_IMPORTS),
  ctxStatements: vec(StatementView, MAX_TX_STATEMENTS), ctxActs: vec(ActView, MAX_TX_ACTS),
  ctxAccounts: vec(AccountView, MAX_TX_ACCOUNTS),
}
type Binary = 'eq' | 'lt' | 'le' | 'and' | 'or' | 'addChecked' | 'subChecked' | 'mulChecked' | 'divFloor'
export type Expr =
  | { tag: 'litBool'; b: boolean }
  | { tag: 'litU64' | 'litU256'; n: bigint }
  | { tag: 'litBytes32'; b: Uint8Array }
  | { tag: 'litBytes'; b: Uint8Array; maxLen: number }
  | { tag: 'var'; idx: number }
  | { tag: 'letBind'; e1: Expr; body: Expr }
  | { tag: 'ite'; cond: Expr; thenE: Expr; elseE: Expr }
  | { tag: 'matchOption'; scrutinee: Expr; noneE: Expr; someBody: Expr }
  | { tag: 'matchVariant'; scrutinee: Expr; branches: readonly Expr[] }
  | { tag: 'noneOf'; innerTy: Ty }
  | { tag: 'someOf' | 'widenU64ToU256' | 'encodeCanonical'; e: Expr }
  | { tag: 'mkRecord'; ty: Ty; fields: readonly Expr[] }
  | { tag: 'getField'; recE: Expr; fieldIdx: number }
  | { tag: 'mkVariant'; variantTy: Ty; tagIdx: number; payloadE: Expr }
  | { tag: 'emptyVec'; elemTy: Ty; maxLen: number }
  | { tag: 'vecLen'; vecE: Expr }
  | { tag: 'vecGet'; vecE: Expr; idxE: Expr }
  | { tag: 'fold'; vecE: Expr; initE: Expr; stepBody: Expr }
  | { tag: Binary; a: Expr; b: Expr }
  | { tag: 'not'; a: Expr }
  | { tag: 'mulDivFloor'; a: Expr; b: Expr; denom: Expr }
  | { tag: 'sha256'; bytesE: Expr }
  | { tag: 'decodeDatum'; targetTy: Ty; bytesE: Expr }
  | { tag: keyof typeof contextTypes | 'ctxRedeemer' | 'accept' }
  | { tag: 'ctxHasCap'; principalE: Expr; capTagE: Expr }
  | { tag: 'reject'; code: number }

export interface Program { version: 1; datumTy: Ty; redeemerTy: Ty; body: Expr }
function requireType(ok: unknown, detail = 'type mismatch'): asserts ok {
  if (!ok) throw new TypeError('CRL: ' + detail)
}
function natural(n: number, max = 0xffffffff): number {
  requireType(Number.isInteger(n) && n >= 0 && n <= max, 'integer bounds')
  return n
}
/** What an operation costs besides its parts: one, and more for what takes a machine of 32 bits longer. */
export const stepCost = (tag: Expr['tag']): bigint => tag === 'mulChecked' ? 6n : tag === 'divFloor' ? 12n : tag === 'mulDivFloor' ? 16n : 1n
/** What hashing a block of 64 bytes costs. */
export const SHA_BLOCK_STEPS = 24n
function measure(t: Ty, depth = 0): { depth: number; size: number } {
  requireType(depth <= MAX_TYPE_DEPTH, 'type depth')
  switch (t.tag) {
    case 'outcome': requireType(depth === 0); return { depth, size: 0 }
    case 'bool': return { depth, size: 1 }
    case 'u64': return { depth, size: 9 }
    case 'u256': case 'bytes32': return { depth, size: 34 }
    case 'bytes':
      requireType(natural(t.maxLen, 4096) > 0)
      return { depth, size: 5 + t.maxLen }
    case 'option': case 'vec': {
      const m = measure(t.tag === 'option' ? t.inner : t.elem, depth + 1)
      if (t.tag === 'option') return { depth: m.depth, size: 3 + m.size }
      requireType(natural(t.maxLen, 256) > 0)
      const size = 5 + m.size * t.maxLen
      requireType(Number.isSafeInteger(size))
      return { depth: m.depth, size }
    }
    case 'record': case 'variant': {
      const fs = t.tag === 'record' ? t.fields : t.cases
      requireType(fs.length > 0 && fs.length <= 32)
      let previous: Uint8Array | undefined
      let maxDepth = depth, total = 0
      for (const [k, ty] of fs) {
        const name = utf8(k)
        requireType(!previous || compareBytes(previous, name) < 0, 'field order')
        previous = name
        const part = measure(ty, depth + 1)
        maxDepth = Math.max(maxDepth, part.depth)
        const size = 5 + name.length + part.size
        total = t.tag === 'record' ? total + size : Math.max(total, size)
        requireType(Number.isSafeInteger(total))
      }
      return { depth: maxDepth, size: 5 + total }
    }
    default: throw new TypeError('CRL: invalid type')
  }
}
export const typeDepth = (t: Ty) => measure(t).depth
export const maxSerializedSize = (t: Ty) => measure(t).size
export function checkType(t: Ty): Ty {
  requireType(maxSerializedSize(t) <= MAX_SERIALIZED_TYPE_BYTES, 'type expansion')
  return t
}
export function isValueTy(t: Ty): boolean {
  if (t.tag === 'outcome') return false
  try { measure(t); return true } catch { return false }
}
function value(t: Ty): Ty {
  requireType(t.tag !== 'outcome', 'outcome used as data')
  return t
}
/** Types of one tag alone are the same by it; encoding both to compare them was most of a check's time. */
const PLAIN: ReadonlySet<Ty['tag']> = new Set(['outcome', 'bool', 'u64', 'u256', 'bytes32'])
function same(a: Ty, b: Ty): Ty {
  if (a === b || (a.tag === b.tag && PLAIN.has(a.tag))) return a
  requireType(a.tag === b.tag && equalBytes(encodeLedgerCbor(toCbor(a)), encodeLedgerCbor(toCbor(b))))
  return a
}
export interface ProgramBounds {
  maxSteps: bigint
  maxScratchBytes: number
  nodes: number
  depth: number
  foldNesting: number
}
interface Analysis { ty: Ty; steps: bigint; scratch: number }
const max = (x: bigint, y: bigint) => x > y ? x : y

/** Structural typing and worst-case costs share the same binder traversal. */
function analyze(p: Program, root: Expr, initial: readonly Ty[]) {
  let nodes = 0, depth = 0, foldNesting = 0
  function visit(e: Expr, env: readonly Ty[], level: number, folds: number): Analysis {
    depth = Math.max(depth, level)
    foldNesting = Math.max(foldNesting, folds)
    requireType(++nodes <= MAX_AST_NODES && level <= MAX_AST_DEPTH && folds <= MAX_FOLD_NESTING, 'AST bounds')
    const child = (x: Expr, bindings: Ty[] = []) => visit(x, [...bindings, ...env], level + 1, folds)
    const result = (ty: Ty, args: Analysis[] = [], extra = 0n, allocation = 0): Analysis => ({
      ty, steps: args.reduce((s, a) => s + a.steps, 1n + extra),
      scratch: 32 + allocation + args.reduce((s, a) => s + a.scratch, 0),
    })
    function branch(test: Analysis, arms: Analysis[]) {
      const ty = arms[0]!.ty
      for (const arm of arms) same(arm.ty, ty)
      return result(ty, [test], arms.reduce((s, a) => max(s, a.steps), 0n), Math.max(...arms.map(a => a.scratch)))
    }
    switch (e.tag) {
      case 'litBool': requireType(typeof e.b === 'boolean'); return result(Bool)
      case 'litU64': checkedUint(e.n); return result(U64Ty)
      case 'litU256': checkedU256(e.n); return result(U256Ty)
      case 'litBytes32': fixedBytes(e.b); return result(Bytes32Ty)
      case 'litBytes':
        requireType(e.b instanceof Uint8Array && e.b.length <= e.maxLen)
        return result(checkType(bytesTy(e.maxLen)))
      case 'var': {
        const t = env[natural(e.idx)]
        requireType(t, 'unbound variable')
        return result(value(t))
      }
      case 'letBind': {
        const a = child(e.e1), b = child(e.body, [value(a.ty)])
        return result(b.ty, [a, b])
      }
      case 'ite': {
        const c = child(e.cond)
        same(c.ty, Bool)
        return branch(c, [child(e.thenE), child(e.elseE)])
      }
      case 'matchOption': {
        const s = child(e.scrutinee)
        requireType(s.ty.tag === 'option')
        return branch(s, [child(e.noneE), child(e.someBody, [s.ty.inner])])
      }
      case 'matchVariant': {
        const s = child(e.scrutinee)
        requireType(s.ty.tag === 'variant' && s.ty.cases.length === e.branches.length)
        return branch(s, s.ty.cases.map(([, t], i) => child(e.branches[i]!, [t])))
      }
      case 'noneOf': return result(checkType(option(e.innerTy)))
      case 'someOf': {
        const a = child(e.e)
        return result(checkType(option(value(a.ty))), [a])
      }
      case 'mkRecord': {
        checkType(e.ty)
        requireType(e.ty.tag === 'record' && e.fields.length === e.ty.fields.length)
        const fields = e.ty.fields.map(([, t], i) => {
          const a = child(e.fields[i]!)
          same(t, a.ty)
          return a
        })
        return result(e.ty, fields, 0n, maxSerializedSize(e.ty))
      }
      case 'getField': {
        const a = child(e.recE)
        requireType(a.ty.tag === 'record')
        const f = a.ty.fields[natural(e.fieldIdx)]
        requireType(f)
        return result(f[1], [a])
      }
      case 'mkVariant': {
        checkType(e.variantTy)
        requireType(e.variantTy.tag === 'variant')
        const c = e.variantTy.cases[natural(e.tagIdx)]
        requireType(c)
        const a = child(e.payloadE)
        same(a.ty, c[1])
        return result(e.variantTy, [a])
      }
      case 'emptyVec': return result(checkType(vec(e.elemTy, e.maxLen)))
      case 'vecLen': case 'vecGet': case 'fold': {
        const v = child(e.vecE)
        requireType(v.ty.tag === 'vec')
        if (e.tag === 'vecLen') return result(U64Ty, [v])
        if (e.tag === 'vecGet') {
          const i = child(e.idxE)
          same(i.ty, U64Ty)
          return result(checkType(option(v.ty.elem)), [v, i])
        }
        const init = child(e.initE)
        const step = visit(e.stepBody, [v.ty.elem, value(init.ty), ...env], level + 1, folds + 1)
        same(step.ty, init.ty)
        // Each iteration reuses the step arena, keeping just the next accumulator.
        return result(init.ty, [v, init], BigInt(v.ty.maxLen) * (2n + step.steps), step.scratch + maxSerializedSize(init.ty))
      }
      case 'not': {
        const a = child(e.a)
        return result(same(a.ty, Bool), [a])
      }
      case 'widenU64ToU256': {
        const a = child(e.e)
        same(a.ty, U64Ty)
        return result(U256Ty, [a])
      }
      case 'and': case 'or': case 'eq': case 'le': case 'lt': case 'mulDivFloor':
      case 'addChecked': case 'subChecked': case 'mulChecked': case 'divFloor': {
        const a = child(e.a), b = child(e.b)
        const t = value(same(a.ty, b.ty))
        if (e.tag === 'eq') return result(Bool, [a, b], BigInt(maxSerializedSize(t)))
        if (e.tag === 'and' || e.tag === 'or') return result(same(t, Bool), [a, b])
        requireType(t.tag === 'u64' || t.tag === 'u256')
        if (e.tag === 'lt' || e.tag === 'le') return result(Bool, [a, b])
        if (e.tag === 'mulDivFloor') {
          const d = child(e.denom)
          same(t, d.ty)
          return result(option(t), [a, b, d], stepCost(e.tag) - 1n)
        }
        return result(option(t), [a, b], stepCost(e.tag) - 1n)
      }
      case 'sha256': case 'decodeDatum': {
        const a = child(e.bytesE)
        if (e.tag === 'sha256') {
          if (a.ty.tag !== 'bytes' && a.ty.tag !== 'bytes32') throw new Error('CRL_TYPE_ERROR')
          const blocks = a.ty.tag === 'bytes' ? Math.ceil(a.ty.maxLen / 64) + 1 : 1
          return result(Bytes32Ty, [a], SHA_BLOCK_STEPS * BigInt(blocks))
        }
        if (a.ty.tag !== 'bytes') throw new Error('CRL_TYPE_ERROR')
        const size = maxSerializedSize(value(checkType(e.targetTy)))
        requireType(size <= MAX_DATUM_BYTES)
        return result(checkType(option(e.targetTy)), [a], BigInt(a.ty.maxLen) * 2n, size)
      }
      case 'encodeCanonical': {
        const a = child(e.e), size = maxSerializedSize(value(a.ty))
        requireType(size <= MAX_ENCODE_CANONICAL_BYTES)
        return result(bytesTy(size), [a], BigInt(size), size)
      }
      case 'ctxHasCap': {
        const a = child(e.principalE), b = child(e.capTagE)
        same(a.ty, Bytes32Ty); same(b.ty, bytesTy(64))
        return result(Bool, [a, b], BigInt(MAX_CAPS_SNAPSHOT))
      }
      case 'ctxRedeemer': return result(p.redeemerTy)
      case 'reject': natural(e.code); return result(OutcomeTy)
      case 'accept': return result(OutcomeTy)
      default:
        requireType(Object.hasOwn(contextTypes, e.tag), 'unknown opcode')
        return result(contextTypes[e.tag])
    }
  }
  const { ty, steps, scratch } = visit(root, initial, 1, 0)
  return { ty, bounds: { nodes, depth, foldNesting, maxSteps: steps, maxScratchBytes: scratch } }
}

export function checkExpr(env: readonly Ty[], p: Program, expr: Expr): Ty {
  return analyze(p, expr, env).ty
}
export function checkProgram(p: Program): ProgramBounds { return checkedProgram(p).bounds }
/** What the check found, and the bytes it measured. */
function checkedProgram(p: Program): { bounds: ProgramBounds; wire: Uint8Array } {
  requireType(p.version === 1, 'version')
  value(checkType(p.datumTy)); value(checkType(p.redeemerTy))
  const { ty, bounds } = analyze(p, p.body, [p.redeemerTy, p.datumTy])
  same(ty, OutcomeTy)
  requireType(bounds.maxScratchBytes <= MAX_SCRATCH_BYTES, 'scratch limit')
  const wire = wireProgram(p)
  requireType(wire.length <= MAX_ENCODED_PROGRAM_BYTES, 'program size')
  return { bounds, wire }
}
export const staticMaxScratchBytes = (p: Program) => checkProgram(p).maxScratchBytes
export function staticMaxSteps(p: Program): bigint
export function staticMaxSteps(env: readonly Ty[], p: Program, expr: Expr): bigint
export function staticMaxSteps(a: Program | readonly Ty[], p?: Program, e?: Expr): bigint {
  if ('body' in a) return checkProgram(a).maxSteps
  return analyze(p!, e!, a).bounds.maxSteps
}

// Prefix instruction stream keeps even a depth-64 expression within CBOR's nesting cap.
// Child expressions follow their parent, in constructor argument order.
const operands: Record<Expr['tag'], readonly string[]> = {
  litBool: ['b'], litU64: ['n'], litU256: ['n'], litBytes32: ['b'], litBytes: ['b', 'maxLen'],
  var: ['idx'], letBind: ['e1', 'body'], ite: ['cond', 'thenE', 'elseE'],
  matchOption: ['scrutinee', 'noneE', 'someBody'], matchVariant: ['scrutinee', 'branches'],
  noneOf: ['innerTy'], someOf: ['e'], mkRecord: ['ty', 'fields'], getField: ['recE', 'fieldIdx'],
  mkVariant: ['variantTy', 'tagIdx', 'payloadE'], emptyVec: ['elemTy', 'maxLen'],
  vecLen: ['vecE'], vecGet: ['vecE', 'idxE'], fold: ['vecE', 'initE', 'stepBody'],
  eq: ['a', 'b'], lt: ['a', 'b'], le: ['a', 'b'], not: ['a'], and: ['a', 'b'], or: ['a', 'b'],
  addChecked: ['a', 'b'], subChecked: ['a', 'b'], mulChecked: ['a', 'b'], divFloor: ['a', 'b'],
  mulDivFloor: ['a', 'b', 'denom'], widenU64ToU256: ['e'], sha256: ['bytesE'],
  encodeCanonical: ['e'], decodeDatum: ['targetTy', 'bytesE'], ctxHasCap: ['principalE', 'capTagE'],
  ctxTarget: [], ctxRedeemer: [], ctxInputs: [], ctxRefInputs: [], ctxOutputs: [], ctxTakes: [],
  ctxSigners: [], ctxEffectiveTimeMs: [], ctxAuthorityCutMs: [], ctxLogId: [], ctxDomainIdHash: [],
  ctxTxId: [], ctxPlanId: [], ctxProgramRef: [], ctxImports: [], ctxStatements: [], ctxActs: [], ctxAccounts: [], accept: [], reject: ['code'],
}
function writeExpr(e: Expr, stream: CborVal[]) {
  stream.push(text(e.tag))
  for (const key of operands[e.tag]) {
    const item: unknown = Reflect.get(e, key)
    if (key === 'fields' || key === 'branches') {
      const children = item as readonly Expr[]
      stream.push(toCbor(children.length))
      for (const x of children) writeExpr(x, stream)
    } else if (e.tag === 'litU256') stream.push(bytes(u256ToBytes(e.n)))
    else if (key === 'ty' || key.endsWith('Ty') || typeof item !== 'object' || item instanceof Uint8Array) {
      stream.push(toCbor(item))
    } else writeExpr(item as Expr, stream)
  }
}
export function encodeProgram(p: Program): Uint8Array {
  return checkedProgram(p).wire
}
function wireProgram(p: Program): Uint8Array {
  const stream: CborVal[] = []
  writeExpr(p.body, stream)
  return encodeLedgerCbor(array([text('chronolog-crl-ast/v2'), toCbor(p.version),
    toCbor(p.datumTy), toCbor(p.redeemerTy), array(stream)]))
}
function readType(v: CborVal): Ty {
  const r = asRecord(v)
  const tag = expectTag(r.tag, 'text').value
  const len = () => natural(Number(expectTag(r.maxLen, 'uint').value))
  function fields(key: string): Fields {
    return expectTag(r[key], 'array').items.map(pair => {
      const [k, t] = expectTag(pair, 'array').items
      return [expectTag(k, 'text').value, readType(t!)] as const
    })
  }
  switch (tag) {
    case 'bool': case 'bytes32': case 'u64': case 'u256': case 'outcome': return { tag }
    case 'bytes': return bytesTy(len())
    case 'option': return option(readType(r.inner!))
    case 'record': return { tag, fields: fields('fields') }
    case 'variant': return { tag, cases: fields('cases') }
    case 'vec': return vec(readType(r.elem!), len())
    default: throw new TypeError('invalid CRL type')
  }
}
export function decodeProgram(data: Uint8Array): Program {
  const [fmt, version, datum, redeemer, body] = expectTag(decodeLedgerCbor(data), 'array').items
  requireType(expectTag(fmt, 'text').value === 'chronolog-crl-ast/v2' && expectTag(version, 'uint').value === 1n)
  const stream = expectTag(body, 'array').items
  let i = 0, count = 0
  const index = () => natural(Number(expectTag(stream[i++], 'uint').value))
  function read(depth: number): Expr {
    requireType(depth <= MAX_AST_DEPTH && ++count <= MAX_AST_NODES)
    const tag = expectTag(stream[i++], 'text').value
    requireType(Object.hasOwn(operands, tag))
    const result: Record<string, unknown> = { tag }
    for (const key of operands[tag as Expr['tag']]) {
      if (key === 'fields' || key === 'branches') {
        result[key] = Array.from({ length: natural(index(), 32) }, () => read(depth + 1))
      } else if (key === 'ty' || key.endsWith('Ty')) result[key] = readType(stream[i++]!)
      else if (key === 'n') result[key] = tag === 'litU64' ? expectTag(stream[i++], 'uint').value
        : bytesToU256(expectTag(stream[i++], 'bytes').value)
      else if (key === 'b' && tag.startsWith('lit')) result[key] = tag === 'litBool'
        ? expectTag(stream[i++], 'bool').value : expectTag(stream[i++], 'bytes').value
      else if (['code', 'maxLen', 'idx', 'fieldIdx', 'tagIdx'].includes(key)) result[key] = index()
      else result[key] = read(depth + 1)
    }
    return result as Expr
  }
  const p: Program = { version: 1, datumTy: readType(datum!), redeemerTy: readType(redeemer!), body: read(1) }
  requireType(i === stream.length && equalBytes(data, encodeProgram(p)), 'noncanonical program')
  return p
}

/** Chronolog CAS leaf containing the program and an empty link list. */
export function programRef(p: Program): CasRef {
  const node = encodeLedgerCbor(array([bytes(encodeProgram(p)), array([])]))
  return ['cas', sha256(concatBytes(encodeUtf8LenPrefixed('chronolog/cas/v1'), Uint8Array.of(0), node))]
}

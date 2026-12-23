import { equalBytes, encodeLedgerCbor, IMPORT, OBJECT_PRINCIPAL, toCbor, utf8 } from '@chronolog-ledger/core'
import {
  Bool, Bytes32Ty, bytesTy, checkProgram, contextTypes, ImportNameTy, maxSerializedSize, option, OutcomeTy, programRef, recordTy, U256Ty, U64Ty,
  type Expr, type Program, type Ty,
} from '@chronolog-ledger/crl-ref'

/**
 * A typed builder for CRL predicates. Binders are functions and fields have names, so a module never
 * counts de Bruijn indices; the result is an ordinary `Program`, checked when it is built.
 */
export class Term {
  /** `emit` receives the number of binders in scope where the term is placed. */
  constructor(readonly ty: Ty, readonly emit: (scope: number) => Expr) {}

  get(name: string): Term {
    if (this.ty.tag !== 'record') throw new TypeError('CRL: get on ' + this.ty.tag)
    const fieldIdx = this.ty.fields.findIndex(([k]) => k === name)
    if (fieldIdx < 0) throw new TypeError('CRL: no field ' + name)
    return new Term(this.ty.fields[fieldIdx]![1], s => ({ tag: 'getField', recE: this.emit(s), fieldIdx }))
  }
  eq(other: Term): Term { return binary('eq', Bool, this, other) }
  ne(other: Term): Term { return not(this.eq(other)) }
  lt(other: Term): Term { return binary('lt', Bool, this, other) }
  le(other: Term): Term { return binary('le', Bool, this, other) }
  /** Checked arithmetic: none on overflow, underflow or division by zero. */
  add(other: Term): Term { return binary('addChecked', option(this.ty), this, other) }
  sub(other: Term): Term { return binary('subChecked', option(this.ty), this, other) }
  mul(other: Term): Term { return binary('mulChecked', option(this.ty), this, other) }
  div(other: Term): Term { return binary('divFloor', option(this.ty), this, other) }

  /** `this * by / over`, rounded down, over the exact product: none when `over` is 0 or the result does not fit. */
  mulDiv(by: Term, over: Term): Term {
    if (!sameType(this.ty, by.ty) || !sameType(this.ty, over.ty)) throw new TypeError('CRL: mulDiv of ' + this.ty.tag)
    return new Term(option(this.ty), s => ({ tag: 'mulDivFloor', a: this.emit(s), b: by.emit(s), denom: over.emit(s) }))
  }

  /** The value of an option, or `none`. */
  match(none: Term, some: (value: Term) => Term): Term {
    if (this.ty.tag !== 'option') throw new TypeError('CRL: match on ' + this.ty.tag)
    const inner = this.ty.inner
    return new Term(none.ty, s => ({ tag: 'matchOption', scrutinee: this.emit(s), noneE: none.emit(s), someBody: some(bound(inner, s)).emit(s + 1) }))
  }
  is(value: Term): Term { return this.match(no, x => x.eq(value)) }
  isNone(): Term { return this.match(yes, () => no) }
  /** Whether the option holds a value `test` accepts. */
  has(test: (value: Term) => Term): Term { return this.match(no, test) }
  /** One branch per case of a variant; `otherwise` covers the cases left out. */
  cases(branches: Readonly<Record<string, (payload: Term) => Term>>, otherwise?: Term): Term {
    if (this.ty.tag !== 'variant') throw new TypeError('CRL: cases on ' + this.ty.tag)
    const all = this.ty.cases
    for (const k of Object.keys(branches)) if (!all.some(([n]) => n === k)) throw new TypeError('CRL: no case ' + k)
    const arm = (name: string, ty: Ty, s: number): Expr => {
      const branch = branches[name]
      if (!branch && !otherwise) throw new TypeError('CRL: missing case ' + name)
      return (branch ? branch(bound(ty, s)) : otherwise!).emit(s + 1)
    }
    const first = Object.values(branches)[0]
    const ty = otherwise?.ty ?? first!(new Term(all.find(([n]) => n === Object.keys(branches)[0])![1], () => ({ tag: 'litBool', b: false }))).ty
    return new Term(ty, s => ({ tag: 'matchVariant', scrutinee: this.emit(s), branches: all.map(([name, t]) => arm(name, t, s)) }))
  }

  private elem(): Ty {
    if (this.ty.tag !== 'vec') throw new TypeError('CRL: vector expected, found ' + this.ty.tag)
    return this.ty.elem
  }
  length(): Term { this.elem(); return new Term(U64Ty, s => ({ tag: 'vecLen', vecE: this.emit(s) })) }
  at(index: Term): Term { return new Term(option(this.elem()), s => ({ tag: 'vecGet', vecE: this.emit(s), idxE: index.emit(s) })) }
  fold(init: Term, step: (element: Term, accumulator: Term) => Term): Term {
    const elem = this.elem()
    return new Term(init.ty, s => ({ tag: 'fold', vecE: this.emit(s), initE: init.emit(s),
      stepBody: step(new Term(elem, d => ({ tag: 'var', idx: d - 1 - (s + 1) })), new Term(init.ty, d => ({ tag: 'var', idx: d - 1 - s }))).emit(s + 2) }))
  }
  any(test: (element: Term) => Term): Term { return this.fold(no, (x, found) => or(found, test(x))) }
  every(test: (element: Term) => Term): Term { return this.fold(yes, (x, held) => and(held, test(x))) }
  contains(value: Term): Term { return this.any(x => x.eq(value)) }

  /** Decode canonical bytes as `ty`: none when they are not of it. */
  decode(ty: Ty): Term { return new Term(option(ty), s => ({ tag: 'decodeDatum', targetTy: ty, bytesE: this.emit(s) })) }
  sha256(): Term { return new Term(Bytes32Ty, s => ({ tag: 'sha256', bytesE: this.emit(s) })) }
  /** A u64 as a u256. */
  wide(): Term { return new Term(U256Ty, s => ({ tag: 'widenU64ToU256', e: this.emit(s) })) }
  /** Evaluate once and use the value under `body`. */
  let(body: (value: Term) => Term): Term {
    const probe = body(new Term(this.ty, () => ({ tag: 'litBool', b: false })))
    return new Term(probe.ty, s => ({ tag: 'letBind', e1: this.emit(s), body: body(bound(this.ty, s)).emit(s + 1) }))
  }
}
/** The variable a binder introduces at scope `at`. */
const bound = (ty: Ty, at: number) => new Term(ty, s => ({ tag: 'var', idx: s - 1 - at }))
type BinaryTag = 'eq' | 'lt' | 'le' | 'and' | 'or' | 'addChecked' | 'subChecked' | 'mulChecked' | 'divFloor'
const sameType = (a: Ty, b: Ty) => equalBytes(encodeLedgerCbor(toCbor(a)), encodeLedgerCbor(toCbor(b)))
function binary(tag: BinaryTag, ty: Ty, a: Term, b: Term): Term {
  if (!sameType(a.ty, b.ty)) throw new TypeError(`CRL: ${tag} of ${a.ty.tag} and ${b.ty.tag}`)
  return new Term(ty, s => ({ tag, a: a.emit(s), b: b.emit(s) }))
}
export const yes = new Term(Bool, () => ({ tag: 'litBool', b: true }))
export const no = new Term(Bool, () => ({ tag: 'litBool', b: false }))
export const u64 = (n: bigint) => new Term(U64Ty, () => ({ tag: 'litU64', n }))
export const u256 = (n: bigint) => new Term(U256Ty, () => ({ tag: 'litU256', n }))
export const id = (b: Uint8Array) => new Term(Bytes32Ty, () => ({ tag: 'litBytes32', b }))
/** Text as bytes of a declared maximum length (scopes and roles use 64). */
export const label = (s: string, maxLen = 64) => new Term(bytesTy(maxLen), () => ({ tag: 'litBytes', b: utf8(s), maxLen }))
export const not = (a: Term) => new Term(Bool, s => ({ tag: 'not', a: a.emit(s) }))
export const and = (...xs: Term[]) => xs.reduceRight((b, a) => binary('and', Bool, a, b))
export const or = (...xs: Term[]) => xs.reduceRight((b, a) => binary('or', Bool, a, b))
export const when = (cond: Term, then: Term, otherwise: Term) =>
  new Term(then.ty, s => ({ tag: 'ite', cond: cond.emit(s), thenE: then.emit(s), elseE: otherwise.emit(s) }))
export const accept = new Term(OutcomeTy, () => ({ tag: 'accept' }))
export const reject = (code: number) => new Term(OutcomeTy, () => ({ tag: 'reject', code }))
/** Accept when every rule holds; otherwise refuse with the first broken rule's code. */
export const rules = (...checks: readonly (readonly [Term, number])[]) =>
  checks.reduceRight((rest, [cond, code]) => when(cond, rest, reject(code)), accept)

const fromContext = (tag: keyof typeof contextTypes) => new Term(contextTypes[tag], () => ({ tag }))
/** What the kernel tells a predicate about the transition (Spec 04). */
export const tx = {
  target: fromContext('ctxTarget'), inputs: fromContext('ctxInputs'), refs: fromContext('ctxRefInputs'), outputs: fromContext('ctxOutputs'),
  deltas: fromContext('ctxResourceDeltas'), signers: fromContext('ctxSigners'), now: fromContext('ctxEffectiveTimeMs'),
  authorityCut: fromContext('ctxAuthorityCutMs'), logId: fromContext('ctxLogId'), domain: fromContext('ctxDomainIdHash'), id: fromContext('ctxTxId'), plan: fromContext('ctxPlanId'),
  /** The digest of this very predicate. */
  self: fromContext('ctxProgramRef'), imports: fromContext('ctxImports'), statements: fromContext('ctxStatements'), acts: fromContext('ctxActs'),
  /** The accounts the transition touches; the first are those withdrawn from, so `Withdrawal: i` judges `tx.accounts.at(i)`. `Grant: i` judges the capability of `tx.outputs.at(i)`. */
  accounts: fromContext('ctxAccounts'),
  /** Whether `principal` signed the transition, or a statement it names, and has the role on the log now. False for a role the binding does not name. */
  hasRole: (principal: Term, role: Term | string) => new Term(Bool, s => ({ tag: 'ctxHasCap', principalE: principal.emit(s), capTagE: (typeof role === 'string' ? label(role) : role).emit(s) })),
} as const

/** Branches of `tx.target.cases` for all that is done with an object or in its name: spending it, drawing on its accounts, granting and revoking. */
export const inItsName = (judged: Term) => ({ Input: () => judged, Withdrawal: () => judged, Grant: () => judged, Revocation: () => judged })
export const signedBy = (principal: Term) => tx.signers.contains(principal)
/** `principal` signed, or someone used an `ActCap` that `principal` granted for `scope` on `target` and `amount`. */
export const actsFor = (principal: Term, scope: string, amount: Term, bound: Term) => or(signedBy(principal), tx.acts.any(a => and(
  a.get('grantor').eq(principal), a.get('scope').eq(label(scope)), a.get('target').eq(tx.target), a.get('amount').eq(amount),
  a.get('boundDigest').match(yes, d => d.eq(bound)))))
/**
 * No output is allocated to an input: all that is paid here is a gift. A guard that counts what comes into an
 * account asks for this, or it would count what another guard's object owes there (Spec 03 §2.4).
 */
export const settlesNothing = tx.outputs.every(o => o.get('allocatedTo').isNone())
/** Whether an output belongs to `owner` alone and carries no capability. */
export const paysTo = (output: Term, owner: Term) => and(not(output.get('hasCapability')), output.get('ownership').cases({ OwnedByPrincipal: p => p.eq(owner) }, no))
/** Whether an object or output holds exactly one resource entry, `asset`. */
export const holdsExactly = (object: Term, asset: Term) =>
  and(object.get('resources').length().eq(u64(1n)), object.get('resources').at(u64(0n)).is(asset))
/** At least one output is allocated to input `index`, and every one that is passes `test`. */
export const allocated = (index: Term, test: (output: Term) => Term) => and(
  tx.outputs.any(o => o.get('allocatedTo').is(index)), tx.outputs.every(o => or(not(o.get('allocatedTo').is(index)), test(o))))

/** The object the predicate guards, as it is consumed at input `index`. */
export const self = (index: Term, test: (object: Term) => Term) => tx.inputs.at(index).has(test)
/** Whether `output` continues input `index` under the same guard and terms, with one asset and no capability. How much it holds is for the caller to judge. */
export const continues = (output: Term, index: Term) => and(not(output.get('hasCapability')), output.get('resources').length().eq(u64(1n)),
  output.get('identity').cases({ Successor: i => i.eq(index) }, no),
  self(index, o => and(o.get('ownership').eq(output.get('ownership')), o.get('datumHash').eq(output.get('datumHash')))))
/** A record of `ty` made of these fields. */
export function recordOf(ty: Ty, fields: Readonly<Record<string, Term>>): Term {
  if (ty.tag !== 'record' || Object.keys(fields).length !== ty.fields.length) throw new TypeError('CRL: recordOf fields')
  const terms = ty.fields.map(([name, t]) => typed(fields[name], t, name))
  return new Term(ty, s => ({ tag: 'mkRecord', ty, fields: terms.map(x => x.emit(s)) }))
}
/** One case of a variant. */
export function variantOf(ty: Ty, name: string, payload: Term): Term {
  const tagIdx = ty.tag === 'variant' ? ty.cases.findIndex(([k]) => k === name) : -1
  if (ty.tag !== 'variant' || tagIdx < 0) throw new TypeError('CRL: no case ' + name)
  const value = typed(payload, ty.cases[tagIdx]![1], name)
  return new Term(ty, s => ({ tag: 'mkVariant', variantTy: ty, tagIdx, payloadE: value.emit(s) }))
}
function typed(x: Term | undefined, ty: Ty, name: string): Term {
  if (!x || !sameType(x.ty, ty)) throw new TypeError('CRL: type of ' + name)
  return x
}
export const someOf = (value: Term) => new Term(option(value.ty), s => ({ tag: 'someOf', e: value.emit(s) }))
export const noneOf = (innerTy: Ty) => new Term(option(innerTy), () => ({ tag: 'noneOf', innerTy }))
/** The SHA-256 of a value's canonical encoding. */
export const digestOf = (value: Term) => new Term(bytesTy(maxSerializedSize(value.ty)), s => ({ tag: 'encodeCanonical', e: value.emit(s) })).sha256()
const ObjectPrincipalTy = recordTy({ [OBJECT_PRINCIPAL]: Bytes32Ty })
/** The owner of the accounts of the object `objectId` names (`objectPrincipal`), to require a payment into them by. */
export const principalOf = (objectId: Term) => digestOf(recordOf(ObjectPrincipalTy, { [OBJECT_PRINCIPAL]: objectId }))
const ImportIdTy = recordTy({ [IMPORT]: ImportNameTy })
/** The `importId` of version 0 of an object of a ledger, such as a message, which has no other version. */
export const objectImportId = (sourceLogId: Term, sourceDomainIdHash: Term, objectId: Term) => {
  const rowTy = (ImportNameTy as Extract<Ty, { tag: 'record' }>).fields.find(([k]) => k === 'row')![1]
  const nameTy = (rowTy as Extract<Ty, { tag: 'variant' }>).cases.find(([k]) => k === 'Object')![1]
  return digestOf(recordOf(ImportIdTy, { [IMPORT]: recordOf(ImportNameTy, { sourceLogId, sourceDomainIdHash,
    row: variantOf(rowTy, 'Object', recordOf(nameTy, { objectId, version: u64(0n) })) }) }))
}
/**
 * The sum of `of` over a vector, or none if a u256 cannot hold it. Amounts of one asset never come to that, as a ledger has less than 2^128 of each, and
 * so nobody's way out closes by it. Shares, weights and what somebody only claims can.
 */
export const total = (xs: Term, of: (x: Term) => Term) => xs.fold(someOf(u256(0n)), (x, sum) => sum.match(noneOf(U256Ty), n => n.add(of(x))))
/** How many of a vector `test` holds for, beside `from`. None is long enough for that to run out. */
export const count = (xs: Term, test: (x: Term) => Term, from = u64(0n)) => xs.fold(from, (x, n) => when(test(x), n.add(u64(1n)).match(n, more => more), n))
/** How much an object or output holds of a resource: 0 when none. */
export const held = (object: Term, resource: Term) =>
  object.get('resources').fold(u256(0n), (r, n) => when(r.get('resourceId').eq(resource), r.get('amount'), n))

/** A checked program: `body` receives the guarded object's datum and the redeemer. */
export function predicate(datumTy: Ty, redeemerTy: Ty, body: (datum: Term, redeemer: Term) => Term): { program: Program; ref: ReturnType<typeof programRef> } {
  const program: Program = { version: 1, datumTy, redeemerTy, body: body(bound(datumTy, 0), bound(redeemerTy, 1)).emit(2) }
  checkProgram(program)
  return { program, ref: programRef(program) }
}

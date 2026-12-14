import {
  asRecord, bytesToU256, decodeLedgerCbor, expectTag, fixedBytes, utf8,
  type EscrowDatum, type EscrowRedeemer,
} from '@chronolog-ledger/core'
import {
  Bool, Bytes32Ty, U64Ty, U256Ty, UnitTy, option, programRef, recordTy, variantTy,
  type Expr, type Program,
} from '@chronolog-ledger/crl-ref'
import { decodeDatum } from '@chronolog-ledger/crl-ref'

const datumFields = {
  agreementDigest: Bytes32Ty, amount: U256Ty, arbiter: option(Bytes32Ty), buyer: Bytes32Ty,
  deadlineMs: U64Ty, resourceId: Bytes32Ty, seller: Bytes32Ty,
}
export const EscrowDatumTy = recordTy(datumFields)
export const EscrowRedeemerTy = variantTy({
  Init: UnitTy, Refund: UnitTy, Release: recordTy({ agreementSignedByBoth: Bool }),
})
export const BilateralAgreementDatumTy = recordTy({
  ...datumFields, domainIdHash: Bytes32Ty, logId: Bytes32Ty, signedByBuyer: Bool, signedBySeller: Bool,
})

export function decodeEscrowDatum(data: Uint8Array): EscrowDatum {
  if (!decodeDatum(EscrowDatumTy, data)) throw new TypeError('invalid escrow datum')
  const d = asRecord(decodeLedgerCbor(data))
  const id = (k: string) => fixedBytes(expectTag(d[k], 'bytes').value)
  return {
    agreementDigest: id('agreementDigest'), buyer: id('buyer'), seller: id('seller'),
    arbiter: d.arbiter?.tag === 'null' ? null : expectTag(expectTag(d.arbiter, 'array').items[1], 'bytes').value,
    amount: bytesToU256(id('amount')), deadlineMs: expectTag(d.deadlineMs, 'uint').value, resourceId: id('resourceId'),
  }
}
export function decodeEscrowRedeemer(data: Uint8Array): EscrowRedeemer {
  const v = decodeDatum(EscrowRedeemerTy, data)
  if (v?.tag !== 'variant') throw new TypeError('invalid escrow redeemer')
  if (v.name === 'Init' || v.name === 'Refund') return { kind: v.name }
  const b = v.payload.tag === 'record' && v.payload.fields[0]
  if (!b || b.tag !== 'bool') throw new TypeError('invalid release')
  return { kind: 'Release', agreementSignedByBoth: b.b }
}

export const ESCROW_ERRORS: Readonly<Record<number, string>> = {
  1001: 'escrow:wrong_target_mode', 1002: 'escrow:invalid_init_params',
  1003: 'escrow:agreement_unverified', 1004: 'escrow:invalid_escrow_output',
  1005: 'escrow:expired', 1006: 'escrow:release_unauthorized',
  1007: 'escrow:refund_unauthorized_or_early', 1008: 'escrow:restricted_shape_violation',
  1009: 'escrow:encumbered_payout_rejected', 1010: 'escrow:exact_payout_mismatch',
}

// First-order builders. Indices always refer to the current de Bruijn environment.
const variable = (idx: number): Expr => ({ tag: 'var', idx })
const field = (recE: Expr, fieldIdx: number): Expr => ({ tag: 'getField', recE, fieldIdx })
const at = (idx: number, fieldIdx: number) => field(variable(idx), fieldIdx)
const lit = (n: bigint): Expr => ({ tag: 'litU64', n })
const no: Expr = { tag: 'litBool', b: false }
const now: Expr = { tag: 'ctxEffectiveTimeMs' }
const outputs: Expr = { tag: 'ctxOutputs' }
const accept: Expr = { tag: 'accept' }
const reject = (code: number): Expr => ({ tag: 'reject', code })
const eq = (a: Expr, b: Expr): Expr => ({ tag: 'eq', a, b })
const not = (a: Expr): Expr => ({ tag: 'not', a })
const or = (a: Expr, b: Expr): Expr => ({ tag: 'or', a, b })
const all = (...args: Expr[]): Expr => args.reduceRight((b, a): Expr => ({ tag: 'and', a, b }))
const test = (cond: Expr, thenE: Expr, elseE: Expr): Expr => ({ tag: 'ite', cond, thenE, elseE })
const match = (scrutinee: Expr, ...branches: Expr[]): Expr => ({ tag: 'matchVariant', scrutinee, branches })
const maybe = (scrutinee: Expr, noneE: Expr, someBody: Expr): Expr => ({ tag: 'matchOption', scrutinee, noneE, someBody })
const lengthIs = (vecE: Expr, n: bigint) => eq({ tag: 'vecLen', vecE }, lit(n))
const get = (vecE: Expr, idxE: Expr): Expr => ({ tag: 'vecGet', vecE, idxE })

// Fold binds [element, accumulator]. The caller supplies the principal under those binders.
function signedBy(principal: Expr): Expr {
  return { tag: 'fold', vecE: { tag: 'ctxSigners' }, initE: no, stepBody: or(variable(1), eq(variable(0), principal)) }
}
function exactResource(resources: Expr, datumIndex: number): Expr {
  return all(lengthIs(resources, 1n), maybe(get(resources, lit(0n)), no,
    all(eq(at(0, 1), at(datumIndex + 1, 5)), eq(at(0, 0), at(datumIndex + 1, 1)))))
}
function verifiedAgreement(datumIndex: number): Expr {
  // [agreement, immutable payload, object, accumulator, ...outer]
  const d = datumIndex + 4
  const matches = all(
    eq(at(0, 0), at(d, 0)), eq(at(0, 6), { tag: 'ctxLogId' }), eq(at(0, 5), { tag: 'ctxDomainIdHash' }),
    eq(at(0, 3), at(d, 3)), eq(at(0, 8), at(d, 6)), eq(at(0, 2), at(d, 2)),
    eq(at(0, 7), at(d, 5)), eq(at(0, 1), at(d, 1)), eq(at(0, 4), at(d, 4)), at(0, 9), at(0, 10),
  )
  const decoded: Expr = { tag: 'decodeDatum', targetTy: BilateralAgreementDatumTy, bytesE: at(1, 0) }
  return { tag: 'fold', vecE: { tag: 'ctxRefInputs' }, initE: no,
    stepBody: or(variable(1), match(at(0, 4), maybe(decoded, no, matches), no, no, no)) }
}

// All three target branches start with [target index, redeemer payload, redeemer, datum].
function payout(beneficiary: 3 | 6): Expr {
  const shape = all(lengthIs({ tag: 'ctxInputs' }, 1n), lengthIs({ tag: 'ctxResourceDeltas' }, 0n), lengthIs(outputs, 1n))
  const locked = reject(1009)
  // [owner, output, target index, redeemer payload, redeemer, datum]
  const principal = test(all(eq(variable(0), at(5, beneficiary)), not(at(1, 2))),
    test(exactResource(at(1, 6), 5), accept, reject(1010)), locked)
  return test(shape, maybe(get(outputs, lit(0n)), reject(1008), match(at(0, 5), locked, locked, principal, locked)), reject(1008))
}
function init(): Expr {
  const valid = all(not(eq(at(3, 1), { tag: 'litU256', n: 0n })), not(eq(at(3, 3), at(3, 6))),
    { tag: 'lt', a: now, b: at(3, 4) }, signedBy(at(5, 3)))
  const bad = reject(1004)
  const shared = test(all(eq(at(0, 0), { tag: 'ctxDomainIdHash' }), not(at(1, 2)), exactResource(at(1, 6), 5)), accept, bad)
  const output = maybe(get(outputs, variable(0)), bad, match(at(0, 5), bad, bad, bad, shared))
  return test(valid, test(verifiedAgreement(3), output, reject(1003)), reject(1002))
}
function release(): Expr {
  const buyer = all(signedBy(at(5, 3)), or(not(at(1, 0)), or(signedBy(at(5, 6)), verifiedAgreement(3))))
  const arbiter = maybe(at(3, 2), no, all(at(2, 0), signedBy(variable(2)), {
    tag: 'ctxHasCap', principalE: variable(0), capTagE: { tag: 'litBytes', b: utf8('scope:arbiter'), maxLen: 64 },
  }, verifiedAgreement(4)))
  return test({ tag: 'lt', a: now, b: at(3, 4) }, test(or(buyer, arbiter), payout(6), reject(1006)), reject(1005))
}
function refund(): Expr {
  return test(or({ tag: 'le', a: at(3, 4), b: now }, signedBy(at(5, 6))), payout(3), reject(1007))
}
const target: Expr = { tag: 'ctxTarget' }, wrong = reject(1001)
export const escrow_v1: Program = {
  version: 1, datumTy: EscrowDatumTy, redeemerTy: EscrowRedeemerTy,
  body: match({ tag: 'ctxRedeemer' },
    match(target, wrong, init(), wrong),
    match(target, refund(), wrong, wrong),
    match(target, release(), wrong, wrong)),
}
export const ESCROW_V1_REF = programRef(escrow_v1)

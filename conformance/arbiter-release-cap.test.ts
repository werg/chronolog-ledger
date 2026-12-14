import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { describe, expect, it } from 'vitest'
import {
  agreementDigest, encodeEscrowRedeemer, encodeLedgerCbor, equalBytes, nil, principalId, sha256, sigPayload, toHex, txId, uint,
  type BilateralAgreementCore, type CapabilityPayload, type IntentBody, type ObjectRef, type SignedBilateralAgreement,
  type TransitionIntent, type VersionedObject,
} from '@chronolog-ledger/core'
import {
  executeTransition, genesisState, LedgerState, materializeOutputs, type BatchContext, type TransitionResult,
} from '@chronolog-ledger/ledger-program'
import { CRL_INTERPRETER_SHA256, CrlWasmInterpreter } from '@chronolog-ledger/runtime'
import {
  ALICE, ALICE_PK, AGREEMENT_REF, BOB, BOB_PK, fixed, fixtureSign, key, LOG_ID, USD, batchContext, ledgerGenesis, makeFund,
} from './ledger-fixtures.js'

/**
 * The arbiter grant in `authorize` (packages/ledger-program/src/kernel.ts; Lean `arbiterGrant` in
 * formal/lean/ChronologLedger/Resources.lean): a ReleaseCap owned by the escrow's arbiter establishes
 * `(arbiter, "scope:arbiter")` for one Release, which escrow_v1's arbiter branch checks with
 * `ctx.hasCap`. Three engines decide each case: the Lean oracle (`crl-oracle arbiter-check <case>`)
 * and the kernel with the reference CRL evaluator and with the pinned wasm interpreter. They agree on
 * the outcome and the exact code.
 *
 * Carol (fixture key 3) arbitrates. The ReleaseCap is a read-only reference: an escrow spend has one
 * input, so a quantitative ReleaseCap, which must be consumed, refuses with
 * `capability:missing_consumed_cap` whatever its remaining amount.
 *
 * Precedence: the upgrade decodes the redeemer and datum only after every capability exercised by
 * the spend and delta loops has passed its checks (`delta-cap-first`: an expired MintCap and an
 * undecodable Release redeemer refuse with `capability:expired`, not `predicate:bad_redeemer`).
 * The grant's own cap is exercised like any other; an amount of 0 would refuse with
 * `capability:zero_amount` (below), but escrow_v1's Init refuses a zero amount, so no escrow can
 * reach that case.
 */
const ORACLE_BIN = fileURLToPath(new URL('../formal/lean/.lake/build/bin/crl-oracle', import.meta.url))
type LeanRow = { case: string; carol: string; txId: string; accepted: boolean; code: string; effects: string[] }
const leanCase = (name: string): LeanRow =>
  JSON.parse(execFileSync(ORACLE_BIN, ['arbiter-check', name], { encoding: 'utf8' }).trim())

const binary = new Uint8Array(readFileSync(new URL('../crates/crl-interpreter/target/wasm32-unknown-unknown/release/crl_interpreter.wasm', import.meta.url)))
const wasm = new CrlWasmInterpreter(binary, CRL_INTERPRETER_SHA256)

const CAROL_PK = key(3)
const CAROL = principalId(CAROL_PK)
const KEYS = new Map([[ALICE, ALICE_PK], [BOB, BOB_PK], [CAROL, CAROL_PK]].map(([p, k]) => [toHex(p!), k!]))
const CAP_REF: ObjectRef = { objectId: fixed(70), version: 0n }

/** The Lean oracle's `arbiterAgreement`: `makeAgreement(500n)` with Carol as arbiter. */
function arbiterAgreement(): SignedBilateralAgreement {
  const core: BilateralAgreementCore = {
    documentDigest: sha256(new TextEncoder().encode('doc_v1')), documentRef: null, buyer: ALICE, seller: BOB,
    arbiter: CAROL, targetLogId: LOG_ID, targetDomainId: 'escrow', authorityCutMs: 1n, resourceId: USD, amount: 100n,
    deadlineMs: 500n,
  }
  const digest = agreementDigest(core)
  return { core, agreementDigest: digest, buyerSig: fixtureSign(ALICE_PK, digest), sellerSig: fixtureSign(BOB_PK, digest) }
}
const agreement = arbiterAgreement()
const init = makeFund(agreement)
const escrowRef: ObjectRef = { objectId: materializeOutputs(init.body)[0]!.objectId, version: 0n }

function releaseCap(target: Uint8Array | null, bound: Uint8Array | null, quantity: bigint | null): CapabilityPayload {
  return {
    capId: fixed(71), spec: { kind: 'ReleaseCap', targetObjectId: target, boundAgreementDigest: bound },
    quantitativeCap: quantity === null ? null : { remaining: quantity, maxPerTx: quantity },
    temporalBound: { validFromMs: null, expiresAtMs: null, expiresAtAuthorityCutMs: null },
    revocationAnchor: { authorityLogId: LOG_ID, revocationKey: fixed(72), minAuthorityCutMs: 1n },
    delegationDepth: 0,
  }
}

interface Case {
  name: string; cap: CapabilityPayload | null; buyerSigns?: boolean; deltaFirst?: boolean; code: string
  validFromMs?: bigint; validUntilMs?: bigint; authorityCutMs?: bigint
}
const CASES: Case[] = [
  { name: 'granted', cap: releaseCap(escrowRef.objectId, agreement.agreementDigest, null), code: 'accepted' },
  { name: 'unbound', cap: releaseCap(null, null, null), code: 'accepted' },
  { name: 'no-cap', cap: null, code: 'escrow:release_unauthorized' },
  { name: 'other-target', cap: releaseCap(fixed(77), null, null), code: 'escrow:release_unauthorized' },
  { name: 'other-agreement', cap: releaseCap(null, fixed(78), null), code: 'escrow:release_unauthorized' },
  { name: 'quantitative', cap: releaseCap(null, null, 50n), code: 'capability:missing_consumed_cap' },
  // The buyer's signature takes escrow_v1's buyer branch, and no grant applies: the quantitative cap
  // is never exercised.
  { name: 'buyer', cap: releaseCap(escrowRef.objectId, agreement.agreementDigest, null), buyerSigns: true, code: 'accepted' },
  { name: 'buyer-quantitative', cap: releaseCap(null, null, 50n), buyerSigns: true, code: 'accepted' },
  { name: 'delta-cap-first', deltaFirst: true, code: 'capability:expired', cap: {
    ...releaseCap(null, null, null), spec: { kind: 'MintCap', resourceIds: [USD] },
    temporalBound: { validFromMs: null, expiresAtMs: 1n, expiresAtAuthorityCutMs: null } } },
  // O2 boundaries on the granted Release, authored at 300 against authority cut 1: every bound is
  // inclusive; time bounds compare with the fact's effectiveTimeMs, cut bounds with the intent's cut.
  ...O2_BOUNDARIES(releaseCap(escrowRef.objectId, agreement.agreementDigest, null)),
]
function O2_BOUNDARIES(bound: CapabilityPayload): Case[] {
  const temporal = (t: Partial<CapabilityPayload['temporalBound']>) => ({ ...bound, temporalBound: { ...bound.temporalBound, ...t } })
  return [
    { name: 'until-at', cap: bound, validUntilMs: 300n, code: 'accepted' },
    { name: 'until-before', cap: bound, validUntilMs: 299n, code: 'bounds:invalid_window' },
    { name: 'from-at', cap: bound, validFromMs: 300n, code: 'accepted' },
    { name: 'from-after', cap: bound, validFromMs: 301n, code: 'bounds:invalid_window' },
    { name: 'expires-at', cap: temporal({ expiresAtMs: 300n }), code: 'accepted' },
    { name: 'expires-before', cap: temporal({ expiresAtMs: 299n }), code: 'capability:expired' },
    { name: 'cut-expiry-at', cap: temporal({ expiresAtAuthorityCutMs: 1n }), code: 'accepted' },
    { name: 'cut-expiry-below', cap: temporal({ expiresAtAuthorityCutMs: 0n }), code: 'capability:expired' },
    { name: 'min-cut-above', cap: { ...bound, revocationAnchor: { ...bound.revocationAnchor, minAuthorityCutMs: 2n } },
      code: 'capability:stale_authority' },
    { name: 'cut-mismatch', cap: bound, authorityCutMs: 2n, code: 'auth:authority_cut_mismatch' },
  ]
}

function capObject(cap: CapabilityPayload): VersionedObject {
  return {
    objectId: CAP_REF.objectId, version: 0n, domainId: 'escrow', ownership: { kind: 'ownedByPrincipal', principalId: CAROL },
    resources: [], datum: encodeLedgerCbor(nil), capability: cap,
    provenance: { originLogId: LOG_ID, originDomainId: 'escrow', createdTxId: fixed(0) },
  }
}
function sign(body: IntentBody): TransitionIntent {
  const msg = sigPayload(body.logId, body.domainId, txId(body))
  return { body, signatures: body.requiredSigners.map(p => fixtureSign(KEYS.get(toHex(p))!, msg)) }
}
/** The oracle's arbiter Release: Carol (and the buyer, if asked) signs `Release { agreementSignedByBoth: true }`. */
function arbiterRelease(c: Case): TransitionIntent {
  const signers = c.buyerSigns ? [ALICE, CAROL] : [CAROL]
  signers.sort((a, b) => toHex(a).localeCompare(toHex(b)))
  return sign({
    logId: LOG_ID, domainId: 'escrow', authorityCutMs: c.authorityCutMs ?? 1n, commandId: null, requiredSigners: signers,
    consumedInputs: [escrowRef],
    readOnlyRefs: [{ kind: 'object', objectRef: AGREEMENT_REF }, ...(c.cap ? [{ kind: 'object' as const, objectRef: CAP_REF }] : [])],
    proposedOutputs: [{ identity: { kind: 'fresh' }, ownership: { kind: 'ownedByPrincipal', principalId: BOB },
      resources: [{ resourceId: USD, fungibleAmount: 100n }], datum: encodeLedgerCbor(nil), capability: null }],
    resourceDeltas: c.deltaFirst ? [{ resourceId: USD, fungibleAmount: 1n, direction: 'mint', authorizingCapRef: CAP_REF }] : [],
    redeemersByTarget: [{ target: { kind: 'input', index: 0 }, fuelLimit: 20000n, redeemer: encodeLedgerCbor(c.deltaFirst
      ? uint(7n) : encodeEscrowRedeemer({ kind: 'Release', agreementSignedByBoth: true })) }],
    declaredBounds: { maxFuel: 20000n, maxOutputs: 32, maxDatumBytes: 4096, validFromMs: c.validFromMs ?? null,
      validUntilMs: c.validUntilMs ?? null },
  })
}

const context = (time: bigint, factId: number, wasmInterpreter?: BatchContext['wasmInterpreter']) => batchContext({
  factId: fixed(factId), effectiveTimeMs: time, agreements: [agreement],
  authority: { authorityCutMs: 1n, keys: KEYS, revokedPrincipals: new Set(), revokedCaps: new Set(), caps: [] },
  ...(wasmInterpreter ? { wasmInterpreter } : {}),
})
function accepted(r: TransitionResult): LedgerState {
  if (!r.ok) throw new Error(r.code)
  return r.state
}
function funded(cap: CapabilityPayload | null): LedgerState {
  const g = ledgerGenesis(agreement)
  const genesis = new LedgerState(LOG_ID, 'escrow', genesisState({ ...g, objects: [...g.objects!, ...(cap ? [capObject(cap)] : [])] }))
  return accepted(executeTransition(genesis, init, context(200n, 16)))
}
function kernel(c: Case, wasmInterpreter?: BatchContext['wasmInterpreter']) {
  const r = executeTransition(funded(c.cap), arbiterRelease(c), context(300n, 17, wasmInterpreter))
  return { code: r.ok ? 'accepted' : r.code, effects: r.ok ? r.effects.map(e => e.topic) : [] }
}

describe('arbiter release through a ReleaseCap: Lean oracle, kernel (reference and wasm CRL)', () => {
  it('builds the oracle\'s transitions, byte for byte', () => {
    for (const c of CASES) {
      expect(leanCase(c.name), c.name).toMatchObject({ case: c.name, carol: toHex(CAROL), txId: toHex(txId(arbiterRelease(c).body)) })
    }
  })

  it('decides every case alike, in outcome, exact code and effects', () => {
    for (const c of CASES) {
      const lean = leanCase(c.name), reference = kernel(c), viaWasm = kernel(c, wasm)
      expect({ name: c.name, lean: lean.code, reference: reference.code, wasm: viaWasm.code })
        .toEqual({ name: c.name, lean: c.code, reference: c.code, wasm: c.code })
      expect(lean.accepted, c.name).toBe(c.code === 'accepted')
      expect(reference.effects, c.name).toEqual(lean.effects)
      expect(viaWasm.effects, c.name).toEqual(lean.effects)
      if (c.code === 'accepted') expect(lean.effects, c.name).toEqual(['escrow.released'])
    }
  })

  it('accepts only through the grant: without the arbiter\'s cap the same Release is refused', () => {
    const granted = CASES.find(c => c.name === 'granted')!
    expect(kernel(granted).code).toBe('accepted')
    expect(kernel({ ...granted, cap: null }).code).toBe('escrow:release_unauthorized')
    expect(equalBytes(CAROL, ALICE) || equalBytes(CAROL, BOB)).toBe(false)
  })
})

/**
 * O12 (Spec 03 §1.5 step 5): a capability exercised for an amount of 0 is refused with
 * `capability:zero_amount`, after the cap's own checks and before the aggregate rule, so a zero use
 * neither counts against a quantitative cap nor demands that the cap be consumed. The oracle's
 * `crl-oracle cap-check <case>`: Carol holds the cap at `fixed 70`; the coin at `fixed 73` holds the
 * spent USD (a 0-USD entry is set directly on the pre-state, since no transition can create one).
 * `capped-zero` is the case that once refused with `capability:missing_consumed_cap`.
 * Holder precedence (Spec 03 §1.5 step 1 first): an expired MintCap whose holder does not sign
 * refuses as unheld, and a SpendCap whose holder does not sign authorizes nothing.
 * Continuations (Spec 03 §1.5, the last check of Stage 4): a consumed cap may retire, or continue
 * attenuated (`remaining` within the residual, `maxPerTx` within the parent's).
 */
type CapCase = {
  name: string; cap: 'capped5' | 'capped1' | 'uncapped' | 'mint'; consumed: boolean; amount: bigint; code: string
  holder?: Uint8Array; expired?: boolean
  /** The consumed cap's successor output: `[remaining, maxPerTx]`. */
  successor?: [bigint, bigint]
}
const CAP_CASES: CapCase[] = [
  { name: 'capped-zero', cap: 'capped5', consumed: false, amount: 0n, code: 'capability:zero_amount' },
  { name: 'capped-zero-consumed', cap: 'capped5', consumed: true, amount: 0n, code: 'capability:zero_amount' },
  { name: 'uncapped-zero', cap: 'uncapped', consumed: false, amount: 0n, code: 'capability:zero_amount' },
  { name: 'capped-one', cap: 'capped1', consumed: true, amount: 1n, code: 'accepted' },
  { name: 'uncapped-one', cap: 'uncapped', consumed: false, amount: 1n, code: 'accepted' },
  { name: 'mint-zero', cap: 'mint', consumed: false, amount: 1n, code: 'capability:zero_amount' },
  { name: 'mint-unheld-expired', cap: 'mint', consumed: false, amount: 1n, holder: ALICE, expired: true, code: 'capability:scope_violation' },
  { name: 'spend-unheld', cap: 'uncapped', consumed: false, amount: 1n, holder: BOB, code: 'auth:missing_owner_signature' },
  { name: 'uncapped-retire', cap: 'uncapped', consumed: true, amount: 1n, code: 'accepted' },
  { name: 'capped-retire', cap: 'capped5', consumed: true, amount: 1n, code: 'accepted' },
  { name: 'capped-exact', cap: 'capped5', consumed: true, amount: 1n, successor: [4n, 5n], code: 'accepted' },
  { name: 'capped-attenuated', cap: 'capped5', consumed: true, amount: 1n, successor: [3n, 4n], code: 'accepted' },
  { name: 'capped-over-residual', cap: 'capped5', consumed: true, amount: 1n, successor: [5n, 5n], code: 'conservation:capability_mismatch' },
  { name: 'capped-per-tx-above', cap: 'capped5', consumed: true, amount: 1n, successor: [4n, 6n], code: 'conservation:capability_mismatch' },
]
const COIN_REF: ObjectRef = { objectId: fixed(73), version: 0n }
const leanCap = (name: string): { case: string; txId: string; code: string; fuel: number; tablesRoot: string } =>
  JSON.parse(execFileSync(ORACLE_BIN, ['cap-check', name], { encoding: 'utf8' }).trim())
function capOf(c: CapCase): CapabilityPayload {
  const base = releaseCap(null, null, c.cap === 'capped5' ? 5n : c.cap === 'capped1' ? 1n : null)
  return { ...base, temporalBound: { ...base.temporalBound, expiresAtMs: c.expired ? 1n : null },
    spec: c.cap === 'mint' ? { kind: 'MintCap', resourceIds: [USD] }
    : { kind: 'SpendCap', grantorPrincipalId: ALICE, resourceIds: [USD], allowedRecipients: null } }
}
function capPre(c: CapCase): LedgerState {
  const state = new LedgerState(LOG_ID, 'escrow', genesisState(ledgerGenesis(agreement))).fork()
  const cap = { ...capObject(capOf(c)), ownership: { kind: 'ownedByPrincipal' as const, principalId: c.holder ?? CAROL } }
  state.objects.set(toHex(CAP_REF.objectId), cap)
  state.objects.set(toHex(COIN_REF.objectId), { ...cap, ...COIN_REF, capability: null,
    ownership: { kind: 'ownedByPrincipal' as const, principalId: c.cap === 'mint' ? CAROL : ALICE },
    resources: [{ resourceId: USD, fungibleAmount: c.amount }] })
  return state
}
function capSpend(c: CapCase): TransitionIntent {
  return sign({
    logId: LOG_ID, domainId: 'escrow', authorityCutMs: 1n, commandId: null, requiredSigners: [CAROL],
    consumedInputs: c.consumed ? [CAP_REF, COIN_REF] : [COIN_REF],
    readOnlyRefs: c.consumed ? [] : [{ kind: 'object', objectRef: CAP_REF }],
    proposedOutputs: [{ identity: { kind: 'fresh' }, ownership: { kind: 'ownedByPrincipal', principalId: BOB },
      resources: c.amount === 0n ? [] : [{ resourceId: USD, fungibleAmount: c.amount }], datum: encodeLedgerCbor(nil), capability: null },
    ...(c.successor ? [{ identity: { kind: 'successor' as const, inputIndex: 0 }, ownership: { kind: 'ownedByPrincipal' as const, principalId: CAROL },
      resources: [], datum: encodeLedgerCbor(nil),
      capability: { ...capOf(c), quantitativeCap: { remaining: c.successor[0], maxPerTx: c.successor[1] } } }] : [])],
    resourceDeltas: c.cap === 'mint'
      ? [{ resourceId: USD, fungibleAmount: c.name === 'mint-zero' ? 0n : 1n, direction: 'mint', authorizingCapRef: CAP_REF }] : [],
    redeemersByTarget: [],
    declaredBounds: { maxFuel: 0n, maxOutputs: 32, maxDatumBytes: 4096, validFromMs: null, validUntilMs: null },
  })
}
function capKernel(c: CapCase, wasmInterpreter?: BatchContext['wasmInterpreter']) {
  const pre = capPre(c)
  const r = executeTransition(pre, capSpend(c), context(300n, 16, wasmInterpreter))
  return { code: r.ok ? 'accepted' : r.code, root: r.ok ? r.state.tablesRoot() : pre.tablesRoot() }
}

describe('a capability exercised for an amount of 0: Lean oracle, kernel (reference and wasm CRL)', () => {
  it('builds the oracle\'s transitions, byte for byte', () => {
    for (const c of CAP_CASES) expect(leanCap(c.name), c.name).toMatchObject({ case: c.name, txId: toHex(txId(capSpend(c).body)) })
  })

  it('refuses every zero-amount use and accepts the smallest positive one, alike in all three', () => {
    for (const c of CAP_CASES) {
      const lean = leanCap(c.name), reference = capKernel(c), viaWasm = capKernel(c, wasm)
      expect({ name: c.name, lean: lean.code, reference: reference.code, wasm: viaWasm.code })
        .toEqual({ name: c.name, lean: c.code, reference: c.code, wasm: c.code })
      expect({ name: c.name, root: reference.root }).toEqual({ name: c.name, root: 'cas:sha256-' + lean.tablesRoot })
    }
  })
})

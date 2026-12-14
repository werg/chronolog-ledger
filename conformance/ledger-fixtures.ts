import {
  sha256,
  toHex,
  equalBytes,
  principalId,
  resourceId,
  sigPayload,
  txId,
  agreementDigest,
  encodeLedgerCbor,
  encodeEscrowDatum,
  encodeEscrowRedeemer,
  record,
  bytes,
  text,
  uint,
  nil,
  bool,
  array,
  u256ToBytes,
  fromHex,
  type IntentBody,
  type TransitionIntent,
  type ProposedObject,
  type VersionedObject,
  type ObjectRef,
  type OwnershipGuard,
  type SignedBilateralAgreement,
  type BilateralAgreementCore,
  type EscrowRedeemer,
  type ResourceDescriptor,
} from '@chronolog-ledger/core'
import { ESCROW_V1_REF } from '@chronolog-ledger/ledger-program'
import {
  genesisState,
  LedgerState,
  type BatchContext,
  type LedgerAuthority,
  type LedgerGenesis,
  type LedgerSignatureVerifier,
} from '@chronolog-ledger/ledger-program'

export const repeated = (n: number, b: number) => new Uint8Array(n).fill(b)
export const fixed = (b: number) => repeated(32, b)
export const key = (b: number) => repeated(1952, b)

// TEST DOUBLE, not a signature. The golden vectors compare TypeScript against the Lean oracle
// (formal/lean/Oracle/Main.lean), which has no ML-DSA implementation, so both sides use this
// SHA-256 relation to produce identical signed bytes. Use it only in Lean-parity vectors; every other
// ledger test signs with real ML-DSA-65 keys (examples/escrow-demo `key` and `sign`).
export function fixtureSign(pk: Uint8Array, msg: Uint8Array): Uint8Array {
  const combined = new Uint8Array(pk.length + msg.length)
  combined.set(pk, 0)
  combined.set(msg, pk.length)
  const sig = new Uint8Array(3309)
  sig.set(sha256(combined), 0)
  return sig
}
export const fixtureVerify = (pk: Uint8Array, msg: Uint8Array, sig: Uint8Array): boolean =>
  pk.length === 1952 && sig.length === 3309 && equalBytes(fixtureSign(pk, msg), sig)
/**
 * The kernel's verifier over the same test double. The kernel hands the verifier the TEXT it signs
 * (`signedMessage(digest)`, lowercase hex); the Lean fixtures sign the raw digest bytes, so the
 * double verifies over `fromHex(message)`. `fixture-crypto.mjs` is the same relation for the bundle.
 */
export const fixtureTextVerify: LedgerSignatureVerifier = (pk, message, sig) =>
  /^(?:[0-9a-f]{2})+$/.test(message) && fixtureVerify(pk, fromHex(message), sig)

export const LOG_ID = fixed(1)
export const CONTRACT_HASH = fixed(21)
export const ALICE_PK = key(1)
export const BOB_PK = key(2)
export const ALICE = principalId(ALICE_PK)
export const BOB = principalId(BOB_PK)
export const USD = resourceId(LOG_ID, 'escrow', ALICE, fixed(9))
export const ALICE_REF: ObjectRef = { objectId: fixed(12), version: 0n }
export const AGREEMENT_REF: ObjectRef = { objectId: fixed(13), version: 0n }
export const SHARED_ESCROW: OwnershipGuard = {
  kind: 'sharedByPredicate',
  domainId: 'escrow',
  predicateRef: ESCROW_V1_REF,
  paramsDigest: fixed(11),
}

export function makeAgreement(deadlineMs = 500n): SignedBilateralAgreement {
  const core: BilateralAgreementCore = {
    documentDigest: sha256(new TextEncoder().encode('doc_v1')),
    documentRef: null,
    buyer: ALICE,
    seller: BOB,
    arbiter: null,
    targetLogId: LOG_ID,
    targetDomainId: 'escrow',
    authorityHeight: 1n,
    resourceId: USD,
    amount: 100n,
    deadlineMs,
  }
  const digest = agreementDigest(core)
  return {
    core,
    agreementDigest: digest,
    buyerSig: fixtureSign(ALICE_PK, digest),
    sellerSig: fixtureSign(BOB_PK, digest),
  }
}

/** The ledger authority at `height`: Alice's key is withdrawn when `includeAlice` is false. */
export function makeAuthority(height = 1n, includeAlice = true): LedgerAuthority {
  const keys = new Map<string, Uint8Array>()
  if (includeAlice) keys.set(toHex(ALICE), ALICE_PK)
  keys.set(toHex(BOB), BOB_PK)
  return { authorityHeight: height, keys }
}

/** The Lean oracle's `config a time` (formal/lean/Oracle/Main.lean), as a kernel batch context. */
export function batchContext(overrides: Partial<BatchContext> = {}): BatchContext {
  return {
    height: 1n,
    batchIndex: 0,
    factId: fixed(16),
    effectiveTimeMs: 200n,
    authority: makeAuthority(),
    remainingStatementFuel: 120000n,
    verifySignature: fixtureTextVerify,
    ...overrides,
  }
}

/** The Lean oracle's `genesis a`: Alice's 100 USD cash object and the immutable agreement view. */
export function ledgerGenesis(a: SignedBilateralAgreement): LedgerGenesis {
  const cash: VersionedObject = {
    objectId: ALICE_REF.objectId,
    version: ALICE_REF.version,
    domainId: 'escrow',
    ownership: { kind: 'ownedByPrincipal', principalId: ALICE },
    resources: [{ resourceId: USD, fungibleAmount: 100n }],
    datum: encodeLedgerCbor(nil),
    capability: null,
    provenance: { originLogId: LOG_ID, originDomainId: 'escrow', createdTxId: fixed(0) },
  }
  const agView = record({
    agreementDigest: bytes(a.agreementDigest),
    amount: bytes(u256ToBytes(a.core.amount)),
    arbiter: a.core.arbiter ? array([uint(1n), bytes(a.core.arbiter)]) : nil,
    buyer: bytes(a.core.buyer),
    deadlineMs: uint(a.core.deadlineMs),
    domainIdHash: bytes(sha256(new TextEncoder().encode(a.core.targetDomainId))),
    logId: bytes(a.core.targetLogId),
    resourceId: bytes(a.core.resourceId),
    seller: bytes(a.core.seller),
    signedByBuyer: bool(true),
    signedBySeller: bool(true),
  })
  const ag: VersionedObject = {
    objectId: AGREEMENT_REF.objectId,
    version: AGREEMENT_REF.version,
    domainId: 'escrow',
    ownership: { kind: 'immutable' },
    resources: [],
    datum: encodeLedgerCbor(agView),
    capability: null,
    provenance: { originLogId: LOG_ID, originDomainId: 'escrow', createdTxId: fixed(0) },
  }
  const desc: ResourceDescriptor = {
    resourceId: USD,
    kind: 'fungible',
    displayDecimals: 2,
    supplyPolicy: 'capped',
    maxSupply: 1000000n,
    policyPredicateRef: null,
    originLogId: LOG_ID,
    originDomainId: 'escrow',
    issuerPrincipalId: ALICE,
    salt: fixed(9),
    metadataDigest: fixed(8),
  }
  return { logId: LOG_ID, domainId: 'escrow', objects: [cash, ag], resources: [desc] }
}

export function makeGenesis(a: SignedBilateralAgreement): LedgerState {
  return new LedgerState(LOG_ID, 'escrow', genesisState(ledgerGenesis(a)))
}

export function signIntent(body: IntentBody): TransitionIntent {
  const id = txId(body)
  const msg = sigPayload(body.logId, body.domainId, id)
  const signatures = body.requiredSigners.map(p =>
    fixtureSign(equalBytes(p, ALICE) ? ALICE_PK : BOB_PK, msg),
  )
  return { body, signatures }
}

export function makeTransfer(withReceipt = false, authorityHeight = 1n, commandId: Uint8Array | null = null): TransitionIntent {
  const outs: ProposedObject[] = [
    {
      identity: { kind: 'fresh' },
      ownership: { kind: 'ownedByPrincipal', principalId: BOB },
      resources: [{ resourceId: USD, fungibleAmount: 70n }],
      datum: encodeLedgerCbor(nil),
      capability: null,
    },
    {
      identity: { kind: 'successor', inputIndex: 0 },
      ownership: { kind: 'ownedByPrincipal', principalId: ALICE },
      resources: [{ resourceId: USD, fungibleAmount: 30n }],
      datum: encodeLedgerCbor(nil),
      capability: null,
    },
  ]
  if (withReceipt) {
    outs.push({
      identity: { kind: 'fresh' },
      ownership: { kind: 'immutable' },
      resources: [],
      datum: encodeLedgerCbor(
        record({ payment: record({ kind: text('outputOrdinal'), index: uint(0n) }) }),
      ),
      capability: null,
    })
  }
  const body: IntentBody = {
    logId: LOG_ID,
    domainId: 'escrow',
    authorityHeight,
    commandId,
    requiredSigners: [ALICE],
    consumedInputs: [ALICE_REF],
    readOnlyRefs: [],
    proposedOutputs: outs,
    resourceDeltas: [],
    redeemersByTarget: [],
    declaredBounds: {
      maxFuel: 0n,
      maxOutputs: 32,
      maxDatumBytes: 4096,
      validFromHeight: null,
      validUntilHeight: null,
    },
  }
  return signIntent(body)
}

export function makeFund(a: SignedBilateralAgreement, input: ObjectRef = ALICE_REF): TransitionIntent {
  const escrowDatum = {
    agreementDigest: a.agreementDigest,
    buyer: a.core.buyer,
    seller: a.core.seller,
    arbiter: a.core.arbiter,
    resourceId: a.core.resourceId,
    amount: a.core.amount,
    deadlineMs: a.core.deadlineMs,
  }
  const body: IntentBody = {
    logId: LOG_ID,
    domainId: 'escrow',
    authorityHeight: 1n,
    commandId: null,
    requiredSigners: [ALICE],
    consumedInputs: [input],
    readOnlyRefs: [{ kind: 'object', objectRef: AGREEMENT_REF }],
    proposedOutputs: [
      {
        identity: { kind: 'fresh' },
        ownership: SHARED_ESCROW,
        resources: [{ resourceId: USD, fungibleAmount: 100n }],
        datum: encodeLedgerCbor(encodeEscrowDatum(escrowDatum)),
        capability: null,
      },
    ],
    resourceDeltas: [],
    redeemersByTarget: [
      {
        target: { kind: 'output', index: 0 },
        redeemer: encodeLedgerCbor(encodeEscrowRedeemer({ kind: 'Init' })),
        fuelLimit: 20000n,
      },
    ],
    declaredBounds: {
      maxFuel: 20000n,
      maxOutputs: 32,
      maxDatumBytes: 4096,
      validFromHeight: null,
      validUntilHeight: null,
    },
  }
  return signIntent(body)
}

export function makeSpend(
  input: ObjectRef,
  redeemer: EscrowRedeemer,
  payee: OwnershipGuard,
  opts: { seller?: boolean; second?: ObjectRef } = {},
): TransitionIntent {
  const inputs = opts.second ? [input, opts.second] : [input]
  inputs.sort((a, b) => toHex(a.objectId).localeCompare(toHex(b.objectId)))
  const outs: ProposedObject[] = [
    {
      identity: { kind: 'fresh' },
      ownership: payee,
      resources: [{ resourceId: USD, fungibleAmount: 100n }],
      datum: encodeLedgerCbor(nil),
      capability: null,
    },
  ]
  if (opts.second) {
    outs.push({
      identity: { kind: 'fresh' },
      ownership: { kind: 'ownedByPrincipal', principalId: fixed(99) },
      resources: [{ resourceId: USD, fungibleAmount: 100n }],
      datum: encodeLedgerCbor(nil),
      capability: null,
    })
  }
  const rBytes = encodeLedgerCbor(encodeEscrowRedeemer(redeemer))
  const redeemers: IntentBody['redeemersByTarget'] = inputs.map((_, i) => ({
    target: { kind: 'input', index: i },
    redeemer: rBytes,
    fuelLimit: 20000n,
  }))
  if (payee.kind === 'sharedByPredicate') {
    redeemers.push({
      target: { kind: 'output', index: 0 },
      redeemer: encodeLedgerCbor(encodeEscrowRedeemer({ kind: 'Init' })),
      fuelLimit: 20000n,
    })
  }
  const body: IntentBody = {
    logId: LOG_ID,
    domainId: 'escrow',
    authorityHeight: 1n,
    commandId: null,
    requiredSigners: [opts.seller ? BOB : ALICE],
    consumedInputs: inputs,
    readOnlyRefs: [],
    proposedOutputs: outs,
    resourceDeltas: [],
    redeemersByTarget: redeemers,
    declaredBounds: {
      maxFuel: 20000n * BigInt(redeemers.length),
      maxOutputs: 32,
      maxDatumBytes: 4096,
      validFromHeight: null,
      validUntilHeight: null,
    },
  }
  return signIntent(body)
}

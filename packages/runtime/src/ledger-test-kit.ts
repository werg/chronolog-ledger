/**
 * Escrow scenario builders for tests and demos: real ML-DSA-65 keys from fixed seeds, the ledger's
 * intent shapes and signatures. ML-DSA signing is hedged, so each message is signed once and the
 * signature reused, as a wallet resending one signed intent would.
 */
import { mldsa65PublicKeyFromSeedSync, signMLDSA65Sync } from '@chronolog/peer-session'
import {
  agreementDigest, encodeEscrowDatum, encodeEscrowRedeemer, encodeLedgerCbor, freshObjectId, nil, principalId,
  resourceId, sha256, toHex, txId, utf8,
  type BilateralAgreementCore, type Bytes32, type EscrowRedeemer, type IntentBody, type ObjectRef, type ProposedObject,
  type SignedBilateralAgreement, type TransitionIntent, type VersionedObject,
} from '@chronolog-ledger/core'
import { ESCROW_V1_REF } from '@chronolog-ledger/ledger-program'
import type { LedgerGenesis } from '@chronolog-ledger/ledger-program'
import { agreementMessage, intentMessage, type LedgerTransition } from './ledger-session.js'

export const hash = (s: string) => sha256(utf8(s))
const seeds = new Map<string, Uint8Array>()
const signed = new Map<string, Uint8Array>()
/** The ML-DSA-65 public key of fixed seed `n` (repeated byte). */
export function ledgerKey(n: number): Uint8Array {
  const seed = new Uint8Array(32).fill(n)
  const key = mldsa65PublicKeyFromSeedSync(seed)
  seeds.set(toHex(key), seed)
  return key
}
export function signAs(key: Uint8Array, message: Uint8Array): Uint8Array {
  const seed = seeds.get(toHex(key))
  if (!seed) throw new Error('no seed for this key')
  const id = toHex(key) + ':' + toHex(message)
  let sig = signed.get(id)
  if (!sig) signed.set(id, sig = signMLDSA65Sync(seed, message))
  return sig.slice()
}

export interface EscrowParties { readonly buyerKey: Uint8Array; readonly sellerKey: Uint8Array; readonly logId: Bytes32; readonly domainId: string }
export function escrowParties(logId: Bytes32, domainId = 'escrow'): EscrowParties & { buyer: Bytes32; seller: Bytes32; usd: Bytes32 } {
  const buyerKey = ledgerKey(1), sellerKey = ledgerKey(2)
  const buyer = principalId(buyerKey), seller = principalId(sellerKey)
  return { buyerKey, sellerKey, logId, domainId, buyer, seller, usd: resourceId(logId, domainId, buyer, hash('TEST_USD')) }
}
export const cash = (i: number): ObjectRef => ({ objectId: hash('cash ' + i), version: 0n })

/** Ledger genesis: TEST_USD (fixed supply) and `coins` cash objects of 100 owned by the buyer. */
export function escrowGenesis(p: ReturnType<typeof escrowParties>, coins = 1): LedgerGenesis {
  return { logId: p.logId, domainId: p.domainId,
    resources: [{ resourceId: p.usd, originLogId: p.logId, originDomainId: p.domainId, issuerPrincipalId: p.buyer,
      salt: hash('TEST_USD'), kind: 'fungible', displayDecimals: 0, supplyPolicy: 'fixed-genesis',
      maxSupply: null, policyPredicateRef: null, metadataDigest: hash('Test dollars') }],
    objects: Array.from({ length: coins }, (_, i): VersionedObject => ({
      ...cash(i), domainId: p.domainId, ownership: { kind: 'ownedByPrincipal', principalId: p.buyer },
      resources: [{ resourceId: p.usd, fungibleAmount: 100n }], datum: encodeLedgerCbor(nil), capability: null,
      provenance: { originLogId: p.logId, originDomainId: p.domainId, createdTxId: hash('genesis') },
    })) }
}

export function signedAgreement(p: ReturnType<typeof escrowParties>, documentDigest: Bytes32, deadlineMs = 500n): SignedBilateralAgreement {
  const core: BilateralAgreementCore = { documentDigest, documentRef: ['cas', documentDigest], buyer: p.buyer,
    seller: p.seller, arbiter: null, targetLogId: p.logId, targetDomainId: p.domainId, authorityHeight: 1n,
    resourceId: p.usd, amount: 100n, deadlineMs }
  const digest = agreementDigest(core)
  return { core, agreementDigest: digest, buyerSig: signAs(p.buyerKey, agreementMessage(digest)),
    sellerSig: signAs(p.sellerKey, agreementMessage(digest)) }
}

export function escrowIntent(p: ReturnType<typeof escrowParties>, agreement: SignedBilateralAgreement, input: ObjectRef,
    action: EscrowRedeemer, signer: 'buyer' | 'seller' = 'buyer'): IntentBody {
  const { buyer, seller, arbiter, deadlineMs, resourceId, amount } = agreement.core
  const init = action.kind === 'Init'
  const output: ProposedObject = { identity: { kind: 'fresh' }, capability: null,
    ownership: init ? { kind: 'sharedByPredicate', domainId: p.domainId, predicateRef: ESCROW_V1_REF,
      paramsDigest: agreement.agreementDigest } :
      { kind: 'ownedByPrincipal', principalId: action.kind === 'Release' ? seller : buyer },
    resources: [{ resourceId, fungibleAmount: amount }],
    datum: encodeLedgerCbor(init ? encodeEscrowDatum({ buyer, seller, arbiter, resourceId, amount, deadlineMs,
      agreementDigest: agreement.agreementDigest }) : nil) }
  return { logId: p.logId, domainId: p.domainId, authorityHeight: agreement.core.authorityHeight,
    requiredSigners: [signer === 'buyer' ? buyer : seller], consumedInputs: [input], readOnlyRefs: [], proposedOutputs: [output],
    resourceDeltas: [], commandId: null,
    redeemersByTarget: [{ target: { kind: init ? 'output' : 'input', index: 0 },
      redeemer: encodeLedgerCbor(encodeEscrowRedeemer(action)), fuelLimit: 20000n }],
    declaredBounds: { maxFuel: 20000n, maxDatumBytes: 4096, maxOutputs: 32, validFromHeight: null, validUntilHeight: null } }
}
export const outputRef = (body: IntentBody): ObjectRef => ({ objectId: freshObjectId(txId(body), 0), version: 0n })

/** Sign `body` by its required signers (keys among the parties) and carry the agreement. */
export function escrowTransition(p: ReturnType<typeof escrowParties>, body: IntentBody, agreement: SignedBilateralAgreement): LedgerTransition {
  const keys = body.requiredSigners.map(id => toHex(id) === toHex(p.buyer) ? p.buyerKey : p.sellerKey)
  const intent: TransitionIntent = { body, signatures: keys.map(k => signAs(k, intentMessage(body))) }
  // Every key whose signature the transition checks: the required signers and both agreement parties
  const all = [...keys, p.buyerKey, p.sellerKey].filter((k, i, a) => a.findIndex(x => toHex(x) === toHex(k)) === i)
  return { intent, keys: all, agreements: [agreement] }
}

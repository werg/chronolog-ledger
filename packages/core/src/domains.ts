import { array, bytes, encodeLedgerCbor, nil, text, uint, type CborVal } from './cbor.js'
import { encodeAnchorPolicy, anchorPolicyProblem, type AnchorPolicy } from './anchors.js'
import { fixedBytes, prefixedHash, toHex } from './sha256.js'
import { committeeConfigHash, type Bytes32, type CommitteeConfig } from './types.js'

/**
 * Self-sovereign domains: each domain declares, in the authority domain, how it is ordered, what
 * makes it final, which interpreter and proof verifiers it binds, who may write, and its privacy.
 * Consensus is chosen per domain. External engines (a BFT cluster, another chain, a prover) only
 * produce evidence; the pinned verifier named here decides whether that evidence is final.
 */
export type OrderingLane = 'authored-order' | 'settled-sequence'

export type FinalityVerifier =
  /** Chronolog anchor finality: signers named here (a notary, the owners, or a weighted committee). */
  | { readonly kind: 'anchor-quorum'; readonly policy: AnchorPolicy }
  /** A weighted BFT committee's quorum certificates (the ledger's `SettlementQC` transcript). */
  | { readonly kind: 'bft-qc'; readonly committee: CommitteeConfig }
  /** Optimistic: final after an unchallenged window. Declared but not yet verifiable here. */
  | { readonly kind: 'optimistic-challenge'; readonly challengeWindowMs: bigint; readonly verifierRef: Bytes32 }
  /** Finality from another system's checkpoints, checked by a pinned verifier program. Reserved. */
  | { readonly kind: 'external-anchor'; readonly system: string; readonly verifierRef: Bytes32 }
  /** A validity proof per advance, checked by a backend in the proof-backend registry. */
  | { readonly kind: 'zk-validity'; readonly backendId: string; readonly relationId: Bytes32 }

export type DomainPrivacy =
  | { readonly kind: 'public' }
  /** Content encrypted to the domain's members; reserved until the ledger carries encrypted facts. */
  | { readonly kind: 'members-encrypted'; readonly keyTreeRef: Bytes32 }

export interface DomainDeclaration {
  readonly domainId: string
  readonly lane: OrderingLane
  readonly finality: FinalityVerifier
  /** The interpreter that runs the domain's programs, pinned by digest (`CRL_INTERPRETER_SHA256`), or none. */
  readonly interpreter: { readonly kind: 'crl'; readonly sha256: Bytes32 } | null
  /** Proof-backend ids (`ProofBackendDescriptor.backendId`) whose validity evidence the domain accepts. */
  readonly proofBackends: readonly string[]
  /** Who may author facts: any principal the authority registers, or only the listed principals. */
  readonly writers: { readonly kind: 'registered' } | { readonly kind: 'listed'; readonly principals: readonly Bytes32[] }
  readonly privacy: DomainPrivacy
}

/** The verifier program each finality kind names. A replica that does not implement one cannot follow the domain. */
export const FINALITY_VERIFIER_PROGRAMS = {
  'anchor-quorum': 'chronolog/anchor-quorum/v1',
  'bft-qc': 'chronolog-ledger/settlement-qc/v1',
  'optimistic-challenge': 'chronolog-ledger/optimistic-challenge/v1',
  'external-anchor': 'chronolog-ledger/external-anchor/v1',
  'zk-validity': 'chronolog/zk-validity/v1',
} as const

function encodeFinality(f: FinalityVerifier): CborVal {
  const program = text(FINALITY_VERIFIER_PROGRAMS[f.kind])
  switch (f.kind) {
    case 'anchor-quorum': return array([program, bytes(encodeAnchorPolicy(f.policy))])
    case 'bft-qc': return array([program, bytes(committeeConfigHash(f.committee))])
    case 'optimistic-challenge': return array([program, uint(f.challengeWindowMs), bytes(fixedBytes(f.verifierRef))])
    case 'external-anchor': return array([program, text(f.system), bytes(fixedBytes(f.verifierRef))])
    case 'zk-validity': return array([program, text(f.backendId), bytes(fixedBytes(f.relationId))])
  }
}

/** Pinned identity of a domain's finality verifier: its program name and parameters. */
export const finalityVerifierRef = (f: FinalityVerifier): Bytes32 =>
  prefixedHash('chronolog-ledger/finality-verifier/v1', encodeLedgerCbor(encodeFinality(f)))

/** Why a declaration cannot be sealed, or null. */
export function domainDeclarationProblem(d: DomainDeclaration): string | null {
  if (typeof d.domainId !== 'string' || !d.domainId.length || d.domainId.length > 256 || d.domainId === 'authority') return 'domainId'
  if (d.lane !== 'authored-order' && d.lane !== 'settled-sequence') return 'lane'
  if (!d.finality || !(d.finality.kind in FINALITY_VERIFIER_PROGRAMS)) return 'finality'
  if (d.finality.kind === 'anchor-quorum' && anchorPolicyProblem(d.finality.policy)) return 'finality'
  if (d.privacy?.kind !== 'public' && d.privacy?.kind !== 'members-encrypted') return 'privacy'
  if (!Array.isArray(d.proofBackends) || new Set(d.proofBackends).size !== d.proofBackends.length) return 'proofBackends'
  if (d.writers?.kind !== 'registered' && d.writers?.kind !== 'listed') return 'writers'
  try { encodeDomainDeclaration(d) } catch { return 'encoding' }
  return null
}

export function encodeDomainDeclaration(d: DomainDeclaration): Uint8Array {
  return encodeLedgerCbor(array([
    text('chronolog-ledger/domain-declaration/v1'), text(d.domainId), text(d.lane), encodeFinality(d.finality),
    d.interpreter === null ? nil : array([text(d.interpreter.kind), bytes(fixedBytes(d.interpreter.sha256))]),
    array([...d.proofBackends].sort().map(text)),
    d.writers.kind === 'registered' ? array([text('registered')])
      : array([text('listed'), array(d.writers.principals.map(p => toHex(fixedBytes(p))).sort().map(text))]),
    d.privacy.kind === 'public' ? array([text('public')]) : array([text('members-encrypted'), bytes(fixedBytes(d.privacy.keyTreeRef))]),
  ]))
}
export const domainDeclarationHash = (d: DomainDeclaration): Bytes32 =>
  prefixedHash('chronolog-ledger/domain-declaration/v1', encodeDomainDeclaration(d))

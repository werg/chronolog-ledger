import { array, bytes, encodeLedgerCbor, text, uint, type CborVal } from './cbor.js'
import { encodeAnchorPolicy, anchorPolicyProblem, type AnchorPolicy } from './anchors.js'
import { fixedBytes, prefixedHash } from './sha256.js'
import { committeeConfigHash, type Bytes32, type CommitteeConfig } from './types.js'

/**
 * Sovereign domains (Chronolog `docs/SOVEREIGN_DOMAINS.md`). The authority domain states, for each
 * domain, how it is ordered, what makes it final, which interpreters and proof verifiers it uses,
 * and what it exposes. Consensus is chosen per domain. External engines (a BFT cluster, a sequencer,
 * another chain, a prover) only produce evidence; the pinned verifier named here decides.
 */
export type OrderingLane = 'authored-order' | 'settled-sequence'

/** A finality verifier binding: a pinned program and its parameters. */
export type FinalityVerifier =
  /** Nothing becomes final. */
  | { readonly kind: 'none' }
  /** Chronolog anchor finality from the signers of `policy`: a notary, the owners, or a (weighted) committee. */
  | { readonly kind: 'anchor-quorum'; readonly policy: AnchorPolicy }
  /** A weighted BFT committee's quorum certificates over each settled batch (the ledger's `SettlementQC`). */
  | { readonly kind: 'bft-qc'; readonly committee: CommitteeConfig }
  /** A single sequencer's signed batches. */
  | { readonly kind: 'sequencer'; readonly sequencer: Bytes32 }
  /** Batches final after an unchallenged window; fraud proofs go through `proofVerifier`. */
  | { readonly kind: 'optimistic'; readonly challengeWindowMs: bigint; readonly proofVerifier: string }
  /** Inclusion under another system's committed checkpoints, checked by `proofVerifier`. */
  | { readonly kind: 'external-anchor'; readonly system: string; readonly proofVerifier: string }
  /** A validity proof per advance, checked by `proofVerifier` for `relationId`. */
  | { readonly kind: 'zk-validity'; readonly proofVerifier: string; readonly relationId: Bytes32 }

/** Per-domain privacy, one field per concern (SOVEREIGN_DOMAINS.md §6). */
export interface DomainPrivacy {
  readonly content: 'public' | { readonly group: string }
  readonly authorTime: 'shown' | 'sealed'
  readonly author: 'shown' | 'pseudonym'
  readonly hostView: 'store-and-relay' | 'opaque'
  readonly disclosure: { readonly exports: 'none' | 'consented' | 'public' }
}
export const PUBLIC_DOMAIN: DomainPrivacy = Object.freeze({
  content: 'public', authorTime: 'shown', author: 'shown', hostView: 'store-and-relay',
  disclosure: Object.freeze({ exports: 'public' }),
}) as DomainPrivacy

export interface DomainDeclaration {
  readonly domainId: string
  readonly lane: OrderingLane
  readonly finality: FinalityVerifier
  readonly privacy: DomainPrivacy
  /** Names from the log's interpreter registry. */
  readonly interpreters: readonly string[]
  /** Names from the log's proof-verifier registry. */
  readonly proofVerifiers: readonly string[]
}

/** An entry of the interpreter or proof-verifier registry kept in the authority domain. */
export interface RegistryEntry {
  readonly registry: 'interpreter' | 'proof'
  readonly name: string
  /** Digest of the pinned program (for the CRL interpreter, `CRL_INTERPRETER_SHA256`). */
  readonly ref: Bytes32
  readonly profile: string
}

/** The pinned program each finality kind names. A replica that does not implement one cannot follow the domain. */
export const FINALITY_VERIFIER_PROGRAMS = {
  'none': 'chronolog/finality/none',
  'anchor-quorum': 'chronolog/finality/anchor-quorum',
  'bft-qc': 'chronolog/finality/bft-qc',
  'sequencer': 'chronolog/finality/sequencer',
  'optimistic': 'chronolog/finality/optimistic',
  'external-anchor': 'chronolog/finality/external-anchor',
  'zk-validity': 'chronolog/finality/zk-validity',
} as const

/** The program a binding runs; an anchor policy with unequal weights is the `weighted-anchors` program. */
export function finalityProgram(f: FinalityVerifier): string {
  if (f.kind === 'anchor-quorum' && f.policy.signers.some(s => s.weight !== 1n)) return 'chronolog/finality/weighted-anchors'
  return FINALITY_VERIFIER_PROGRAMS[f.kind]
}

function encodeFinality(f: FinalityVerifier): CborVal {
  const program = text(finalityProgram(f))
  switch (f.kind) {
    case 'none': return array([program])
    case 'anchor-quorum': return array([program, bytes(encodeAnchorPolicy(f.policy))])
    case 'bft-qc': return array([program, bytes(committeeConfigHash(f.committee))])
    case 'sequencer': return array([program, bytes(fixedBytes(f.sequencer))])
    case 'optimistic': return array([program, uint(f.challengeWindowMs), text(f.proofVerifier)])
    case 'external-anchor': return array([program, text(f.system), text(f.proofVerifier)])
    case 'zk-validity': return array([program, text(f.proofVerifier), bytes(fixedBytes(f.relationId))])
  }
}

/** Pinned identity of a finality binding: its program and parameters. */
export const finalityVerifierRef = (f: FinalityVerifier): Bytes32 =>
  prefixedHash('chronolog-ledger/finality-verifier/v1', encodeLedgerCbor(encodeFinality(f)))

const names = (xs: readonly string[]) => Array.isArray(xs) && xs.every(x => typeof x === 'string' && x.length > 0) &&
  new Set(xs).size === xs.length

function privacyProblem(p: DomainPrivacy): boolean {
  return !p || !(p.content === 'public' || (typeof p.content === 'object' && typeof p.content.group === 'string' && !!p.content.group)) ||
    !['shown', 'sealed'].includes(p.authorTime) || !['shown', 'pseudonym'].includes(p.author) ||
    !['store-and-relay', 'opaque'].includes(p.hostView) || !['none', 'consented', 'public'].includes(p.disclosure?.exports)
}

/** Why a declaration cannot be made, or null. */
export function domainDeclarationProblem(d: DomainDeclaration): string | null {
  if (typeof d.domainId !== 'string' || !d.domainId.length || d.domainId.length > 256 || d.domainId === 'authority') return 'domainId'
  if (d.lane !== 'authored-order' && d.lane !== 'settled-sequence') return 'lane'
  if (!d.finality || !Object.hasOwn(FINALITY_VERIFIER_PROGRAMS, d.finality.kind)) return 'finality'
  if (d.finality.kind === 'anchor-quorum' && anchorPolicyProblem(d.finality.policy)) return 'finality'
  // Anchor finality decides a time cut; batch verifiers decide heights.
  const timeCut = d.finality.kind === 'none' || d.finality.kind === 'anchor-quorum'
  if ((d.lane === 'authored-order') !== timeCut && d.finality.kind !== 'none') return 'lane'
  if (privacyProblem(d.privacy)) return 'privacy'
  if (!names(d.interpreters)) return 'interpreters'
  if (!names(d.proofVerifiers)) return 'proofVerifiers'
  if ('proofVerifier' in d.finality && !d.proofVerifiers.includes(d.finality.proofVerifier)) return 'proofVerifiers'
  try { encodeDomainDeclaration(d) } catch { return 'encoding' }
  return null
}

function encodePrivacy(p: DomainPrivacy): CborVal {
  return array([p.content === 'public' ? text('public') : array([text('group'), text(p.content.group)]),
    text(p.authorTime), text(p.author), text(p.hostView), text(p.disclosure.exports)])
}

export function encodeDomainDeclaration(d: DomainDeclaration): Uint8Array {
  return encodeLedgerCbor(array([
    text('chronolog-ledger/domain-declaration/v1'), text(d.domainId), text(d.lane), encodeFinality(d.finality),
    encodePrivacy(d.privacy), array([...d.interpreters].sort().map(text)), array([...d.proofVerifiers].sort().map(text)),
  ]))
}
export const domainDeclarationHash = (d: DomainDeclaration): Bytes32 =>
  prefixedHash('chronolog-ledger/domain-declaration/v1', encodeDomainDeclaration(d))

export function registryEntryProblem(e: RegistryEntry): string | null {
  if (e.registry !== 'interpreter' && e.registry !== 'proof') return 'registry'
  if (typeof e.name !== 'string' || !e.name.length || typeof e.profile !== 'string' || !e.profile.length) return 'name'
  try { fixedBytes(e.ref) } catch { return 'ref' }
  return null
}

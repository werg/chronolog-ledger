import {
  codec, compareBytes, equalBytes, fixedBytes, prefixedHash, sha256, toHex,
} from '@chronolog-ledger/core'

/**
 * Auto-computed Trust Receipts & Provenance Graphs (Spec 18 §4, Spec 21 §5).
 *
 * A TrustReceipt is never written by hand. Given a root artifact hash, a content-addressed
 * set of `ArtifactClaim` nodes, and a verifier-supplied `TrustPolicy`, `composeTrustReceipt`
 * walks the dependency DAG fail-closed, validates axiom discipline and multi-checker policies,
 * and derives the minimal residual TCB (`residualTrust`) and deterministic `receiptId`.
 */

export const TRUST_RECEIPT_TAG = 'chronolog-ledger/trust-receipt/v1'
export const ARTIFACT_CLAIM_TAG = 'chronolog-ledger/artifact-claim/v1'
export const PROOF_ATTESTATION_TAG = 'chronolog-ledger/proof-attestation/v1'
export const TRUST_POLICY_TAG = 'chronolog-ledger/trust-policy/v1'

/** The three axioms permitted by Chronolog Ledger's Lean proofs (`AGENTS.md`, `CheckAxioms.lean`). */
export const STANDARD_LEAN_AXIOMS = ['Classical.choice', 'Quot.sound', 'propext'] as const

export const CheckerKernel = codec.oneOf('lean', 'nanoda', 'rattle', 'risc0')
export type CheckerKernel = codec.Of<typeof CheckerKernel>

export const ArtifactRole = codec.oneOf(
  'ledger-rules',
  'contract',
  'law',
  'ui',
  'library-pack',
  'guard',
  'tool-pkg',
  'release',
  'source',
  'other',
)
export type ArtifactRole = codec.Of<typeof ArtifactRole>

export const EvidenceKind = codec.choice({
  proved: {
    checker: CheckerKernel,
    checkerModuleRef: codec.id,
    statementIds: codec.list(codec.str),
    axioms: codec.list(codec.str),
    proofRef: codec.id,
  },
  compared: {
    suiteName: codec.str,
    suiteRef: codec.id,
    referenceEngine: codec.str,
    casesPassed: codec.u32,
    parityDigest: codec.id,
  },
  attested: {
    authorityKind: codec.oneOf('quorum', 'tee', 'browser-matrix'),
    threshold: codec.u32,
    signers: codec.list(codec.id),
    attestationRef: codec.id,
    note: codec.str,
  },
  trusted: {
    component: codec.str,
    reason: codec.str,
    scope: codec.str,
  },
})
export type EvidenceKind = codec.Of<typeof EvidenceKind>

export const ProofAttestation = codec.record({
  artifactRef: codec.id,
  checker: CheckerKernel,
  checkerModuleRef: codec.id,
  statementIds: codec.list(codec.str),
  axioms: codec.list(codec.str),
  proofRef: codec.id,
  marks: codec.nullable(codec.id),
  verdict: codec.oneOf('passed', 'refused'),
})
export type ProofAttestation = codec.Of<typeof ProofAttestation>

export const ArtifactClaim = codec.record({
  artifactRef: codec.id,
  label: codec.str,
  role: ArtifactRole,
  dependencies: codec.list(codec.id),
  evidence: codec.list(EvidenceKind),
})
export type ArtifactClaim = codec.Of<typeof ArtifactClaim>

export const ResidualTrustCategory = codec.oneOf(
  'trusted-tcb',
  'checker-kernel',
  'differential-comparison',
  'external-attestation',
)
export type ResidualTrustCategory = codec.Of<typeof ResidualTrustCategory>

export const ResidualTrustItem = codec.record({
  category: ResidualTrustCategory,
  component: codec.str,
  reason: codec.str,
  ref: codec.nullable(codec.id),
  artifactRefs: codec.list(codec.id),
})
export type ResidualTrustItem = codec.Of<typeof ResidualTrustItem>

export const TrustReceiptBody = codec.record({
  rootArtifactRef: codec.id,
  nodes: codec.list(ArtifactClaim),
  checkersUsed: codec.list(CheckerKernel),
  residualTrust: codec.list(ResidualTrustItem),
  policyDigest: codec.id,
})
export type TrustReceiptBody = codec.Of<typeof TrustReceiptBody>

export const TrustReceipt = codec.record({
  receiptId: codec.id,
  rootArtifactRef: codec.id,
  nodes: codec.list(ArtifactClaim),
  checkersUsed: codec.list(CheckerKernel),
  residualTrust: codec.list(ResidualTrustItem),
  policyDigest: codec.id,
})
export type TrustReceipt = codec.Of<typeof TrustReceipt>

/** Canonical CBOR representation of the policy parameters committed into `policyDigest`. */
const CanonicalTrustPolicy = codec.record({
  requiredCheckers: codec.list(CheckerKernel),
  multiCheckerRoles: codec.nullable(codec.list(ArtifactRole)),
  requireProvedRoot: codec.flag,
  allowedLeanAxioms: codec.list(codec.str),
  pinnedCheckers: codec.asRecordOf(codec.id),
  allowCompared: codec.flag,
  allowAttested: codec.flag,
  allowTrusted: codec.flag,
  maxDepth: codec.u32,
})

/** Verifier-supplied pins and rules (Spec 01: never taken from untrusted evidence). */
export interface TrustPolicy {
  /** Proof checkers that must all confirm every subject proved node (e.g. `['lean', 'nanoda']`). */
  readonly requiredCheckers?: readonly CheckerKernel[]
  /** If set, `requiredCheckers` applies to nodes with these roles; otherwise to every node carrying `'proved'` evidence. */
  readonly multiCheckerRoles?: readonly ArtifactRole[]
  /** Require the root artifact itself to carry `'proved'` evidence. Default: `false`. */
  readonly requireProvedRoot?: boolean
  /** Permitted axioms for Lean / Nanoda proofs. Default: `['Classical.choice', 'Quot.sound', 'propext']`. */
  readonly allowedLeanAxioms?: readonly string[]
  /** Optional pinned module hashes for specific checker kernels. */
  readonly pinnedCheckers?: Readonly<Partial<Record<CheckerKernel, Uint8Array>>>
  /** Optional map of hex `artifactRef` -> exact raw bytes to verify content hashes against. */
  readonly verifyBytes?: ReadonlyMap<string, Uint8Array>
  /** Optional custom content hash function used with `verifyBytes`. Default: `sha256`. */
  readonly hashArtifact?: (bytes: Uint8Array) => Uint8Array
  /** Permit `'compared'` differential-parity evidence. Default: `true`. */
  readonly allowCompared?: boolean
  /** Permit `'attested'` quorum/TEE/browser-matrix evidence. Default: `true`. */
  readonly allowAttested?: boolean
  /** Permit `'trusted'` residual-TCB evidence. Default: `true`. */
  readonly allowTrusted?: boolean
  /** Maximum DAG depth allowed. Default: `32`. */
  readonly maxDepth?: number
}

export type TrustReceiptErrorCode =
  | 'INVALID_REF'
  | 'MISSING_ARTIFACT'
  | 'HASH_MISMATCH'
  | 'CONFLICTING_CLAIM'
  | 'CYCLE_DETECTED'
  | 'MAX_DEPTH_EXCEEDED'
  | 'EMPTY_EVIDENCE'
  | 'INVALID_EVIDENCE'
  | 'FORBIDDEN_AXIOM'
  | 'UNPINNED_CHECKER'
  | 'MISSING_REQUIRED_CHECKER'
  | 'CHECKER_STATEMENT_MISMATCH'
  | 'DISALLOWED_EVIDENCE'
  | 'UNPROVED_ROOT'

export class TrustReceiptError extends Error {
  constructor(readonly code: TrustReceiptErrorCode, message: string) {
    super(`trust-receipt [${code}]: ${message}`)
    this.name = 'TrustReceiptError'
  }
}

export const artifactClaimId = (claim: ArtifactClaim): Uint8Array =>
  prefixedHash(ARTIFACT_CLAIM_TAG, ArtifactClaim.encode(claim))

export const proofAttestationId = (attestation: ProofAttestation): Uint8Array =>
  prefixedHash(PROOF_ATTESTATION_TAG, ProofAttestation.encode(attestation))

export const trustReceiptId = (body: TrustReceiptBody): Uint8Array =>
  prefixedHash(TRUST_RECEIPT_TAG, TrustReceiptBody.encode(body))

/** Convert a passing `ProofAttestation` into a `'proved'` `EvidenceKind`. Refuses non-passing attestations. */
export function attestationToEvidence(attestation: ProofAttestation): Extract<EvidenceKind, { readonly kind: 'proved' }> {
  if (attestation.verdict !== 'passed') {
    throw new TrustReceiptError('INVALID_EVIDENCE', `cannot convert refused attestation for ${toHex(attestation.artifactRef)}`)
  }
  return {
    kind: 'proved',
    checker: attestation.checker,
    checkerModuleRef: attestation.checkerModuleRef,
    statementIds: [...attestation.statementIds],
    axioms: [...attestation.axioms],
    proofRef: attestation.proofRef,
  }
}

/** Recompute and verify a `TrustReceipt`'s content-addressed `receiptId`. */
export function verifyTrustReceiptId(receipt: TrustReceipt): boolean {
  const expected = trustReceiptId({
    rootArtifactRef: receipt.rootArtifactRef,
    nodes: receipt.nodes,
    checkersUsed: receipt.checkersUsed,
    residualTrust: receipt.residualTrust,
    policyDigest: receipt.policyDigest,
  })
  return equalBytes(receipt.receiptId, expected)
}

function uniqueSortedStrings(items: readonly string[]): string[] {
  return [...new Set(items)].sort()
}

function uniqueSortedIds(ids: readonly Uint8Array[]): Uint8Array[] {
  const checked = ids.map(x => fixedBytes(x, 32))
  checked.sort(compareBytes)
  const out: Uint8Array[] = []
  for (const x of checked) {
    const prev = out[out.length - 1]
    if (!prev || !equalBytes(prev, x)) out.push(x)
  }
  return out
}

function canonicalizeEvidence(ev: EvidenceKind): EvidenceKind {
  switch (ev.kind) {
    case 'proved':
      return {
        kind: 'proved',
        checker: ev.checker,
        checkerModuleRef: fixedBytes(ev.checkerModuleRef, 32),
        statementIds: uniqueSortedStrings(ev.statementIds),
        axioms: uniqueSortedStrings(ev.axioms),
        proofRef: fixedBytes(ev.proofRef, 32),
      }
    case 'compared':
      return {
        kind: 'compared',
        suiteName: ev.suiteName,
        suiteRef: fixedBytes(ev.suiteRef, 32),
        referenceEngine: ev.referenceEngine,
        casesPassed: ev.casesPassed,
        parityDigest: fixedBytes(ev.parityDigest, 32),
      }
    case 'attested':
      return {
        kind: 'attested',
        authorityKind: ev.authorityKind,
        threshold: ev.threshold,
        signers: uniqueSortedIds(ev.signers),
        attestationRef: fixedBytes(ev.attestationRef, 32),
        note: ev.note,
      }
    case 'trusted':
      return {
        kind: 'trusted',
        component: ev.component,
        reason: ev.reason,
        scope: ev.scope,
      }
  }
}

function canonicalizeClaim(claim: ArtifactClaim): ArtifactClaim {
  const normalizedEvidence = claim.evidence.map(canonicalizeEvidence)
  normalizedEvidence.sort((a, b) => compareBytes(EvidenceKind.encode(a), EvidenceKind.encode(b)))
  return {
    artifactRef: fixedBytes(claim.artifactRef, 32),
    label: claim.label,
    role: claim.role,
    dependencies: uniqueSortedIds(claim.dependencies),
    evidence: normalizedEvidence,
  }
}

interface ResolvedPolicy {
  readonly requiredCheckers: readonly CheckerKernel[]
  readonly multiCheckerRoles: readonly ArtifactRole[] | null
  readonly requireProvedRoot: boolean
  readonly allowedLeanAxioms: ReadonlySet<string>
  readonly pinnedCheckers: Readonly<Record<string, Uint8Array>>
  readonly verifyBytes: ReadonlyMap<string, Uint8Array> | undefined
  readonly hashArtifact: (bytes: Uint8Array) => Uint8Array
  readonly allowCompared: boolean
  readonly allowAttested: boolean
  readonly allowTrusted: boolean
  readonly maxDepth: number
  readonly policyDigest: Uint8Array
}

function resolvePolicy(policy: TrustPolicy): ResolvedPolicy {
  const requiredCheckers = [...new Set(policy.requiredCheckers ?? [])].sort() as CheckerKernel[]
  const multiCheckerRoles = policy.multiCheckerRoles
    ? ([...new Set(policy.multiCheckerRoles)].sort() as ArtifactRole[])
    : null
  const requireProvedRoot = policy.requireProvedRoot ?? false
  const allowedLeanList = uniqueSortedStrings(policy.allowedLeanAxioms ?? STANDARD_LEAN_AXIOMS)
  const pinnedEntries: [string, Uint8Array][] = []
  if (policy.pinnedCheckers) {
    for (const [k, v] of Object.entries(policy.pinnedCheckers)) {
      if (v !== undefined) pinnedEntries.push([k, fixedBytes(v, 32)])
    }
  }
  pinnedEntries.sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0))
  const pinnedCheckers = Object.fromEntries(pinnedEntries)
  const allowCompared = policy.allowCompared ?? true
  const allowAttested = policy.allowAttested ?? true
  const allowTrusted = policy.allowTrusted ?? true
  const maxDepth = policy.maxDepth ?? 32
  if (!Number.isInteger(maxDepth) || maxDepth < 1 || maxDepth > 256) {
    throw new TrustReceiptError('INVALID_EVIDENCE', `invalid maxDepth: ${maxDepth}`)
  }

  const policyDigest = prefixedHash(
    TRUST_POLICY_TAG,
    CanonicalTrustPolicy.encode({
      requiredCheckers,
      multiCheckerRoles,
      requireProvedRoot,
      allowedLeanAxioms: allowedLeanList,
      pinnedCheckers,
      allowCompared,
      allowAttested,
      allowTrusted,
      maxDepth,
    }),
  )

  return {
    requiredCheckers,
    multiCheckerRoles,
    requireProvedRoot,
    allowedLeanAxioms: new Set(allowedLeanList),
    pinnedCheckers,
    verifyBytes: policy.verifyBytes,
    hashArtifact: policy.hashArtifact ?? sha256,
    allowCompared,
    allowAttested,
    allowTrusted,
    maxDepth,
    policyDigest,
  }
}

function indexClaims(claims: readonly ArtifactClaim[] | ReadonlyMap<string, ArtifactClaim>): Map<string, ArtifactClaim> {
  const byHex = new Map<string, ArtifactClaim>()
  const add = (claim: ArtifactClaim, expectedKeyHex?: string) => {
    let normalized: ArtifactClaim
    try {
      normalized = canonicalizeClaim(claim)
    } catch (error) {
      throw new TrustReceiptError('INVALID_REF', error instanceof Error ? error.message : 'invalid artifact ref')
    }
    const hex = toHex(normalized.artifactRef)
    if (expectedKeyHex !== undefined && expectedKeyHex.toLowerCase() !== hex) {
      throw new TrustReceiptError(
        'HASH_MISMATCH',
        `claim map key ${expectedKeyHex} does not match artifactRef ${hex}`,
      )
    }
    const existing = byHex.get(hex)
    if (existing) {
      if (!equalBytes(ArtifactClaim.encode(existing), ArtifactClaim.encode(normalized))) {
        throw new TrustReceiptError('CONFLICTING_CLAIM', `conflicting claims provided for artifact ${hex}`)
      }
      return
    }
    byHex.set(hex, normalized)
  }

  if (claims instanceof Map) {
    for (const [keyHex, claim] of claims.entries()) add(claim, keyHex)
  } else {
    for (const claim of claims as readonly ArtifactClaim[]) add(claim)
  }
  return byHex
}

function validateNodeEvidence(claim: ArtifactClaim, isRoot: boolean, policy: ResolvedPolicy): void {
  const hex = toHex(claim.artifactRef)
  if (claim.evidence.length === 0) {
    throw new TrustReceiptError('EMPTY_EVIDENCE', `artifact ${claim.label} (${hex}) has no evidence`)
  }

  const provedByChecker = new Map<CheckerKernel, Set<string>>()

  for (const ev of claim.evidence) {
    if (ev.kind === 'proved') {
      if (ev.statementIds.length === 0) {
        throw new TrustReceiptError('INVALID_EVIDENCE', `proved evidence for ${claim.label} (${hex}) names no statements`)
      }
      const pinned = policy.pinnedCheckers[ev.checker]
      if (pinned && !equalBytes(ev.checkerModuleRef, pinned)) {
        throw new TrustReceiptError(
          'UNPINNED_CHECKER',
          `checker ${ev.checker} on ${claim.label} uses ${toHex(ev.checkerModuleRef)}, expected pinned ${toHex(pinned)}`,
        )
      }
      if (ev.checker === 'lean' || ev.checker === 'nanoda') {
        for (const ax of ev.axioms) {
          if (!policy.allowedLeanAxioms.has(ax)) {
            throw new TrustReceiptError(
              'FORBIDDEN_AXIOM',
              `artifact ${claim.label} (${hex}) uses forbidden ${ev.checker} axiom "${ax}"`,
            )
          }
        }
      }
      let statements = provedByChecker.get(ev.checker)
      if (!statements) {
        statements = new Set<string>()
        provedByChecker.set(ev.checker, statements)
      }
      for (const s of ev.statementIds) statements.add(s)
    } else if (ev.kind === 'compared') {
      if (!policy.allowCompared) {
        throw new TrustReceiptError('DISALLOWED_EVIDENCE', `compared evidence disallowed for ${claim.label} (${hex})`)
      }
      if (ev.casesPassed === 0) {
        throw new TrustReceiptError('INVALID_EVIDENCE', `compared evidence for ${claim.label} (${hex}) has 0 cases passed`)
      }
    } else if (ev.kind === 'attested') {
      if (!policy.allowAttested) {
        throw new TrustReceiptError('DISALLOWED_EVIDENCE', `attested evidence disallowed for ${claim.label} (${hex})`)
      }
      if (ev.threshold === 0 || ev.signers.length < ev.threshold) {
        throw new TrustReceiptError(
          'INVALID_EVIDENCE',
          `attested evidence for ${claim.label} (${hex}) has invalid quorum ${ev.threshold}/${ev.signers.length}`,
        )
      }
    } else if (ev.kind === 'trusted') {
      if (!policy.allowTrusted) {
        throw new TrustReceiptError('DISALLOWED_EVIDENCE', `trusted evidence disallowed for ${claim.label} (${hex})`)
      }
      if (ev.component.trim().length === 0 || ev.reason.trim().length === 0) {
        throw new TrustReceiptError('INVALID_EVIDENCE', `trusted evidence for ${claim.label} (${hex}) requires component and reason`)
      }
    }
  }

  if (isRoot && policy.requireProvedRoot && provedByChecker.size === 0) {
    throw new TrustReceiptError('UNPROVED_ROOT', `root artifact ${claim.label} (${hex}) has no proved evidence`)
  }

  const subjectToMultiChecker =
    policy.requiredCheckers.length > 0 &&
    (policy.multiCheckerRoles !== null
      ? policy.multiCheckerRoles.includes(claim.role)
      : provedByChecker.size > 0 || (isRoot && policy.requireProvedRoot))

  if (subjectToMultiChecker) {
    for (const req of policy.requiredCheckers) {
      if (!provedByChecker.has(req)) {
        throw new TrustReceiptError(
          'MISSING_REQUIRED_CHECKER',
          `artifact ${claim.label} (${hex}) missing required checker "${req}"`,
        )
      }
    }
    const primary = policy.requiredCheckers[0]!
    const primaryStatements = provedByChecker.get(primary)!
    for (const req of policy.requiredCheckers.slice(1)) {
      const otherStatements = provedByChecker.get(req)!
      if (
        primaryStatements.size !== otherStatements.size ||
        [...primaryStatements].some(s => !otherStatements.has(s))
      ) {
        throw new TrustReceiptError(
          'CHECKER_STATEMENT_MISMATCH',
          `checkers "${primary}" and "${req}" disagree on proved statements for ${claim.label} (${hex})`,
        )
      }
    }
  }
}

/**
 * Walk the content-addressed dependency DAG starting at `rootArtifact`, validate every node
 * against `policy`, and derive the minimal `residualTrust` list and deterministic `receiptId`.
 */
export function composeTrustReceipt(
  rootArtifact: Uint8Array,
  claims: readonly ArtifactClaim[] | ReadonlyMap<string, ArtifactClaim>,
  policy: TrustPolicy = {},
): TrustReceipt {
  let rootRef: Uint8Array
  try {
    rootRef = fixedBytes(rootArtifact, 32)
  } catch (error) {
    throw new TrustReceiptError('INVALID_REF', error instanceof Error ? error.message : 'invalid root artifact ref')
  }

  const resolved = resolvePolicy(policy)
  const byHex = indexClaims(claims)

  const visiting = new Set<string>()
  const visited = new Set<string>()
  const stack: string[] = []
  const orderedNodes: ArtifactClaim[] = []

  const visit = (ref: Uint8Array, depth: number, isRoot: boolean): void => {
    if (depth > resolved.maxDepth) {
      throw new TrustReceiptError('MAX_DEPTH_EXCEEDED', `dependency depth exceeded ${resolved.maxDepth}`)
    }
    const hex = toHex(ref)
    if (visiting.has(hex)) {
      const start = stack.indexOf(hex)
      const cycle = [...stack.slice(start), hex].map(h => h.slice(0, 12)).join(' -> ')
      throw new TrustReceiptError('CYCLE_DETECTED', `dependency cycle detected: ${cycle}`)
    }
    if (visited.has(hex)) return

    const claim = byHex.get(hex)
    if (!claim) {
      throw new TrustReceiptError('MISSING_ARTIFACT', `missing claim for artifact ${hex}`)
    }

    if (resolved.verifyBytes?.has(hex)) {
      const rawBytes = resolved.verifyBytes.get(hex)!
      const computed = resolved.hashArtifact(rawBytes)
      if (!equalBytes(computed, claim.artifactRef)) {
        throw new TrustReceiptError(
          'HASH_MISMATCH',
          `actual bytes for ${claim.label} (${hex}) hash to ${toHex(computed)}`,
        )
      }
    }

    visiting.add(hex)
    stack.push(hex)

    // `claim.dependencies` is already canonically sorted by `compareBytes`.
    for (const dep of claim.dependencies) {
      visit(dep, depth + 1, false)
    }

    validateNodeEvidence(claim, isRoot, resolved)

    stack.pop()
    visiting.delete(hex)
    visited.add(hex)
    orderedNodes.push(claim)
  }

  visit(rootRef, 0, true)

  // Automatically derive minimal deduplicated residual TCB and checkers used.
  const checkersSet = new Set<CheckerKernel>()
  const residualMap = new Map<
    string,
    {
      readonly category: ResidualTrustCategory
      readonly component: string
      readonly reason: string
      readonly ref: Uint8Array | null
      readonly artifactRefs: Map<string, Uint8Array>
    }
  >()

  const addResidual = (
    category: ResidualTrustCategory,
    component: string,
    reason: string,
    ref: Uint8Array | null,
    artifactRef: Uint8Array,
  ) => {
    const refHex = ref ? toHex(ref) : 'null'
    const key = `${category}\0${component}\0${reason}\0${refHex}`
    let entry = residualMap.get(key)
    if (!entry) {
      entry = { category, component, reason, ref, artifactRefs: new Map() }
      residualMap.set(key, entry)
    }
    entry.artifactRefs.set(toHex(artifactRef), artifactRef)
  }

  for (const node of orderedNodes) {
    for (const ev of node.evidence) {
      switch (ev.kind) {
        case 'proved':
          checkersSet.add(ev.checker)
          addResidual(
            'checker-kernel',
            `checker:${ev.checker}`,
            `proof checker kernel (${ev.checker})`,
            ev.checkerModuleRef,
            node.artifactRef,
          )
          break
        case 'compared':
          addResidual(
            'differential-comparison',
            ev.suiteName,
            `compared against ${ev.referenceEngine} (${ev.casesPassed} cases)`,
            ev.suiteRef,
            node.artifactRef,
          )
          break
        case 'attested':
          addResidual(
            'external-attestation',
            `${ev.authorityKind}:${ev.threshold}-of-${ev.signers.length}`,
            ev.note,
            ev.attestationRef,
            node.artifactRef,
          )
          break
        case 'trusted':
          addResidual(
            'trusted-tcb',
            ev.component,
            `${ev.reason} [scope: ${ev.scope}]`,
            null,
            node.artifactRef,
          )
          break
      }
    }
  }

  const checkersUsed = [...checkersSet].sort() as CheckerKernel[]
  const residualTrust: ResidualTrustItem[] = [...residualMap.values()]
    .map(item => ({
      category: item.category,
      component: item.component,
      reason: item.reason,
      ref: item.ref,
      artifactRefs: [...item.artifactRefs.values()].sort(compareBytes),
    }))
    .sort((a, b) => {
      if (a.category !== b.category) return a.category < b.category ? -1 : 1
      if (a.component !== b.component) return a.component < b.component ? -1 : 1
      const aRef = a.ref ? toHex(a.ref) : ''
      const bRef = b.ref ? toHex(b.ref) : ''
      if (aRef !== bRef) return aRef < bRef ? -1 : 1
      return a.reason < b.reason ? -1 : a.reason > b.reason ? 1 : 0
    })

  const body: TrustReceiptBody = {
    rootArtifactRef: rootRef,
    nodes: orderedNodes,
    checkersUsed,
    residualTrust,
    policyDigest: resolved.policyDigest,
  }
  const receiptId = trustReceiptId(body)
  return { receiptId, ...body }
}

/** Produce a concise human-readable security posture summary for a `TrustReceipt`. */
export function formatTrustSummary(receipt: TrustReceipt): string {
  const short = (b: Uint8Array) => toHex(b).slice(0, 12)
  const root = receipt.nodes.find(n => equalBytes(n.artifactRef, receipt.rootArtifactRef))
  const provedCount = receipt.nodes.filter(n => n.evidence.some(e => e.kind === 'proved')).length
  const tcbCount = receipt.residualTrust.filter(r => r.category === 'trusted-tcb').length
  const checkers = receipt.checkersUsed.length > 0 ? receipt.checkersUsed.join(', ') : 'none'

  const lines: string[] = [
    `Trust Receipt ${short(receipt.receiptId)}`,
    `Root: ${root ? `${root.label} (${root.role})` : 'unknown'} [${short(receipt.rootArtifactRef)}]`,
    `Artifacts: ${receipt.nodes.length} total, ${provedCount} proved | Checkers: ${checkers} | Residual TCB items: ${tcbCount}`,
  ]

  if (receipt.residualTrust.length === 0) {
    lines.push('Residual Trust: none')
  } else {
    lines.push('Residual Trust:')
    for (const item of receipt.residualTrust) {
      const refSuffix = item.ref ? ` [${short(item.ref)}]` : ''
      lines.push(
        `  - [${item.category}] ${item.component}${refSuffix}: ${item.reason} (${item.artifactRefs.length} artifact${item.artifactRefs.length === 1 ? '' : 's'})`,
      )
    }
  }
  return lines.join('\n')
}

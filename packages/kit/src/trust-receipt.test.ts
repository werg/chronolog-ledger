import { describe, expect, it } from 'vitest'
import { equalBytes, sha256, toHex, utf8 } from '@chronolog-ledger/core'
import {
  ArtifactClaim,
  artifactClaimId,
  attestationToEvidence,
  composeTrustReceipt,
  EvidenceKind,
  formatTrustSummary,
  ProofAttestation,
  proofAttestationId,
  STANDARD_LEAN_AXIOMS,
  TrustReceipt,
  TrustReceiptError,
  verifyTrustReceiptId,
} from './trust-receipt.js'

const hash = (label: string): Uint8Array => sha256(utf8(label))

const LEAN_MOD = hash('pkg/lean-program.wasm@v4.14')
const NANODA_MOD = hash('pkg/nanoda.wasm@v1.0')
const RATTLE_MOD = hash('pkg/rattle-checker.wasm@v1.0')

describe('trust receipts & provenance graphs (Spec 18 §4, Spec 21 §5)', () => {
  it('composes a deterministic DAG receipt, deduplicates residual TCB, and round-trips canonical CBOR', () => {
    const browserRef = hash('tcb:browser-device')
    const rulesRef = hash('artifact:ledger-rules.wasm')
    const contractRef = hash('artifact:market.wasm')
    const libPackRef = hash('artifact:mui-pack-v1')
    const uiRef = hash('artifact:pay-ui-release')

    const claims: ArtifactClaim[] = [
      {
        artifactRef: browserRef,
        label: 'Browser & Passkey Hardware',
        role: 'other',
        dependencies: [],
        evidence: [
          { kind: 'trusted', component: 'browser-passkey', reason: 'user device & WebAuthn', scope: 'local-signing' },
        ],
      },
      {
        artifactRef: rulesRef,
        label: 'Ledger Kernel Rules',
        role: 'ledger-rules',
        dependencies: [],
        evidence: [
          {
            kind: 'proved',
            checker: 'lean',
            checkerModuleRef: LEAN_MOD,
            statementIds: ['ChronologLedger.Conservation.conserves_all', 'Window.never_more_than_shown'],
            axioms: ['propext', 'Classical.choice', 'Quot.sound'],
            proofRef: hash('proof:rules-lean'),
          },
          {
            kind: 'proved',
            checker: 'nanoda',
            checkerModuleRef: NANODA_MOD,
            statementIds: ['Window.never_more_than_shown', 'ChronologLedger.Conservation.conserves_all'],
            axioms: ['Quot.sound', 'propext', 'Classical.choice'],
            proofRef: hash('proof:rules-nanoda'),
          },
          {
            kind: 'compared',
            suiteName: 'review-parity',
            suiteRef: hash('suite:review-parity'),
            referenceEngine: 'Lean4-spec',
            casesPassed: 512,
            parityDigest: hash('parity:review-512'),
          },
        ],
      },
      {
        artifactRef: contractRef,
        label: 'Pool Market Contract',
        role: 'contract',
        dependencies: [rulesRef],
        evidence: [
          {
            kind: 'proved',
            checker: 'lean',
            checkerModuleRef: LEAN_MOD,
            statementIds: ['Market.always_can_leave', 'Market.my_share_keeps'],
            axioms: ['propext'],
            proofRef: hash('proof:market-lean'),
          },
          {
            kind: 'proved',
            checker: 'nanoda',
            checkerModuleRef: NANODA_MOD,
            statementIds: ['Market.my_share_keeps', 'Market.always_can_leave'],
            axioms: ['propext'],
            proofRef: hash('proof:market-nanoda'),
          },
        ],
      },
      {
        artifactRef: libPackRef,
        label: 'MUI Library Pack',
        role: 'library-pack',
        dependencies: [browserRef],
        evidence: [
          {
            kind: 'attested',
            authorityKind: 'browser-matrix',
            threshold: 3,
            signers: [hash('runner:chromium'), hash('runner:firefox'), hash('runner:webkit')],
            attestationRef: hash('att:3-browser-hostile'),
            note: 'Chromium, Firefox, and WebKit hostile covering & contrast suite passed',
          },
        ],
      },
      {
        artifactRef: uiRef,
        label: 'Verified Pool UI',
        role: 'ui',
        dependencies: [libPackRef, contractRef],
        evidence: [
          {
            kind: 'proved',
            checker: 'lean',
            checkerModuleRef: LEAN_MOD,
            statementIds: ['PoolUi.from_press_to_ledger', 'PoolUi.TruthfulFinality'],
            axioms: [...STANDARD_LEAN_AXIOMS],
            proofRef: hash('proof:ui-lean'),
          },
          {
            kind: 'proved',
            checker: 'nanoda',
            checkerModuleRef: NANODA_MOD,
            statementIds: ['PoolUi.TruthfulFinality', 'PoolUi.from_press_to_ledger'],
            axioms: [...STANDARD_LEAN_AXIOMS],
            proofRef: hash('proof:ui-nanoda'),
          },
        ],
      },
    ]

    const policy = {
      requiredCheckers: ['lean', 'nanoda'] as const,
      requireProvedRoot: true,
      pinnedCheckers: { lean: LEAN_MOD, nanoda: NANODA_MOD },
    }

    const receipt1 = composeTrustReceipt(uiRef, claims, policy)
    // Reverse input claim order and dependency order to verify total determinism.
    const reversedClaims = [...claims].reverse().map(c => ({
      ...c,
      dependencies: [...c.dependencies].reverse(),
      evidence: [...c.evidence].reverse(),
    }))
    const receipt2 = composeTrustReceipt(uiRef, reversedClaims, policy)

    expect(equalBytes(receipt1.receiptId, receipt2.receiptId)).toBe(true)
    expect(equalBytes(TrustReceipt.encode(receipt1), TrustReceipt.encode(receipt2))).toBe(true)
    expect(verifyTrustReceiptId(receipt1)).toBe(true)

    // Canonical CBOR round-trip
    const decoded = TrustReceipt.decode(TrustReceipt.encode(receipt1))
    expect(equalBytes(decoded.receiptId, receipt1.receiptId)).toBe(true)
    expect(verifyTrustReceiptId(decoded)).toBe(true)

    // Checkers used and deduplicated minimal residual TCB
    expect(receipt1.checkersUsed).toEqual(['lean', 'nanoda'])
    expect(receipt1.nodes).toHaveLength(5)

    // Lean and nanoda kernels each appear ONCE in residualTrust, covering 3 artifacts each.
    const leanResidual = receipt1.residualTrust.filter(r => r.category === 'checker-kernel' && r.component === 'checker:lean')
    expect(leanResidual).toHaveLength(1)
    expect(leanResidual[0]!.artifactRefs).toHaveLength(3)

    const nanodaResidual = receipt1.residualTrust.filter(r => r.category === 'checker-kernel' && r.component === 'checker:nanoda')
    expect(nanodaResidual).toHaveLength(1)
    expect(nanodaResidual[0]!.artifactRefs).toHaveLength(3)

    const tcbResidual = receipt1.residualTrust.filter(r => r.category === 'trusted-tcb')
    expect(tcbResidual).toHaveLength(1)
    expect(tcbResidual[0]!.component).toBe('browser-passkey')

    // Human-readable summary includes key fields
    const summary = formatTrustSummary(receipt1)
    expect(summary).toContain('Trust Receipt')
    expect(summary).toContain('Verified Pool UI (ui)')
    expect(summary).toContain('Checkers: lean, nanoda')
    expect(summary).toContain('browser-passkey')
    expect(summary).toContain('review-parity')
  })

  it('enforces multi-checker policies and rejects missing checkers, mismatched statements, and unpinned modules', () => {
    const modRef = hash('artifact:account.wasm')
    const baseClaim: ArtifactClaim = {
      artifactRef: modRef,
      label: 'Account Contract',
      role: 'contract',
      dependencies: [],
      evidence: [
        {
          kind: 'proved',
          checker: 'lean',
          checkerModuleRef: LEAN_MOD,
          statementIds: ['Account.never_more_in_a_period'],
          axioms: ['propext'],
          proofRef: hash('proof:account-lean'),
        },
      ],
    }

    // Missing nanoda when policy requires both lean and nanoda
    expect(() =>
      composeTrustReceipt(modRef, [baseClaim], { requiredCheckers: ['lean', 'nanoda'] }),
    ).toThrowError(TrustReceiptError)
    try {
      composeTrustReceipt(modRef, [baseClaim], { requiredCheckers: ['lean', 'nanoda'] })
    } catch (err) {
      expect((err as TrustReceiptError).code).toBe('MISSING_REQUIRED_CHECKER')
    }

    // Statement mismatch between lean and nanoda
    const mismatched: ArtifactClaim = {
      ...baseClaim,
      evidence: [
        ...baseClaim.evidence,
        {
          kind: 'proved',
          checker: 'nanoda',
          checkerModuleRef: NANODA_MOD,
          statementIds: ['Account.some_other_theorem'],
          axioms: ['propext'],
          proofRef: hash('proof:account-nanoda'),
        },
      ],
    }
    try {
      composeTrustReceipt(modRef, [mismatched], { requiredCheckers: ['lean', 'nanoda'] })
      expect.unreachable('should have thrown CHECKER_STATEMENT_MISMATCH')
    } catch (err) {
      expect((err as TrustReceiptError).code).toBe('CHECKER_STATEMENT_MISMATCH')
    }

    // Unpinned checker module hash
    try {
      composeTrustReceipt(modRef, [baseClaim], { pinnedCheckers: { lean: hash('other-lean-binary') } })
      expect.unreachable('should have thrown UNPINNED_CHECKER')
    } catch (err) {
      expect((err as TrustReceiptError).code).toBe('UNPINNED_CHECKER')
    }
  })

  it('rejects forbidden Lean and Nanoda axioms beyond propext, Classical.choice, and Quot.sound', () => {
    const modRef = hash('artifact:bad-proof')
    for (const forbidden of ['sorryAx', 'Lean.ofReduceBool', 'Lean.trustCompiler', 'Custom.Backdoor']) {
      for (const checker of ['lean', 'nanoda'] as const) {
        const claim: ArtifactClaim = {
          artifactRef: modRef,
          label: 'Suspect Contract',
          role: 'contract',
          dependencies: [],
          evidence: [
            {
              kind: 'proved',
              checker,
              checkerModuleRef: checker === 'lean' ? LEAN_MOD : NANODA_MOD,
              statementIds: ['Suspect.safe'],
              axioms: ['propext', forbidden],
              proofRef: hash('proof:bad'),
            },
          ],
        }
        try {
          composeTrustReceipt(modRef, [claim])
          expect.unreachable(`should reject ${forbidden} on ${checker}`)
        } catch (err) {
          expect(err).toBeInstanceOf(TrustReceiptError)
          expect((err as TrustReceiptError).code).toBe('FORBIDDEN_AXIOM')
        }
      }
    }

    // Empty axiom list is valid
    const pureProof: ArtifactClaim = {
      artifactRef: modRef,
      label: 'Constructive Proof',
      role: 'contract',
      dependencies: [],
      evidence: [
        {
          kind: 'proved',
          checker: 'lean',
          checkerModuleRef: LEAN_MOD,
          statementIds: ['Pure.safe'],
          axioms: [],
          proofRef: hash('proof:pure'),
        },
      ],
    }
    const receipt = composeTrustReceipt(modRef, [pureProof])
    expect(receipt.checkersUsed).toEqual(['lean'])
  })

  it('detects dependency cycles, missing artifacts, hash mismatches, conflicting claims, and empty evidence', () => {
    const a = hash('node:A')
    const b = hash('node:B')
    const c = hash('node:C')

    const proved = (stmt: string): EvidenceKind => ({
      kind: 'proved',
      checker: 'rattle',
      checkerModuleRef: RATTLE_MOD,
      statementIds: [stmt],
      axioms: [],
      proofRef: hash(`proof:${stmt}`),
    })

    // 1. 3-node cycle A -> B -> C -> A
    const cycleClaims: ArtifactClaim[] = [
      { artifactRef: a, label: 'A', role: 'contract', dependencies: [b], evidence: [proved('A.ok')] },
      { artifactRef: b, label: 'B', role: 'contract', dependencies: [c], evidence: [proved('B.ok')] },
      { artifactRef: c, label: 'C', role: 'contract', dependencies: [a], evidence: [proved('C.ok')] },
    ]
    try {
      composeTrustReceipt(a, cycleClaims)
      expect.unreachable('should detect cycle')
    } catch (err) {
      expect((err as TrustReceiptError).code).toBe('CYCLE_DETECTED')
    }

    // 2. Missing dependency
    const missingDepClaims: ArtifactClaim[] = [
      { artifactRef: a, label: 'A', role: 'contract', dependencies: [b], evidence: [proved('A.ok')] },
    ]
    try {
      composeTrustReceipt(a, missingDepClaims)
      expect.unreachable('should detect missing artifact')
    } catch (err) {
      expect((err as TrustReceiptError).code).toBe('MISSING_ARTIFACT')
    }

    // 3. Hash mismatch via claim Map key
    const badMap = new Map<string, ArtifactClaim>([
      [toHex(b), { artifactRef: a, label: 'A', role: 'contract', dependencies: [], evidence: [proved('A.ok')] }],
    ])
    try {
      composeTrustReceipt(a, badMap)
      expect.unreachable('should detect map key hash mismatch')
    } catch (err) {
      expect((err as TrustReceiptError).code).toBe('HASH_MISMATCH')
    }

    // 4. Hash mismatch via verifyBytes
    const rawBytes = utf8('genuine-wasm-bytes')
    const realRef = sha256(rawBytes)
    const realClaim: ArtifactClaim = {
      artifactRef: realRef,
      label: 'Real Module',
      role: 'contract',
      dependencies: [],
      evidence: [proved('Real.ok')],
    }
    const okReceipt = composeTrustReceipt(realRef, [realClaim], {
      verifyBytes: new Map([[toHex(realRef), rawBytes]]),
    })
    expect(verifyTrustReceiptId(okReceipt)).toBe(true)

    try {
      composeTrustReceipt(realRef, [realClaim], {
        verifyBytes: new Map([[toHex(realRef), utf8('tampered-wasm-bytes')]]),
      })
      expect.unreachable('should detect tampered bytes hash mismatch')
    } catch (err) {
      expect((err as TrustReceiptError).code).toBe('HASH_MISMATCH')
    }

    // 5. Conflicting claims for the same artifactRef
    const conflict1: ArtifactClaim = { artifactRef: a, label: 'A', role: 'contract', dependencies: [], evidence: [proved('A.v1')] }
    const conflict2: ArtifactClaim = { artifactRef: a, label: 'A', role: 'contract', dependencies: [], evidence: [proved('A.v2')] }
    try {
      composeTrustReceipt(a, [conflict1, conflict2])
      expect.unreachable('should detect conflicting claims')
    } catch (err) {
      expect((err as TrustReceiptError).code).toBe('CONFLICTING_CLAIM')
    }

    // 6. Empty evidence is refused (what is missing is no verdict)
    try {
      composeTrustReceipt(a, [{ artifactRef: a, label: 'Empty', role: 'contract', dependencies: [], evidence: [] }])
      expect.unreachable('should reject empty evidence')
    } catch (err) {
      expect((err as TrustReceiptError).code).toBe('EMPTY_EVIDENCE')
    }
  })

  it('supports ProofAttestation codec, attestationToEvidence, and strict policy disallow gates', () => {
    const art = hash('artifact:strategy.wasm')
    const passedAtt: ProofAttestation = {
      artifactRef: art,
      checker: 'rattle',
      checkerModuleRef: RATTLE_MOD,
      statementIds: ['Fund.strategy_preserves_invariant'],
      axioms: [],
      proofRef: hash('proof:rattle-strategy'),
      marks: hash('marks:rattle-run-1'),
      verdict: 'passed',
    }
    const encoded = ProofAttestation.encode(passedAtt)
    const decoded = ProofAttestation.decode(encoded)
    expect(equalBytes(proofAttestationId(decoded), proofAttestationId(passedAtt))).toBe(true)

    const ev = attestationToEvidence(decoded)
    expect(ev.kind).toBe('proved')
    expect(ev.checker).toBe('rattle')

    // Refused attestation cannot be converted to proved evidence
    const refusedAtt: ProofAttestation = { ...passedAtt, marks: null, verdict: 'refused' }
    expect(() => attestationToEvidence(refusedAtt)).toThrowError(TrustReceiptError)

    // Policy disallow gates
    const claim: ArtifactClaim = {
      artifactRef: art,
      label: 'Trusted Thing',
      role: 'other',
      dependencies: [],
      evidence: [{ kind: 'trusted', component: 'os', reason: 'host', scope: 'runtime' }],
    }
    expect(artifactClaimId(claim)).toHaveLength(32)
    try {
      composeTrustReceipt(art, [claim], { allowTrusted: false })
      expect.unreachable('should disallow trusted evidence')
    } catch (err) {
      expect((err as TrustReceiptError).code).toBe('DISALLOWED_EVIDENCE')
    }
    try {
      composeTrustReceipt(art, [claim], { requireProvedRoot: true })
      expect.unreachable('should require proved root')
    } catch (err) {
      expect((err as TrustReceiptError).code).toBe('UNPROVED_ROOT')
    }
  })
})

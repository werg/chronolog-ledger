/**
 * Computed Proof Attestation & Trust Inspector (Spec 18 §4 & §7 #6).
 *
 * Given hash-addressed artifacts and the theorems / evidence / assumptions each carries,
 * mechanically computes:
 * - every proved theorem, which independent checkers accepted it, and its axioms;
 * - which cross-artifact assumptions are discharged by another artifact's proved theorem;
 * - the exact residual trust boundaries ("what stays trusted") worked out from the graph
 *   rather than written by hand.
 */

import { ACCOUNT_DISPATCH_WASM_SHA256, REVIEW_GUARD_WASM_SHA256 } from '@chronolog-ledger/kit'
import { GUARD_WASM_SHA256 } from '@chronolog/ui/guard-wasm'

export type VerificationKind =
  | 'rattle-wasm-bytes'   // Proved directly over emitted .wasm bytes by AnTT (zero rustc/LLVM/Dafny/JS TCB)
  | 'dual-lean-checked'   // Checked independently by both `nanoda` and `con-ron` Wasm kernels
  | 'aeneas-lean'         // Proved in Lean over translated Rust source (Charon + Aeneas)
  | 'dafny-lemmascript'   // Proved in Dafny directly over TypeScript source (LemmaScript)
  | 'differential-tested' // Held to an independent model by differential/conformance tests
  | 'trusted'             // Unproved TCB component (browser, hardware, compiler, etc.)

export interface ProvedTheorem {
  readonly name: string
  readonly statement: string
  readonly checkers: readonly string[]
  readonly axioms: readonly string[]
  /** Logical guarantee IDs discharged by this theorem (matched against other artifacts' `assumes`). */
  readonly discharges?: readonly string[]
}

export interface Assumption {
  readonly id: string
  readonly description: string
  readonly reason: string
}

export interface ArtifactClaim {
  readonly id: string
  readonly label: string
  readonly kind: 'ui' | 'contract' | 'kernel' | 'review' | 'platform' | 'tcb'
  /** Content hash (64-hex SHA-256 / BLAKE3), or null for ambient TCB like hardware/browser. */
  readonly hash: string | null
  readonly verification: VerificationKind
  readonly theorems: readonly ProvedTheorem[]
  readonly assumes: readonly Assumption[]
}

export interface DischargedAssumption {
  readonly assumption: Assumption
  readonly requiredBy: string
  readonly dischargedByArtifact: string
  readonly dischargedByTheorem: string
  readonly checkers: readonly string[]
}

export interface ResidualTrust {
  readonly assumption: Assumption
  readonly requiredBy: string
}

export interface AttestationSummary {
  readonly artifacts: readonly ArtifactClaim[]
  readonly proved: readonly (ProvedTheorem & { readonly artifactId: string; readonly artifactHash: string | null })[]
  readonly discharged: readonly DischargedAssumption[]
  readonly trusted: readonly ResidualTrust[]
  readonly nonStandardAxioms: readonly { readonly artifactId: string; readonly theorem: string; readonly axioms: readonly string[] }[]
  readonly allDualCheckedUi: boolean
}

const STANDARD_LEAN_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound'])

/**
 * Mechanically compute the end-to-end attestation summary from a set of hash-addressed artifact claims.
 * Never invents or hand-edits trust boundaries: every assumption declared by any artifact is either
 * discharged by a verified theorem in the graph (whose axioms are standard) or surfaced in `trusted`.
 */
export function computeAttestation(artifacts: readonly ArtifactClaim[]): AttestationSummary {
  const proved: (ProvedTheorem & { readonly artifactId: string; readonly artifactHash: string | null })[] = []
  const nonStandardAxioms: { readonly artifactId: string; readonly theorem: string; readonly axioms: readonly string[] }[] = []
  const providers = new Map<string, { readonly artifactId: string; readonly theorem: ProvedTheorem }>()

  for (const artifact of artifacts) {
    for (const theorem of artifact.theorems) {
      proved.push({ ...theorem, artifactId: artifact.id, artifactHash: artifact.hash })
      const bad = theorem.axioms.filter(ax => !STANDARD_LEAN_AXIOMS.has(ax))
      if (bad.length > 0) {
        nonStandardAxioms.push({ artifactId: artifact.id, theorem: theorem.name, axioms: bad })
        continue
      }
      if (artifact.verification === 'trusted' || artifact.verification === 'differential-tested') continue
      for (const id of theorem.discharges ?? []) {
        if (!providers.has(id)) providers.set(id, { artifactId: artifact.id, theorem })
      }
    }
  }

  const discharged: DischargedAssumption[] = []
  const trusted: ResidualTrust[] = []
  for (const artifact of artifacts) {
    for (const assumption of artifact.assumes) {
      const hit = providers.get(assumption.id)
      if (hit) {
        discharged.push({
          assumption,
          requiredBy: artifact.id,
          dischargedByArtifact: hit.artifactId,
          dischargedByTheorem: hit.theorem.name,
          checkers: hit.theorem.checkers,
        })
      } else {
        trusted.push({ assumption, requiredBy: artifact.id })
      }
    }
  }

  const uiArtifacts = artifacts.filter(a => a.kind === 'ui')
  const allDualCheckedUi = uiArtifacts.length > 0 && uiArtifacts.every(a => a.verification === 'dual-lean-checked')

  return { artifacts, proved, discharged, trusted, nonStandardAxioms, allDualCheckedUi }
}

export interface LedgerUiAttestationInput {
  readonly uiModule: string
  readonly uiReleaseHash: string
  readonly uiTheorems: readonly string[]
  readonly accountProgramHash: string
  readonly termsProgramHash?: string | null
  readonly platformManifestHash?: string | null
  readonly platformVerified?: boolean
  readonly maxGivesCapped?: boolean
  /** True when the zero-library plain HTML Fallback Display (`?fallback=1`) is active, dropping MUI/Radix from residual TCB. */
  readonly fallbackRenderer?: boolean
  /** True when the Guard Worker runs pure Lean (`quick: false`) or dual-checks against pure Lean, dropping QUICK JS shims from residual TCB. */
  readonly strictGuard?: boolean
}

/**
 * Construct the live attestation graph for a verified Chronolog Ledger UI + approval window,
 * automatically resolving discharged obligations vs. residual TCB.
 */
export function ledgerUiAttestation(input: LedgerUiAttestationInput): AttestationSummary {
  const std = ['propext', 'Classical.choice', 'Quot.sound'] as const
  const maxGivesCapped = input.maxGivesCapped ?? true
  const fallbackRenderer = input.fallbackRenderer ?? false
  const strictGuard = input.strictGuard ?? false
  const uiAssumes: Assumption[] = [
    { id: 'guard:verdict', description: 'UI Guard verdict enforces gesture freshness, sentence stability, and zero unread words', reason: 'Required so pressed words match signed bytes' },
    { id: 'book:maxGives', description: 'Book enforces per-ask spend ceilings (maxGives)', reason: 'Caps outgoing funds per user press even without trusting contract wrapper' },
    { id: 'account:dispatch', description: 'Account wish-dispatch emits only authorized gives', reason: 'Required for unsigned/delegated spends (`without`)' },
    { id: 'review:lines-and-sums', description: 'Approval window extracts all outgoing lines and sums accurately', reason: 'Required so shown review matches signed deal bytes' },
    { id: 'review:fail-closed-gate', description: 'Approval window refuses fail-closed on any concern, hidden pay, or cap violation', reason: 'Required so unapproved or ambiguous asks can never sign' },
    { id: 'platform:delivery', description: 'Served page files match signed release manifest', reason: 'Required for S4 host-delivery integrity' },
    { id: 'tcb:hardware-and-browser', description: 'Browser, OS, passkey hardware, and ML-DSA/SHA-256 cryptography', reason: 'Ambient TCB outside software proofs' },
  ]
  if (!strictGuard) {
    uiAssumes.push({ id: 'translator:quick-shims', description: 'Lean-to-JS QUICK stdlib shims on signing path', reason: 'Enable strictGuard (pure-Lean Guard) to drop QUICK shims from signing TCB' })
  }
  if (!fallbackRenderer) {
    uiAssumes.push({ id: 'ui:component-library', description: 'Third-party UI component library rendering internals (MUI/Radix)', reason: 'Mitigated by strict prop filtering; enable ?fallback=1 to eliminate completely' })
  }

  const artifacts: ArtifactClaim[] = [
    {
      id: `ui:${input.uiModule}`,
      label: `Proved UI (${input.uiModule})`,
      kind: 'ui',
      hash: input.uiReleaseHash,
      verification: 'dual-lean-checked',
      theorems: input.uiTheorems.map(name => ({
        name: `${input.uiModule}.${name}`,
        statement: `Verified UI property ${name}`,
        checkers: ['nanoda', 'con-ron'],
        axioms: std,
        discharges: name === 'same_effect' ? ['ui:same-words-same-bytes'] : name === 'keeps' ? ['ui:no-leaks'] : [],
      })),
      assumes: uiAssumes,
    },
    {
      id: 'wasm:ui-guard',
      label: 'Rattle-Proved UI Guard Core (guard.wasm)',
      kind: 'platform',
      hash: GUARD_WASM_SHA256,
      verification: 'rattle-wasm-bytes',
      theorems: [{
        name: 'Wasm.Promise.FileKeeps guard.Passes',
        statement: 'Zero-import guard.wasm permits or opens a sheet iff digests match, gesture is fresh, and unread = 0',
        checkers: ['antt-core'],
        axioms: [],
        discharges: ['guard:verdict'],
      }],
      assumes: [],
    },
    {
      id: 'wasm:review-guard',
      label: 'Rattle-Proved Approval Review Guard (review-guard.wasm)',
      kind: 'review',
      hash: REVIEW_GUARD_WASM_SHA256,
      verification: 'rattle-wasm-bytes',
      theorems: [{
        name: 'Wasm.Promise.FileKeeps review_guard.Passes',
        statement: 'Zero-import review-guard.wasm refuses fail-closed on any unknown/uncapped program, ambiguity, hidden outgoing pay, or concern',
        checkers: ['antt-core'],
        axioms: [],
        discharges: ['review:fail-closed-gate'],
      }],
      assumes: [],
    },
    {
      id: 'wasm:account-dispatch',
      label: 'Rattle-Proved Account Wish-Dispatch Core (account-dispatch.wasm)',
      kind: 'contract',
      hash: ACCOUNT_DISPATCH_WASM_SHA256,
      verification: 'rattle-wasm-bytes',
      theorems: [{
        name: 'Wasm.Promise.FileKeeps account_dispatch.Passes',
        statement: 'Zero-import account-dispatch.wasm enforces wish authorization, timelocks, and helper non-spending directly over Wasm bytes',
        checkers: ['antt-core'],
        axioms: [],
        discharges: ['account:dispatch'],
      }],
      assumes: [],
    },
    {
      id: 'kernel:book',
      label: 'Ledger Money Book & Window Model',
      kind: 'kernel',
      hash: null,
      verification: 'dual-lean-checked',
      theorems: [
        {
          name: 'ChronologLedger.Window.took_bounded_by_maxGives',
          statement: 'Book enforces Ask.maxGives spend ceilings across any history',
          checkers: ['lean-kernel', 'rust-parity'],
          axioms: std,
          discharges: maxGivesCapped ? ['book:maxGives'] : [],
        },
        {
          name: 'ChronologLedger.Window.never_more_than_shown',
          statement: 'Nothing leaves a key beyond approved window lines, each once',
          checkers: ['lean-kernel', 'rust-parity'],
          axioms: std,
        },
      ],
      assumes: [
        { id: 'tcb:rust-compiler', description: 'rustc / LLVM compilation of rules & book Wasm modules', reason: 'Reproducible builds pinned by SHA-256, compiler itself trusted' },
      ],
    },
    {
      id: 'contract:account',
      label: 'Account Contract (rights + wish-dispatch core)',
      kind: 'contract',
      hash: input.accountProgramHash,
      verification: 'aeneas-lean',
      theorems: [
        {
          name: 'RightsProof.act_obeys_wish',
          statement: 'Wish::Act emits outgoing gives and agrees to deal iff own threshold decided',
          checkers: ['charon', 'aeneas', 'lean-kernel'],
          axioms: std,
          discharges: ['account:dispatch'],
        },
        {
          name: 'RightsProof.only_act_or_take_emits_gives',
          statement: 'No wish other than Act (own) or Take (right) may emit outgoing gives',
          checkers: ['charon', 'aeneas', 'lean-kernel'],
          axioms: std,
        },
        {
          name: 'RightsProof.never_more_in_a_period',
          statement: 'Delegated rights never exceed total, once, or per-period limits',
          checkers: ['charon', 'aeneas', 'lean-kernel'],
          axioms: std,
        },
      ],
      assumes: [
        { id: 'account:cbor-io-shell', description: 'CBOR codec & State key-value I/O shell in crates/contracts/account/src/lib.rs', reason: 'Thin I/O adapter around Aeneas-proved rights dispatch core (tested by conformance & kit suites)' },
      ],
    },
    {
      id: 'review:kit',
      label: 'Approval Window Review (review-core.ts + sums.ts)',
      kind: 'review',
      hash: null,
      verification: 'dafny-lemmascript',
      theorems: [
        {
          name: 'review-core.extractGiveLines + filterOutgoingPays + isUnknownProgramConcern + isTermsAmbiguous',
          statement: 'Exact line extraction, nothing-hidden outgoing pay filtering, and fail-closed concern checks',
          checkers: ['lemmascript', 'dafny'],
          axioms: [],
          discharges: ['review:lines-and-sums'],
        },
        {
          name: 'sums.net + sums.assetsOf',
          statement: 'Exact per-asset net sums with every asset included once',
          checkers: ['lemmascript', 'dafny'],
          axioms: [],
        },
      ],
      assumes: [],
    },
  ]

  if (input.platformVerified && input.platformManifestHash) {
    artifacts.push({
      id: 'platform:tendriller',
      label: 'Tendriller Signed Platform Manifest (tendril verify)',
      kind: 'platform',
      hash: input.platformManifestHash,
      verification: 'dual-lean-checked',
      theorems: [{
        name: 'tendril.verify.manifest_match',
        statement: 'Served HTML, CSP, worker, and Wasm files match signed release log CAS manifest',
        checkers: ['tendril-verify', 'ml-dsa-65'],
        axioms: [],
        discharges: ['platform:delivery'],
      }],
      assumes: [],
    })
  }

  return computeAttestation(artifacts)
}

/** Human-readable lines for rendering inside the approval window or a UI inspector panel. */
export function formatAttestationFacts(summary: AttestationSummary): readonly [string, string][] {
  const facts: [string, string][] = []
  facts.push(['Proved theorems', `${summary.proved.length} verified (${summary.allDualCheckedUi ? 'UI dual-checked by nanoda + con-ron' : 'UI not dual-checked'})`])
  facts.push(['Discharged obligations', `${summary.discharged.length} cross-layer assumptions closed mechanically`])
  if (summary.nonStandardAxioms.length > 0) {
    facts.push(['Non-standard axioms', summary.nonStandardAxioms.map(x => `${x.theorem}: ${x.axioms.join(', ')}`).join('; ')])
  }
  for (const r of summary.trusted) {
    facts.push(['Trusted boundary', `${r.assumption.description} (${r.assumption.reason})`])
  }
  return facts
}

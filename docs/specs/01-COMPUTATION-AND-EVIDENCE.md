# 01 — Computation, Agreement Dimensions & Claim Evidence

**Status:** Active Foundational Specification (Working Draft — Pass 2, addressing all P0/P1/P2 findings from [2026-12-13-gpt-astra-6.3-review-pass2.md](../reviews/2026-12-13-gpt-astra-6.3-review-pass2.md))  
**Upstream Baseline:** [00 — Upstream Chronolog Refactors](00-CHRONOLOG-REFACTORS.md) (`CR-1`, `CR-2`, `CR-3`, `CR-4`, `CR-5`, `CR-8`)  
**Companion Specifications:** [02 — Temporal Semantics](02-TEMPORAL-SEMANTICS.md) · [03 — Resources and Authority](03-RESOURCES-AND-AUTHORITY.md) · [05 — Authenticated State and Witnesses](05-AUTHENTICATED-STATE-AND-WITNESSES.md) · [06 — Composition and Minimal Core](06-COMPOSITION-AND-MINIMAL-CORE.md)  
**Primary Implementation Targets:** `@chronolog/kernel` (`consensus-state.ts`, `domain-fold.ts`, `claim-evidence.ts`), `@chronolog/verify` (`ProofBackend`), `@chronolog/peer-session` (`log-session.ts`, `log-application.ts`, `live-view.ts`, `effect-release.ts`)

> **Sole Canonical Ownership ([Spec 00 §2.1](00-CHRONOLOG-REFACTORS.md)):** This document is the **sole authoritative owner** of `ClaimBundle`, `VerifiedClaim`, `PolicyContext` (`ClosedPolicyContext` and `LocalPolicyContext`), `AvailabilityClaim` (`history-complete`, `continuation-complete`, `claim-witness-complete`, `externally-retained`), `AcceptancePolicy` (`ClosedAcceptancePolicy` and `LocalAcceptancePolicy`), and the closed vs. local policy evaluation semantics.
>
> **Imported Frontier & Codec Contracts (`P0.1`, `P0.2`):** `Digest32`, `PrincipalId`, `U64`, `DomainOrderingMode`, `CommittedAuthorityLink`, `CommittedDependencyLinks`, `InputFrontier`, `DomainHeader`, `ExecutionFrontier`, and `CertifiedFrontier` are **owned by [Spec 02](02-TEMPORAL-SEMANTICS.md)** and imported verbatim—never redefined here. All portable wire structures use the **Strict Ledger CBOR** profile (`encodeLedgerCbor` / `decodeLedgerCbor`) and Normative Hash Preimage Registry in [Spec 00 §2.2–§2.3](00-CHRONOLOG-REFACTORS.md).
>
> **Roadmap Alignment ([Spec 06 §4](06-COMPOSITION-AND-MINIMAL-CORE.md)):** Wire tags freeze only after Phase 0 independent Lean 4 + TypeScript evaluators pass the **18 golden conformance vectors** ([Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)). Runtime `ClaimBundle`/`VerifiedClaim`/`AcceptancePolicy` cutover (`CR-5`), Lean 4 policy theorems (`T1`–`T5`), and the full policy conformance suite (`EV-01`–`EV-17`) execute in **PR-A2 / Phase 2** (with closed on-log `CertifiedExport` policy admission exercised in **Phase 4** and substantive `ProofBackend` qualification in **Phase 5**).

---

## 1. The Eight Orthogonal Agreement Dimensions

Chronolog is a runtime where computations declare the exact agreement guarantees they require rather than inheriting one monolithic consensus mode. A single 1D "finality ladder" (such as the retired `provisional → local-eventual → tsa-soft → bft-prefix → hub-optimistic → zk-final` hierarchy) conflates independent properties of distributed systems and misleads both protocols and application developers.

Every claim produced or consumed by Chronolog and `chronolog-ledger` sits in an **eight-dimensional partial order**:

| # | Dimension | Question Answered | Concrete Examples |
|---|---|---|---|
| **1** | **Authority** | Who may authorize inputs, bind programs, or govern rules? | Single owner, org Datalog policy, capability/object owner, fixed committee, weighted/permissionless validator set |
| **2** | **Ordering** | How is the relative order of admitted inputs established? | Unordered set, authored-time total order (`authored-crdt`), single sequencer, CFT Raft / BFT Tendermint (`settled-sequence`); `causal-object` reserved/inactive in Phases 0–4 |
| **3** | **Conflict Resolution** | When concurrent valid intents contend, how is the winner decided? | Deterministic CRDT merge, deterministic rejection, bounded escrow / allowance split, serial execution in settled order, deterministic arbitration |
| **4** | **Computation Assurance** | Why should a verifier believe the output matches running the pinned program on those inputs? | Local replay from genesis or verified prefix (`local-replay`), owner/admin `chronolog-checkpoint/v3` + tail fold (`checkpoint-trusted`), committee execution QC (`committee-attested`), fraud-provable optimistic window (`challenged`), transparent validity proof (`validity-proven`) |
| **5** | **Availability** | What inputs/witnesses are available to inspect, dispute, or continue? | Complete genesis history + CAS closure (`history-complete`), verified `chronolog-checkpoint/v3` base + tail + CAS closure (`continuation-complete`), minimal claim/prolly proof bundle (`claim-witness-complete`), signed custodian quorum or public DA (`externally-retained`); local non-complete diagnostics (`stale-cache`, `incomplete`) |
| **6** | **Disclosure** | Who can observe the inputs, witnesses, or resulting state? | Public plaintext (`public`), group-encrypted envelope (`group-encrypted`), selective `@chronolog/prolly` key/range proof (`selective-prolly`), zero-knowledge statement (`zero-knowledge`) |
| **7** | **Recovery** | Under what rules can the domain survive key loss, liveness failure, or equivocation? | Owner recovery, governed takeover, timed standby takeover (excluded from protected economic profiles), immutable certified prefix (`protectCertifiedPrefix` + monotonic `recoveryFence`), social/threshold recovery |
| **8** | **Resource Discipline** | What structural invariants constrain state transitions? | Ordinary JSON/SQL data, bounded rights/escrows, versioned capability objects, Lean-verified total transition programs (`CRL` + `nanoda-lean4.wasm`) |

### 1.1 Why These Dimensions Are Incomparable (No 1D Finality Rank)

No total order exists across realistic computations:

1. **Validity proof ≠ finality, availability, or canonicality:** A transparent STARK (`validity-proven`) proves only that a pinned program evaluated over a specific `InputFrontier` yields `ExecutionFrontier`. By itself, it does **not** establish which competing input sequence is canonical (Ordering), whether the state bytes remain retrievable to spend successor objects (Availability), whether the read is current (Freshness), whether the issuer's governance is acceptable (Authority), or whether an external merchant recognizes the asset (Economic Recognition).
2. **BFT input ordering + owner checkpoint ≠ BFT-certified execution (`P0.11`):** A sparse page-log reader booted from an owner/admin-signed `chronolog-checkpoint/v3` on a `tendermint-bft` domain holds `ordering.faultModel = 'tendermint-bft'`, `computation = 'checkpoint-trusted'`, and `availability = 'continuation-complete'`. Trusting the checkpoint means trusting the owner/admin who signed the fold—it does **not** constitute independent replay or BFT-certified execution.
3. **Local replay vs. remote BFT:** A peer running `local-replay` (`history-complete`) over an unsequenced collaborative log has strictly stronger *Computation Assurance* and *Availability* than a light client accepting a `committee-attested` BFT execution QC (`claim-witness-complete`) without replaying, while having weaker *Ordering* stability (`provisional` vs. `prefix`). Neither dominates the other.
4. **Fault model vs. stability:** Even at identical `prefix` stability, a `raft-cft` committee (crash-fault-tolerant majority by member) and a `tendermint-bft` committee (`> 2/3` weighted Byzantine quorum) carry fundamentally different trust assumptions.
5. **Enterprise recovery vs. immutable settlement:** An organization's payroll log may require strict *Disclosure* (`group-encrypted`) and governed *Recovery* (key-loss takeover), while a cross-organization settlement hub forbids non-governed takeover past a certified prefix (`protectCertifiedPrefix: true`, dispatch-independent per [Spec 02 §5.1](02-TEMPORAL-SEMANTICS.md)).

### 1.2 Three Strictly Separated Concerns

To eliminate the conflations found in legacy specs and settlement drafts, Chronolog separates:

1. **Input Agreement (`InputFrontier` + `verifiedOrdering`):** Which authenticated facts/batches are admitted in a domain, in what `DomainOrderingMode`, under what `contractHash`, `faultModel`, `epoch`, `height`, and authenticated `authority` execution cut. Settling inputs makes **zero** claim about executing application programs.
2. **Computation Correctness (`ExecutionFrontier` + `computationFacts`):** That evaluating pinned `(programHash, configHash)` over an exact `InputFrontier` and exact `requiredDependencies` produces `ExecutionFrontier` and the specific `claimedOutputDigest` (established by local replay, verified checkpoint + tail, committee execution QC, challengeable derivation, or `ProofBackend` receipt).
3. **Economic Recognition (Consumer `AcceptancePolicy`):** Whether a relying party treats a computed state or exported asset as economically valid or actionable—combining recognized `logId`/`domainId`/issuance authority, acceptable `faultModel`, `recovery` fence rules, `availability`, `freshness` (in local acceptance), and committed `requiredDependencies`. An audit fork can achieve `local-replay`, `history-complete`, and `prefix` stability on its own `logId` while still being rejected by a merchant's economic recognition policy pinned to the original `logId`.

---

## 2. Three-Layer Evidence Architecture (`CR-5`, `P0.1`, `P0.11`)

A single `ClaimEvidence` object that mixes portable signed proofs with local wall clocks, local CAS availability caches, local read barriers, and ambient tracker halts breaks deterministic consensus admission: two replicas with identical signed inputs (or an auditor replaying a year later) would evaluate foreign evidence differently.

Accordingly, Chronolog splits evidence strictly into **three layers**:

```mermaid
flowchart LR
    CB["Layer 1: ClaimBundle<br/>Portable deterministic Strict Ledger CBOR<br/>(zero local clocks, caches, or tracker halts)"]
    CB -->|"verifyClosedClaimBundle<br/>(pinned on-log trust anchors only)"| CVC["ClosedVerifiedClaim<br/>(deterministic closed execution)"]
    CB -->|"verifyClaimBundle<br/>(local store + tracker + clock + barriers)"| VC["Layer 2: VerifiedClaim<br/>Deeply frozen process-local capability<br/>(never deserialized from JSON/IDB)"]
    CVC -->|"evaluateClosedAdmissionPolicy<br/>+ ClosedPolicyContext"| CV["Deterministic PolicyVerdict<br/>(identical across replicas & years)"]
    VC -->|"evaluateLocalAcceptancePolicy<br/>+ LocalPolicyContext"| LV["Local PolicyVerdict<br/>(UI badges, effect release, offline verify)"]
```

### 2.1 Imported Canonical Frontier Types (Owned by Spec 02 — Verbatim) (`P0.1`)

Spec 01 **does not define** `InputFrontier`, `DomainHeader`, `ExecutionFrontier`, `CertifiedFrontier`, or `DomainOrderingMode`. They are imported verbatim from [Spec 02 §2–§3](02-TEMPORAL-SEMANTICS.md) using [Spec 00 §2.3](00-CHRONOLOG-REFACTORS.md) binary/integer primitives:

```ts
import type {
  Digest32,                  // Uint8Array, exact 32 bytes (CBOR bstr(32))
  PrincipalId,               // SHA-256("chronolog/principal/v1" || mldsa65PubKey[1952])
  U64,                       // bigint (0n .. 2n**64n - 1n)
  DomainOrderingMode,        // 'authored-crdt' | 'settled-sequence' | 'causal-object' (reserved-inactive)
  CommittedAuthorityLink,    // { authorityHeight, authorityStatementHash, authorityRoot }
  CommittedDependencyLinks,  // { localViews?, foreignImports? }
  InputFrontier,             // ProvisionalOverlayInput | NotaryCutInput | SettlementBatchInput | CausalObjectCutInput
  DomainHeader,              // [logId, domainId, paramsRoot, topicsRoot, prefixBindingsRoot, headsRoot, sealsRoot, requestRoot, receiptsRoot]
  ExecutionFrontier,         // [inputFrontierHash, domainStateRoot, statementFuelUsed] (zero local diagnostics)
  CertifiedFrontier,         // { inputFrontier, inputCert, execution?: { executedInputFrontier, executedInputCert, executionFrontier, executionCert, tipAncestry? } }
} from './02-temporal-semantics'
```

Canonical digests follow [Spec 00 §2.2](00-CHRONOLOG-REFACTORS.md):
- `inputFrontierHash = hashDomain('inputFrontier', encodeLedgerCbor(inputFrontier))`
- `domainStateRoot = hashDomain('domainHeader', encodeLedgerCbor(domainHeader))`
- `executionFrontierHash = hashDomain('executionFrontier', encodeLedgerCbor(executionFrontier))`

### 2.2 Exact Subject Identity, Availability Classes & Layer 1 (`ClaimBundle`) (`P0.11`)

Every claim binds the exact subject, settlement configuration, authority execution root, program/config pair, specific claimed output, and committed dependency slots:

```ts
/** Explicit stability derived from ordering, closure, and computation. */
export type StabilityLevel = 'provisional' | 'membership' | 'prefix'

/** Fault model of the domain's settlement authority (CR-7 weighted BFT + majority-by-member Raft). */
export type FinalityFaultModel =
  | { readonly kind: 'none'; readonly revisable: true }
  | { readonly kind: 'single-sequencer'; readonly conditionalOnNonTakeover: true }
  | { readonly kind: 'raft-cft'; readonly majorityMembers: U64; readonly totalMembers: U64 }
  | { readonly kind: 'tendermint-bft'; readonly quorumWeight: U64; readonly totalWeight: U64 }
  | { readonly kind: 'external-notary'; readonly verifierId: string }

/** What specific state, query answer, object version, or certified export this claim is about. */
export type StateOrValueRef =
  | {
      readonly kind: 'domain-state'
      readonly domainStateRoot: Digest32
      /** Equals domainStateRoot for full domain-state claims. */
      readonly claimedOutputDigest: Digest32
    }
  | {
      readonly kind: 'topic-query'
      readonly topic: string
      readonly queryInputDigest: Digest32
      readonly claimedOutputDigest: Digest32
      readonly domainStateRoot: Digest32
    }
  | {
      readonly kind: 'object-version'
      readonly objectId: Digest32
      readonly version: U64
      readonly claimedOutputDigest: Digest32 // canonical VersionedObject digest
      readonly domainStateRoot: Digest32
    }
  | {
      readonly kind: 'certified-export'
      readonly exportId: Digest32
      readonly claimedOutputDigest: Digest32 // exportPayloadDigest (Spec 00 §2.2)
      readonly domainStateRoot: Digest32
    }

/**
 * Exact subject identity bound by ClaimBundle and every corroborating computation fact.
 * Commits exact policy, authority execution, and settlement configuration identities.
 */
export interface ClaimSubject {
  readonly logId: Digest32
  readonly domainId: string
  /** Active settlement contract/policy hash, or null iff unsequenced provisional/notary domain. */
  readonly contractHash: Digest32 | null
  /** Settlement epoch (0n for unsequenced provisional/notary domains). */
  readonly epoch: U64
  /** Canonical CAS hash of the pinned domain/topic program (or bundled interpreter + CRL AST). */
  readonly programHash: Digest32
  /** Canonical hash of domain execution parameters / configuration (`DomainHeader.paramsRoot` or canonical empty hash). */
  readonly configHash: Digest32
  /** True iff the program binding was sealed in the authority domain at `authorityHeight`. */
  readonly bindingSealed: boolean
  /** Exact authenticated `authority` domain height and executed `authorityRoot` (CR-2, P0.3). */
  readonly authorityHeight: U64
  readonly authorityRoot: Digest32
  readonly stateOrValueRef: StateOrValueRef
}

export type DependencyRelation =
  | 'authority'
  | 'foreign-observation'
  | 'certified-export'
  | 'escrow-parent'
  | 'recovery-anchor'

/**
 * Committed mandatory or optional dependency slot declared inside `ClaimBundle`.
 * Derived from `coverage.authorityLink` (always mandatory) and `coverage.dependencies`
 * so an empty verified dependency map can NEVER trivially pass `requireDependenciesSatisfy`.
 */
export interface DependencySlot {
  readonly slotId: string
  readonly relation: DependencyRelation
  /** True when the subject computation read or relies on this dependency. */
  readonly required: boolean
  readonly expectedLogId: Digest32
  readonly expectedDomainId: string
  /** Canonical digest of the referenced dependency ClaimBundle or authenticated authority cut. */
  readonly commitment: Digest32
}

/** CR-8 minimal proof backend descriptor & receipt (substantive PQ qualification in Phase 5). */
export type ProofSoundnessModel =
  | 'transparent-pq-128'
  | 'transparent-pq-conjectured'
  | 'transparent-classical-96'
  | 'custom-qualified'

export interface ProofBackendDescriptor {
  readonly backendId: string
  readonly securityProfile: string
  readonly soundnessModel: ProofSoundnessModel
  readonly relationId: Digest32
  readonly verifierDigest: Digest32
  readonly imageDigest: Digest32
}

export interface ProofReceipt {
  readonly backendId: string
  readonly relationId: Digest32
  readonly publicJournalDigest: Digest32
  readonly receiptDigest: Digest32
  readonly receiptCbor: Uint8Array
}

/** Portable cryptographic artifacts carried inside a ClaimBundle (zero local host state). */
export interface VerificationArtifacts {
  /** Spec 02 CertifiedFrontier authenticating coverage, optional lagging execution + tipAncestry. */
  readonly certifiedFrontier: CertifiedFrontier
  /** Optional portable prolly inclusion/absence proof or TransitionWitness opening `stateOrValueRef`. */
  readonly stateWitnessCbor?: Uint8Array
  /** Optional CR-8 validity proof receipts corroborating this exact execution & output. */
  readonly proofReceipts?: readonly ProofReceipt[]
  /** Optional signed custodian retention attestations (portable external availability evidence). */
  readonly retentionAttestationsCbor?: readonly Uint8Array[]
  /** Optional public DA / publication anchor proof (portable external availability evidence). */
  readonly daAnchorsCbor?: readonly Uint8Array[]
  /** Optional portable equivocation or competing-takeover fraud proof for this domain/epoch. */
  readonly conflictEvidenceCbor?: readonly Uint8Array[]
  /** Optional attached child ClaimBundles matching `requiredDependencies`. */
  readonly dependencyBundles?: readonly ClaimBundle[]
}

/**
 * LAYER 1 — Portable, Deterministic ClaimBundle (Strict Ledger CBOR wire artifact).
 * Contains ZERO local wall clocks, ZERO local CAS availability flags,
 * ZERO local read barriers, and ZERO ambient host tracker state.
 */
export interface ClaimBundle {
  readonly schema: 'chronolog-claim-bundle/v1-draft'
  readonly subject: ClaimSubject
  readonly coverage: InputFrontier
  /** Optional execution frontier; when present, `execution.inputFrontierHash` MUST bind `coverage` (or `certifiedFrontier.execution.executedInputFrontier`). */
  readonly execution?: ExecutionFrontier
  readonly artifacts: VerificationArtifacts
  /** Committed ordered list of required (and declared optional) dependency slots. */
  readonly requiredDependencies: readonly DependencySlot[]
  /** Canonical ordered list of `slot.commitment` digests matching `requiredDependencies`. */
  readonly dependencyCommitments: readonly Digest32[]
}
```

#### Exact Availability Classes (`P0.11`)

The contradictory single `'local-complete'` class is retired and replaced by **four exact availability claims** (plus two local non-complete diagnostic classes):

```ts
/**
 * Positive availability facts accumulated monotonically in `VerifiedClaim.localObservations.availabilityFacts`
 * (or portable subset in `ClosedVerifiedClaim.portableAvailabilityFacts`).
 */
export type AvailabilityClaim =
  | {
      /** Verifier holds ALL original signed facts from genesis through `coverage` + full CAS closure. */
      readonly kind: 'history-complete'
      readonly verifiedCasClosure: true
    }
  | {
      /**
       * Verifier holds a verified `chronolog-checkpoint/v3` base + all tail facts through `coverage`
       * + CAS closure needed to fold forward and answer reads/queries.
       * This is what sparse checkpoint-first page-log readers hold!
       */
      readonly kind: 'continuation-complete'
      readonly checkpointRoot: Digest32
      readonly checkpointHeight: U64
      readonly verifiedTailCasClosure: true
    }
  | {
      /**
       * Verifier holds a minimal authenticated witness (e.g. @chronolog/prolly proof,
       * CertifiedExport witness, or TransitionWitness) sufficient to verify this specific ClaimSubject.
       */
      readonly kind: 'claim-witness-complete'
      readonly witnessDigest: Digest32
    }
  | {
      /** Portable signed external retention (custodian quorum OR public DA/log publication). */
      readonly kind: 'externally-retained'
      readonly mechanism:
        | {
            readonly subtype: 'committee-retained'
            readonly custodianSetId: Digest32
            readonly retainedWeight: U64
            readonly requiredWeight: U64
            readonly retentionExpiresAtMs: U64 | null
          }
        | {
            readonly subtype: 'publicly-reconstructible'
            readonly publicationLogId: Digest32
            readonly publicationHeight: U64
            readonly dataAvailabilityRoot: Digest32
          }
    }

/** Non-complete local diagnostic state (never satisfies positive availability clauses). */
export type LocalAvailabilityDiagnostic =
  | { readonly kind: 'complete' }
  | { readonly kind: 'incomplete'; readonly missingFactCount: U64; readonly missingCasCount: U64 }
```

### 2.3 Exact Corroboration Identity & Layer 2 (`VerifiedClaim`) (`P0.11`)

Every verified computation fact (primary or corroborating) MUST carry an explicit **`ComputationBinding`** matching the exact 10-tuple of the claim. A valid proof or replay for a different output, different execution root, different config, or different dependency set can **never** corroborate the claim:

```ts
/** Exact 10-tuple binding a computation proof/replay to ONE specific claim & output. */
export interface ComputationBinding {
  readonly logId: Digest32
  readonly domainId: string
  readonly contractHash: Digest32 | null
  readonly epoch: U64
  readonly programHash: Digest32
  readonly configHash: Digest32
  readonly inputFrontierHash: Digest32
  readonly executionFrontierHash: Digest32
  readonly claimedOutputDigest: Digest32
  /** SHA-256 over canonical CBOR encoding of `bundle.dependencyCommitments`. */
  readonly dependencyCommitmentsDigest: Digest32
}

export type ComputationFact =
  | {
      readonly kind: 'local-replay'
      readonly binding: ComputationBinding
      /** 'genesis' = full cold replay; 'verified-prefix' = warm continuation from locally verified prefix. */
      readonly replayBasis: 'genesis' | 'verified-prefix'
      readonly runtimeProfile: 'quickjs-ng' | 'wasm-pure' | 'wasm-strict' | 'sqlite-cas' | 'datalog-jet'
      readonly fuelConsumed: U64
    }
  | {
      readonly kind: 'checkpoint-trusted'
      readonly binding: ComputationBinding
      /** Verified chronolog-checkpoint/v3 (Spec 02 §5.4) + locally folded tail. NEVER BFT-certified execution! */
      readonly checkpointFormat: 'chronolog-checkpoint/v3'
      readonly checkpointRoot: Digest32
      readonly checkpointHeight: U64
      readonly claimerPrincipalId: PrincipalId
      readonly claimerRole: 'owner' | 'admin'
      readonly tailFactsReplayed: U64
    }
  | {
      readonly kind: 'committee-attested'
      readonly binding: ComputationBinding
      readonly committeeId: Digest32
      readonly attestedWeight: U64
      readonly totalWeight: U64
      readonly signedAtHeight: U64
      readonly statementHash: Digest32
    }
  | {
      readonly kind: 'challenged'
      readonly binding: ComputationBinding
      readonly status: 'challenge-window-open' | 'disputed' | 'uncontested-expired' | 'slashed'
      /** Deterministic height or committed time when the challenge window closes. */
      readonly challengeWindowEndsHeight: U64
      readonly challengeWindowEndsMs: U64
      readonly disputeRef?: Digest32
    }
  | {
      readonly kind: 'validity-proven'
      readonly binding: ComputationBinding
      /** Mirrors CR-8 ProofBackendDescriptor + ProofReceipt verbatim. */
      readonly backendId: string
      readonly securityProfile: string
      readonly soundnessModel: ProofSoundnessModel
      readonly relationId: Digest32
      readonly verifierDigest: Digest32
      readonly imageDigest: Digest32
      readonly publicJournalDigest: Digest32
      readonly receiptDigest: Digest32
    }

export interface ContradictionFact {
  readonly contradictedKind: ComputationFact['kind']
  readonly expectedExecutionFrontierHash: Digest32
  readonly observedExecutionFrontierHash: Digest32
  readonly reason: string
}

export interface OrderingEvidence {
  readonly mode: DomainOrderingMode
  readonly faultModel: FinalityFaultModel
  readonly contractHash: Digest32 | null
  readonly epoch: U64
  /** Settled height covered by this claim, or null when purely local/unsettled. */
  readonly height: U64 | null
  readonly authorityHeight: U64
  readonly authorityRoot: Digest32
  readonly statementHash: Digest32 | null
  readonly recoveryFence: U64
  readonly protectCertifiedPrefix: boolean
  readonly closedEnvironment: boolean
  readonly stability: StabilityLevel
  /** True iff portable equivocation or competing-takeover proof halts this domain/epoch. */
  readonly halted: boolean
  readonly haltReason?: 'equivocation' | 'takeover-conflict'
}

export type DisclosureEvidence =
  | { readonly kind: 'public' }
  | { readonly kind: 'group-encrypted'; readonly groupId: string; readonly epoch: U64 }
  | {
      readonly kind: 'selective-prolly'
      readonly prollyRoot: Digest32
      readonly keyMode: 'hash-keyed' | 'order-keyed'
      readonly disclosedKeyCount: number
    }
  | { readonly kind: 'zero-knowledge'; readonly backendId: string; readonly publicJournalDigest: Digest32 }

/**
 * Freshness observation strictly separates observed-frontier recency from local verification time (P0.11).
 * Re-stamping an old ClaimBundle with `verifiedAtClockMs` (`freshnessSource: 'local-verification-only'`)
 * NEVER satisfies `requireFreshWithin`!
 */
export type FreshnessSource =
  | 'observed-frontier-sync'   // frontier recency directly observed from active sync/sequencer/committee
  | 'read-barrier-proof'       // fresh response to a caller-issued barrier nonce/height
  | 'committee-ping'           // live committee tip observation
  | 'local-verification-only'  // old bundle re-verified locally with no current frontier observation

export interface ReadBarrierObservation {
  readonly kind: 'sync-round' | 'committee-ping' | 'authority-height'
  readonly barrierId: Digest32
  readonly barrierIssuedAtMs: U64
  readonly observedFrontierHash: Digest32
  readonly observedHeight: U64 | null
  readonly satisfiedAtMs: U64
}

export interface LocalFreshnessObservation {
  readonly freshnessSource: FreshnessSource
  /** Local verifier clock when verification ran (informational; NOT proof of state recency). */
  readonly verifiedAtClockMs: U64
  /** Local verifier clock when frontier recency was actually observed, or null if `local-verification-only`. */
  readonly frontierObservedAtMs: U64 | null
  readonly observedFrontierHash: Digest32 | null
  readonly observedHeight: U64 | null
  readonly readBarrier?: ReadBarrierObservation
}

export interface LocalObservations {
  /** Monotone set of verified availability facts (set union on refinement). */
  readonly availabilityFacts: ReadonlySet<AvailabilityClaim>
  readonly availabilityDiagnostic: LocalAvailabilityDiagnostic
  readonly freshness: LocalFreshnessObservation
  /** Local DomainSettlementTracker halt knowledge (even if not carried inside portable ClaimBundle). */
  readonly localTrackerHalt: {
    readonly reason: 'equivocation' | 'takeover-conflict'
    readonly detectedAtHeight: U64
  } | null
}

export interface VerifiedDependency {
  readonly slot: DependencySlot
  /** 'reconciling' mirrors SHARING.md when a source has incomparable verified cuts. */
  readonly status: 'verified' | 'pending' | 'reconciling' | 'missing'
  readonly claim: VerifiedClaim | null
}

/**
 * LAYER 2 — Process-Local, DEEPLY FROZEN Immutable Verification Capability.
 * Produced ONLY by kernel verification routines (`LogSession`, `DomainFoldEngine`, `verifyClaimBundle`).
 */
export interface VerifiedClaim {
  readonly bundle: ClaimBundle
  readonly bundleDigest: Digest32
  readonly inputFrontierHash: Digest32
  readonly executionFrontierHash: Digest32 | null
  /** Primary computation fact (if execution is verified and non-contradicted). */
  readonly verifiedComputation: ComputationFact | null
  /** Monotone set of all verified computation facts bound to exact ComputationBinding. */
  readonly computationFacts: ReadonlySet<ComputationFact>
  /** Non-null iff any verified computation contradicts the claimed ExecutionFrontier. */
  readonly contradicted: ContradictionFact | null
  readonly verifiedOrdering: OrderingEvidence
  readonly verifiedDisclosure: DisclosureEvidence
  /** Map keyed by `DependencySlot.slotId`, verified against `bundle.requiredDependencies`. */
  readonly verifiedDependencies: ReadonlyMap<string, VerifiedDependency>
  /** Strictly process-local observations; NEVER visible to Closed On-Log Admission. */
  readonly localObservations: LocalObservations
}

/**
 * Closed-environment projection produced by `verifyClosedClaimBundle` inside settled folding.
 * Strips all localObservations (local clocks, local disk availability, local barriers, ambient tracker halts).
 */
export interface ClosedVerifiedClaim {
  readonly bundle: ClaimBundle
  readonly bundleDigest: Digest32
  readonly inputFrontierHash: Digest32
  readonly executionFrontierHash: Digest32 | null
  readonly verifiedComputation: ComputationFact | null
  readonly computationFacts: ReadonlySet<ComputationFact>
  readonly contradicted: ContradictionFact | null
  readonly verifiedOrdering: OrderingEvidence
  readonly verifiedDisclosure: DisclosureEvidence
  /** Strictly portable availability facts verified from signed bundle artifacts only. */
  readonly portableAvailabilityFacts: ReadonlySet<
    Extract<AvailabilityClaim, { readonly kind: 'claim-witness-complete' | 'externally-retained' }>
  >
  readonly verifiedDependencies: ReadonlyMap<string, {
    readonly slot: DependencySlot
    readonly status: 'verified' | 'pending' | 'reconciling' | 'missing'
    readonly claim: ClosedVerifiedClaim | null
  }>
}
```

#### Process-Local Deep-Freeze & Worker Boundary Transfer Contract (`P0.11`)

Shallow `Object.freeze(claim)` plus a `WeakSet` is **insufficient**: a caller could mutate a nested object, array, `Set`, `Map`, or `Uint8Array` buffer inside an already-branded `VerifiedClaim` and forge a stronger claim. Furthermore, a process-local `WeakSet` brand does **not** survive `postMessage` / `structuredClone` across Web Worker, Service Worker, or Cloudflare Worker boundaries.

Implementations MUST enforce all four rules:

1. **Defensive clone + deep freeze before branding:** `brandVerifiedClaim` copies every `Uint8Array` (preventing shared `ArrayBuffer` mutation), wraps `ReadonlySet`/`ReadonlyMap` in frozen immutable snapshots (blocking `.add`/`.delete`/`.set`/`.clear`), recursively `Object.freeze`s every nested object and array, and only then inserts the root handle into the module-private `WeakSet<object>` (`VERIFIED_CLAIMS`).
2. **Never deserialize JSON or IndexedDB into `VerifiedClaim`:** Wire `ClaimBundle` CBOR, JSON payloads, and persisted IndexedDB snapshots (`chronolog-views:<profileId>`) are untrusted data. Deserialized pre-hydration UI caches are typed **`StaleCacheProjection`** (carrying unverified preview state + `staleCache: true`) and MUST NEVER be branded into `VERIFIED_CLAIMS` or accepted by `evaluateLocalAcceptancePolicy` for security-sensitive actions.
3. **Worker boundary crossing:** When a `LogSession` runs in a dedicated Worker and the UI runs on the main thread:
   - **Security-sensitive verification & effect release** run inside the owning Worker (which holds the real `VerifiedClaim`), OR the receiving Worker re-runs `verifyClaimBundle(bundleCbor, localEnv)` from portable `ClaimBundle` bytes to mint its own local `VerifiedClaim`.
   - **Trusted owner-worker UI channel:** The owning Worker may send serializable UI projections (`{ value, claimSummary, policyVerdicts }`) over its private `MessagePort` for rendering, while never pretending that a `structuredClone`d JSON object on the main thread is an unforgeable `VerifiedClaim`.
4. **Hard boundary check:** `evaluateVerifiedLocalPolicy`, `createSessionEffects`, `LogSession.queryFinal`, and foreign admission reject any object failing `isVerifiedClaim(x)` with `CLAIM_EVIDENCE_UNVERIFIED`.

### 2.4 Layer 3 — `PolicyContext` & The Two Evaluation Environments (`P0.11`)

To enforce strict determinism inside settled domain folds while supporting rich local freshness, availability, and read-barrier policies at the edge, Chronolog defines **two distinct policy contexts and evaluators**:

| Dimension | Environment 1: Closed On-Log Admission (`evaluateClosedAdmissionPolicy`) | Environment 2: Local Acceptance (`evaluateLocalAcceptancePolicy`) |
|---|---|---|
| **Where used** | Inside settled `DomainFoldEngine` batches (e.g., admitting a foreign `CertifiedExport` per [Spec 06 §1.3](06-COMPOSITION-AND-MINIMAL-CORE.md)) | `createLiveView`, `bindLogEffects` / `createSessionEffects`, `LogSession.queryFinal`, Carol offline verifier |
| **Input claim** | `ClosedVerifiedClaim` (derived purely from signed `ClaimBundle` bytes) | `VerifiedClaim` (`ClaimBundle` + `localObservations`) |
| **Permitted context inputs** | `expectedSubject`, pinned on-log `trustAnchors` (at `authorityHeight`), deterministic **`committedTimeMs`**, **`committedHeight`**, deterministic `maxDependencyDepth` | `expectedSubject`, `trustAnchors`, local **`verifierClockMs`**, `qualifiedProofBackends`, `activeReadBarrier`, `maxDependencyDepth` |
| **Forbidden inputs** | Local wall clock, local CAS disk possession (`history-complete`/`continuation-complete`), local read barriers, ambient `DomainSettlementTracker` halts, stale caches | None (inspects full `VerifiedClaim` + `localObservations`, while refusing unbranded objects and stale-cache handles) |
| **Determinism** | **Bit-identical** across all replicas and arbitrary future historical replays (zero clock drift) | Deterministic function of `(policy, VerifiedClaim, LocalPolicyContext)` |

```ts
export interface ExpectedSubject {
  readonly logId?: Digest32
  readonly domainId?: string
  readonly contractHash?: Digest32
  readonly programHash?: Digest32
  readonly configHash?: Digest32
}

export interface PinnedTrustAnchors {
  /** Recognized log IDs and their pinned committee / governance public keys & weights. */
  readonly recognizedLogs: ReadonlyMap<string, {
    readonly logId: Digest32
    readonly pinnedCommitteeKeys?: readonly Uint8Array[]
    readonly pinnedAuthorityRoot?: Digest32
  }>
  /** Pinned CR-8 ProofBackend descriptors qualified by this domain/host. */
  readonly qualifiedProofBackends: ReadonlyMap<string, ProofBackendDescriptor>
}

/** Context for Environment 1: Closed On-Log Admission (zero local clocks or ambient state). */
export interface ClosedPolicyContext {
  readonly expectedSubject: ExpectedSubject
  readonly trustAnchors: PinnedTrustAnchors
  /** Consensus-committed `VerifiedSettlementBatch.effectiveTimeMs` (NEVER host wall clock). */
  readonly committedTimeMs: U64
  /** Consensus-committed height of the consuming domain batch. */
  readonly committedHeight: U64
  /** Hard finite recursion bound for dependency checking (pinned by domain params, default 8). */
  readonly maxDependencyDepth: number
}

export interface ActiveReadBarrier {
  readonly kind: 'sync-round' | 'committee-ping' | 'authority-height'
  readonly barrierId: Digest32
  readonly issuedAtMs: U64
  readonly minRequiredHeight?: U64
}

/** Context for Environment 2: Local Acceptance (UI, effect release, offline verification). */
export interface LocalPolicyContext {
  readonly expectedSubject: ExpectedSubject
  readonly trustAnchors: PinnedTrustAnchors
  /** Verifier's local monotonic/wall clock in ms (never taken from untrusted statement timestamps). */
  readonly verifierClockMs: U64
  /** Optional caller-issued read barrier that `localObservations.readBarrier` must match and dominate. */
  readonly activeReadBarrier?: ActiveReadBarrier
  /** Hard finite recursion bound for dependency checking (default 16). */
  readonly maxDependencyDepth: number
}
```

### 2.5 Conceptual Lean 4 Data Types (Phase 2 Formal Model)

The Lean 4 formal model (`ChronologLedger/Evidence.lean`, verified in Phase 2 per [Spec 06 §4](06-COMPOSITION-AND-MINIMAL-CORE.md)) models `ClaimBundle`, `VerifiedClaim`, `ClosedPolicyContext`, and `LocalPolicyContext` with finite set representations (canonical duplicate-free lists) and explicit depth-indexed structural recursion:

```lean
namespace Chronolog.Evidence

abbrev Digest32 := ByteArray -- constrained to 32 bytes
abbrev PrincipalId := Digest32
abbrev U64 := Nat            -- constrained to < 2^64

inductive DomainOrderingMode where
  | authoredCrdt
  | settledSequence
  | causalObjectReserved
  deriving DecidableEq, Repr

inductive StabilityLevel where
  | provisional | membership | prefix
  deriving DecidableEq, Repr

inductive FaultModel where
  | none
  | singleSequencer
  | raftCft (majorityMembers totalMembers : U64)
  | tendermintBft (quorumWeight totalWeight : U64)
  | externalNotary (verifierId : String)
  deriving DecidableEq, Repr

inductive ProofSoundnessModel where
  | transparentPq128 | transparentPqConjectured | transparentClassical96 | customQualified
  deriving DecidableEq, Repr

structure ComputationBinding where
  logId : Digest32
  domainId : String
  contractHash : Option Digest32
  epoch : U64
  programHash : Digest32
  configHash : Digest32
  inputFrontierHash : Digest32
  executionFrontierHash : Digest32
  claimedOutputDigest : Digest32
  dependencyCommitmentsDigest : Digest32
  deriving DecidableEq, Repr

inductive ComputationFact where
  | localReplay (binding : ComputationBinding) (fromGenesis : Bool) (fuel : U64)
  | checkpointTrusted (binding : ComputationBinding) (ckptRoot : Digest32)
      (ckptHeight : U64) (claimer : PrincipalId) (isOwnerOrAdmin : Bool) (tailCount : U64)
  | committeeAttested (binding : ComputationBinding) (committeeId : Digest32)
      (attestedWeight totalWeight signedAtHeight : U64)
  | challenged (binding : ComputationBinding) (status : String)
      (windowEndsHeight windowEndsMs : U64)
  | validityProven (binding : ComputationBinding) (backendId : String)
      (soundness : ProofSoundnessModel) (relationId verifierDigest imageDigest journalDigest receiptDigest : Digest32)
  deriving DecidableEq, Repr

inductive AvailabilityClaim where
  | historyComplete
  | continuationComplete (ckptRoot : Digest32) (ckptHeight : U64)
  | claimWitnessComplete (witnessDigest : Digest32)
  | externallyRetainedCommittee (custodianSetId : Digest32) (retainedWeight requiredWeight : U64) (expiresAtMs : Option U64)
  | externallyRetainedDa (pubLogId : Digest32) (pubHeight : U64) (daRoot : Digest32)
  deriving DecidableEq, Repr

inductive FreshnessSource where
  | observedFrontierSync | readBarrierProof | committeePing | localVerificationOnly
  deriving DecidableEq, Repr

structure DependencySlot where
  slotId : String
  relation : String
  required : Bool
  expectedLogId : Digest32
  expectedDomainId : String
  commitment : Digest32
  deriving DecidableEq, Repr

structure ClaimSubject where
  logId : Digest32
  domainId : String
  contractHash : Option Digest32
  epoch : U64
  programHash : Digest32
  configHash : Digest32
  bindingSealed : Bool
  authorityHeight : U64
  authorityRoot : Digest32
  domainStateRoot : Digest32
  claimedOutputDigest : Digest32
  deriving DecidableEq, Repr

-- InputFrontier and ExecutionFrontier are imported directly from ChronologLedger.Frontiers (Spec 02).
-- VerifiedClaim carries monotone fact sets:
--   computationFacts  : List ComputationFact     (set semantics: membership `∈`)
--   availabilityFacts : List AvailabilityClaim   (set semantics: membership `∈`)
--   requiredDependencies : List DependencySlot   (committed inside ClaimBundle)
--   verifiedDependencies : List (String × DependencyStatus × Option VerifiedClaim)
end Chronolog.Evidence
```

---

## 3. Composable `AcceptancePolicy` Algebra & Bounded Evaluator

Consumers write finite, declarative **`AcceptancePolicy`** trees—never infinitely recursive object graphs—and evaluate them via two pure, total functions: `evaluateClosedAdmissionPolicy` (Environment 1) and `evaluateLocalAcceptancePolicy` (Environment 2).

### 3.1 Finite Policy AST (Closed vs. Local Clauses) (`P0.11`)

```ts
export type PolicyObligationSeverity = 'pending' | 'rejected'

export interface PolicyObligation {
  readonly code: string
  readonly severity: PolicyObligationSeverity
  readonly path: string
  readonly detail: string
}

export type PolicyVerdict =
  | { readonly status: 'accepted'; readonly unmetObligations: readonly [] }
  | { readonly status: 'pending'; readonly unmetObligations: readonly PolicyObligation[] }
  | { readonly status: 'rejected'; readonly unmetObligations: readonly PolicyObligation[] }

/**
 * Finite bounded recursion target for `requireDependenciesSatisfy` (P0.11).
 * Eliminates infinitely recursive preset ASTs: `{ kind: 'self', maxDepth }` re-applies
 * the enclosing root policy while decrementing `depthRemaining`.
 */
export type DependencyPolicyTarget<P> =
  | { readonly kind: 'policy'; readonly policy: P }
  | { readonly kind: 'self'; readonly maxDepth: number }

/** Clauses legal inside BOTH Closed On-Log Admission AND Local Acceptance. */
export type ClosedAcceptancePolicy =
  | { readonly kind: 'allOf'; readonly policies: readonly ClosedAcceptancePolicy[] }
  | { readonly kind: 'anyOf'; readonly policies: readonly ClosedAcceptancePolicy[] }
  | {
      readonly kind: 'requireSubject'
      readonly logIds?: readonly Digest32[]
      readonly domainIds?: readonly string[]
      readonly contractHashes?: readonly Digest32[]
      readonly programHashes?: readonly Digest32[]
      readonly configHashes?: readonly Digest32[]
      readonly requireBindingSealed?: boolean
    }
  | {
      readonly kind: 'requireComputation'
      /** Positive existential check: satisfied iff >= 1 bound ComputationFact matches. */
      readonly allowed: readonly ComputationFact['kind'][]
      readonly requireGenesisReplay?: boolean
      readonly allowedSoundness?: readonly ProofSoundnessModel[]
      readonly allowedBackends?: readonly string[]
      readonly minCommitteeFraction?: readonly [U64, U64]
      readonly requireUncontestedChallenge?: boolean
    }
  | {
      readonly kind: 'requireOrdering'
      readonly allowedModes?: readonly DomainOrderingMode[]
      readonly allowedFaultModels?: readonly FinalityFaultModel['kind'][]
      readonly minStability?: StabilityLevel
      readonly requireClosedEnvironment?: boolean
      readonly requireProtectCertifiedPrefix?: boolean
      readonly allowHalted?: boolean // default false; forbidden in all settlement/effect presets
    }
  | {
      /** Portable availability check (closed env inspects `claim-witness-complete` and `externally-retained` only). */
      readonly kind: 'requirePortableAvailability'
      readonly allowed: readonly ('claim-witness-complete' | 'externally-retained')[]
      /** Checked against `ctx.committedTimeMs` in closed env (or `ctx.verifierClockMs` in local env). */
      readonly minRetentionLeadMs?: U64
    }
  | {
      readonly kind: 'requireDisclosure'
      readonly allowed: readonly DisclosureEvidence['kind'][]
    }
  | {
      readonly kind: 'requireDependenciesSatisfy'
      readonly relations?: readonly DependencyRelation[]
      readonly target: DependencyPolicyTarget<ClosedAcceptancePolicy>
      readonly includeOptional?: boolean
      /** Default true: verifies the mandatory `authority` dependency slot is present & satisfied. */
      readonly requireAuthoritySlot?: boolean
    }

/** Full policy AST for Environment 2: Local Acceptance (extends ClosedAcceptancePolicy with local clauses). */
export type AcceptancePolicy =
  | ClosedAcceptancePolicy
  | { readonly kind: 'allOf'; readonly policies: readonly AcceptancePolicy[] }
  | { readonly kind: 'anyOf'; readonly policies: readonly AcceptancePolicy[] }
  | {
      /** Local existential availability check over `localObservations.availabilityFacts`. */
      readonly kind: 'requireAvailability'
      readonly allowed: readonly AvailabilityClaim['kind'][]
      readonly minRetentionLeadMs?: U64
    }
  | {
      /** Local freshness & read-barrier check (NEVER legal inside Closed On-Log Admission). */
      readonly kind: 'requireFreshWithin'
      readonly maxAgeMs: U64
      /** Permitted recency sources; defaults to `['observed-frontier-sync', 'read-barrier-proof', 'committee-ping']` (excludes `'local-verification-only'`). */
      readonly allowedFreshnessSources?: readonly Exclude<FreshnessSource, 'local-verification-only'>[]
      readonly requireReadBarrier?: boolean
      readonly maxHeightLag?: U64
    }
  | {
      readonly kind: 'requireDependenciesSatisfy'
      readonly relations?: readonly DependencyRelation[]
      readonly target: DependencyPolicyTarget<AcceptancePolicy>
      readonly includeOptional?: boolean
      readonly requireAuthoritySlot?: boolean
    }
```

### 3.2 Deterministic Evaluation Rules (`P0.11`)

Both `evaluateClosedAdmissionPolicy(policy, closedClaim, closedCtx)` and `evaluateLocalAcceptancePolicy(policy, claim, localCtx)` invoke the same bounded recursive core `evalAtDepth(depthRemaining, rootPolicy, currentPolicy, claim, ctx)` with `depthRemaining = ctx.maxDependencyDepth` (must be `>= 1`; `<= 0` rejects with `INVALID_POLICY_DEPTH`):

1. **Global integrity pre-checks (always enforced unconditionally before any clause):**
   - **Subject ↔ Coverage match:** `subject.logId === coverage.logId` and `subject.domainId === coverage.domainId` (else `rejected`: `SUBJECT_COVERAGE_MISMATCH`).
   - **Authority execution match:** `subject.authorityHeight === coverage.authorityLink.authorityHeight` and `subject.authorityRoot === coverage.authorityLink.authorityRoot` (else `rejected`: `AUTHORITY_CUT_MISMATCH`).
   - **Execution ↔ Coverage ↔ Subject match:** When `bundle.execution` is present, `bundle.execution.inputFrontierHash === claim.inputFrontierHash` (else `rejected`: `EXECUTION_INPUT_MISMATCH`) and `subject.stateOrValueRef.domainStateRoot === bundle.execution.domainStateRoot` (else `rejected`: `SUBJECT_EXECUTION_MISMATCH`).
   - **Expected subject identity (`01:480` fix):** Check every field set in `ctx.expectedSubject`:
     - `expectedSubject.logId` mismatch → `rejected` (`UNRECOGNIZED_LOG_ID`)
     - **`expectedSubject.domainId` mismatch → `rejected` (`UNRECOGNIZED_DOMAIN_ID`)**
     - `expectedSubject.contractHash` mismatch → `rejected` (`UNRECOGNIZED_CONTRACT_HASH`)
     - `expectedSubject.programHash` mismatch → `rejected` (`UNRECOGNIZED_PROGRAM_HASH`)
     - `expectedSubject.configHash` mismatch → `rejected` (`UNRECOGNIZED_CONFIG_HASH`)
   - **Contradiction safety:** If `claim.contradicted !== null`, return **`rejected`** (`COMPUTATION_CONTRADICTED`) for **every** policy.
   - **Equivocation / halt safety:** If `claim.verifiedOrdering.halted === true` (or, in Environment 2, `claim.localObservations.localTrackerHalt !== null`) and the active ordering clause does not explicitly set `allowHalted: true`, return **`rejected`** (`ORDERING_HALTED`).
   - **Committed dependency array integrity:** `bundle.dependencyCommitments.length === bundle.requiredDependencies.length` and every `bundle.dependencyCommitments[i] === bundle.requiredDependencies[i].commitment` (else `rejected`: `DEPENDENCY_COMMITMENT_MISMATCH`).
2. **Exact 10-tuple corroboration binding (`requireComputation`):**
   - Compute the claim's expected `expectedBinding: ComputationBinding` from `(subject.logId, subject.domainId, subject.contractHash, subject.epoch, subject.programHash, subject.configHash, inputFrontierHash, executionFrontierHash, subject.stateOrValueRef.claimedOutputDigest, hash(dependencyCommitments))`.
   - Every candidate `c ∈ claim.computationFacts` MUST satisfy `equalComputationBinding(c.binding, expectedBinding)`. Any fact with a mismatched binding is **excluded and flagged** (`CORROBORATION_BINDING_MISMATCH` → `rejected` during `verifyClaimBundle`; a proof for a different execution or output can NEVER corroborate this claim!).
   - For `validity-proven`, also verify `c.backendId` is registered in `ctx.trustAnchors.qualifiedProofBackends` with matching `(relationId, verifierDigest, imageDigest, soundnessModel)`.
   - `requireComputation` returns `accepted` iff **at least one** validly bound `c ∈ claim.computationFacts` satisfies every constraint of the clause (`allowed`, `requireGenesisReplay`, `allowedSoundness`, `allowedBackends`, `minCommitteeFraction`, `requireUncontestedChallenge` checked against `committedTimeMs`/`committedHeight` in closed env or `verifierClockMs` in local env).
3. **Committed required dependency coverage & bounded recursion (`requireDependenciesSatisfy`):**
   - Collect the target slot list from **`bundle.requiredDependencies`** (filtering by `relations` and `slot.required || includeOptional`).
   - If `requireAuthoritySlot !== false` and no `'authority'` slot appears in `bundle.requiredDependencies`, return **`rejected`** (`AUTHORITY_DEPENDENCY_OMITTED`).
   - For **every** selected `slot`:
     - Look up `dep = claim.verifiedDependencies.get(slot.slotId)`.
     - If absent or `dep.slot.commitment !== slot.commitment`, return **`rejected`** (`DEPENDENCY_REQUIRED_OMITTED`).
     - If `dep.status === 'reconciling'`, record **`pending`** (`DEPENDENCY_RECONCILING`).
     - If `dep.status === 'pending'` or `dep.status === 'missing'` or `dep.claim === null`, record **`pending`** (`DEPENDENCY_MISSING`).
     - Otherwise, compute `nextDepth = target.kind === 'self' ? Math.min(depthRemaining - 1, target.maxDepth) : depthRemaining - 1`. If `nextDepth < 0`, return **`rejected`** (`DEPENDENCY_DEPTH_EXCEEDED`). Recursively evaluate `nextPolicy` (`rootPolicy` for `'self'`, `target.policy` for `'policy'`) on `dep.claim` at `nextDepth`.
   - Because iteration is driven by `bundle.requiredDependencies` (and requires the `'authority'` slot), an empty `verifiedDependencies` map can **never** vacuously pass.
4. **Freshness & read barriers (Environment 2 ONLY — `requireFreshWithin`):**
   - Inspect `f = claim.localObservations.freshness`.
   - If `f.freshnessSource === 'local-verification-only'` or `f.frontierObservedAtMs === null` (or `f.freshnessSource` not in `allowedFreshnessSources`), return **`pending`** (`FRESHNESS_UNOBSERVED` — re-stamping an old claim with current wall clock does NOT prove recency!).
   - If `ctx.verifierClockMs > f.frontierObservedAtMs && (ctx.verifierClockMs - f.frontierObservedAtMs) > clause.maxAgeMs`, return **`pending`** (`FRESHNESS_EXPIRED`).
   - If `clause.maxHeightLag !== undefined` and `f.observedHeight !== null` and `claim.verifiedOrdering.height !== null` and `(f.observedHeight - claim.verifiedOrdering.height) > clause.maxHeightLag`, return **`pending`** (`HEIGHT_LAG_EXCEEDED`).
   - If `clause.requireReadBarrier === true`: require `ctx.activeReadBarrier` and `f.readBarrier` to exist, require `f.readBarrier.barrierId === ctx.activeReadBarrier.barrierId` and `f.readBarrier.satisfiedAtMs >= ctx.activeReadBarrier.issuedAtMs`, and if `minRequiredHeight` is set require `(claim.verifiedOrdering.height ?? -1n) >= minRequiredHeight` (else **`pending`**: `READ_BARRIER_STALE`).
5. **Three-valued combinator semantics (`accepted` > `pending` > `rejected` for `anyOf`; `rejected` > `pending` > `accepted` for `allOf`):**
   - **`allOf(p₁, ..., pₙ)`:** `accepted` iff all `pᵢ` are `accepted` (empty `allOf` → `accepted`); `rejected` if any `pᵢ` is `rejected`; `pending` otherwise.
   - **`anyOf(p₁, ..., pₙ)`:** `accepted` iff at least one `pᵢ` is `accepted` (empty `anyOf` → `rejected`); `pending` if zero `accepted` and at least one `pending`; `rejected` iff all `pᵢ` are `rejected`.
6. **Distinguishing `pending` vs. `rejected`:**
   - **`pending`:** Recoverable progress gaps (missing facts/CAS nodes, waiting for settlement height or `prefix` stability on a domain whose contract *can* achieve it, open challenge window, `reconciling`/`pending` dependency, unobserved freshness or stale read barrier).
   - **`rejected`:** Structural or safety violations waiting cannot cure (halted equivocation/takeover conflict, `contradicted` computation, `CORROBORATION_BINDING_MISMATCH`, unrecognized `logId`/`domainId`/`contractHash`/`programHash`/`configHash`, unsealed binding when required, omitted required dependency slot, exceeded dependency depth, incompatible ordering mode or fault model, `slashed` challenge, owner checkpoint presented to an independent BFT execution policy, or unqualified/insufficient `ProofBackend` soundness).

### 3.3 Built-In Ergonomic Presets (Honest Trust Classification & Sparse-Checkpoint Compatibility) (`P0.11`)

`@chronolog/kernel` exports finite, immutable preset `AcceptancePolicy` objects (each using `{ kind: 'self', maxDepth }` for bounded dependency recursion). Every preset preserves exact trust classification—**never** inflating an owner-signed checkpoint into BFT-certified execution, and **never** forcing sparse checkpoint-first page-log readers to hold `history-complete`:

| Preset | Environment | Ordering & Stability | Computation (`computationFacts`) | Availability (`availabilityFacts`) | Bounded Dependencies | Primary Use Case |
|---|---|---|---|---|---|---|
| **`POLICY_DRAFT_LOCAL`** | Local UI | Any active mode/fault model; `minStability: 'provisional'`; not halted | `local-replay` or `checkpoint-trusted` | `history-complete`, `continuation-complete`, or `claim-witness-complete` | Any (not halted) | Instant live local UI paint and offline editing drafts (Note: pre-hydration IndexedDB `StaleCacheProjection` renders as an unverified preview, never branded as `VerifiedClaim`) |
| **`POLICY_COLLAB_CONVERGED`** | Local | `authored-crdt` or `settled-sequence`; `minStability: 'provisional'`; not halted | `local-replay` or `checkpoint-trusted` | `history-complete` or `continuation-complete` | Required slots satisfy `self` (`maxDepth: 8`) | Live synced collaborative docs/boards (never stale cache; explicitly accepts `provisional` on `'authored-crdt'` domains) |
| **`POLICY_SETTLED_EFFECT`** | Local | `settled-sequence`; `faultModel` ≠ `'none'`; `minStability: 'prefix'`; `closedEnvironment: true`; not halted | `local-replay`, `checkpoint-trusted` *(owner/admin checkpoint-first)*, or `validity-proven` | `history-complete` or **`continuation-complete`** *(sparse checkpoint-first compatible!)* | Required slots satisfy `self` (`maxDepth: 8`) | Default gate for `createSessionEffects` / `bindLogEffects` on page logs (trusting owner/admin checkpoint matches Chronolog's checkpoint-first invariant) |
| **`POLICY_FINAL_CHECKPOINT_TRUSTED`** | Local | `settled-sequence`; `faultModel: 'tendermint-bft'`; `minStability: 'prefix'`; `protectCertifiedPrefix: true`; `closedEnvironment: true`; not halted | `checkpoint-trusted`, `local-replay`, or `validity-proven` (`transparent-pq-128`) | `history-complete` or **`continuation-complete`** | Required slots satisfy `self` (`maxDepth: 8`) | Sparse checkpoint-first page-log readers on a BFT domain who explicitly trust owner/admin `chronolog-checkpoint/v3` folds (UI badge: *"BFT Ordered · Checkpoint Trusted"*) |
| **`POLICY_FINAL_PREFIX`** | Closed / Local | `settled-sequence` *(note: `causal-object` reserved/inactive in Phases 0–4)*; `faultModel: 'tendermint-bft'`; `minStability: 'prefix'`; `protectCertifiedPrefix: true`; `closedEnvironment: true`; not halted | **`local-replay` OR `validity-proven` (`transparent-pq-128`)** *(forbids `checkpoint-trusted` and `committee-attested`!)* | `history-complete` (for `local-replay`) OR `claim-witness-complete` + `externally-retained` (for `validity-proven`) | Required slots satisfy `self` (`maxDepth: 8`) | High-stakes BFT ledger settlement & independent verification (e.g., Carol Option A full replay, or Phase 5 PQ validity proof) |
| **`POLICY_COMMITTEE_ATTESTED`** | Closed / Local | Same as `POLICY_FINAL_PREFIX` | `committee-attested` (`> 2/3` BFT weight execution QC), `local-replay`, or `validity-proven` (`transparent-pq-128`) | `claim-witness-complete`, `history-complete`, `continuation-complete`, or `externally-retained` | Required slots satisfy `self` (`maxDepth: 8`) | Explicit opt-in for light clients accepting committee-signed execution QCs (Carol Option B in [Spec 06](06-COMPOSITION-AND-MINIMAL-CORE.md)) |
| **`POLICY_PARANOID_REPLAY`** | Local | Composed via `allOf` with caller's ordering baseline; not halted | **`local-replay` with `requireGenesisReplay: true`** *(forbids `checkpoint-trusted`, `committee-attested`)* | **`history-complete`** *(explicitly forbids `continuation-complete`!)* | Required slots satisfy `self` (`maxDepth: 8`) | Paranoid pages (`checkpoints: { trust: 'none' }`), forensic audits, zero-trust full-history replay |
| **`POLICY_FOREIGN_EXPORT`** | **Closed** *(+ optional local freshness wrapper)* | Recognized source `logIds`; `settled-sequence`; caller-narrowed `faultModel` ∈ `{'tendermint-bft', 'raft-cft', 'external-notary'}`; `minStability: 'prefix'`; `bindingSealed: true`; not halted | `local-replay` OR `validity-proven` (caller-qualified `ProofBackend`; caller may opt into `committee-attested` explicitly) | Portable: `claim-witness-complete` or `externally-retained` | Required slots satisfy `self` (`maxDepth: 8`) | Closed on-log admission of `CertifiedExport`s ([Spec 06 §1.3](06-COMPOSITION-AND-MINIMAL-CORE.md)) |

> **Preserving Chronolog's Checkpoint-First Invariant Honestly:** Sparse checkpoint-first page-log readers hold `computation: 'checkpoint-trusted'` + `availability: 'continuation-complete'` (verified `chronolog-checkpoint/v3` + tail). They satisfy `POLICY_DRAFT_LOCAL`, `POLICY_COLLAB_CONVERGED`, `POLICY_SETTLED_EFFECT`, and `POLICY_FINAL_CHECKPOINT_TRUSTED` in O(tail) cost without full genesis replay. They do **NOT** falsely satisfy `POLICY_FINAL_PREFIX` (independent BFT execution) or `POLICY_PARANOID_REPLAY` (`history-complete` genesis replay).

### 3.4 Honest UI Badges, Persistence Rules & Effect Release

* **Honest UI Badges (per domain/topic):**
  * `verdict(POLICY_FINAL_PREFIX) === 'accepted'` → *"BFT Verified"* (independent replay or PQ validity proof)
  * `verdict(POLICY_FINAL_CHECKPOINT_TRUSTED) === 'accepted'` → *"BFT Ordered · Checkpoint Trusted"* (never labeled *"BFT Certified Execution"*)
  * `verdict(POLICY_COMMITTEE_ATTESTED) === 'accepted'` → *"BFT Committee Attested"*
  * `verdict(POLICY_SETTLED_EFFECT) === 'accepted'` → *"Settled"* (tooltip surfaces exact `faultModel`, `height`, and `checkpoint-trusted` vs. `local-replay`)
  * `verdict(POLICY_COLLAB_CONVERGED) === 'accepted'` → *"Synced"*
  * Unverified `StaleCacheProjection` before live hydration → *"Cached (syncing…)"*
  * `verifiedOrdering.halted || localObservations.localTrackerHalt !== null` → *"Halted: Equivocation / Takeover Conflict"* (never silently downgraded to "Draft")
* **IndexedDB Persistence Rule for `createLiveView` (resolving `01:594` vs `01:625`):**
  * `POLICY_COLLAB_CONVERGED` explicitly permits `stability: 'provisional'` (for `'authored-crdt'` collaborative domains that have no settlement committee).
  * Therefore `createLiveView` MUST NOT claim that `POLICY_COLLAB_CONVERGED` blocks provisional persistence! Instead, durable cache persistence uses an explicit domain-mode predicate:
    * **Never persist** an unverified `StaleCacheProjection`, a halted domain, a contradicted claim, or a domain with unsynced local outgoing edits (`localOutgoingPendingCount > 0`).
    * For **`'settled-sequence'` domains**: persist only when `evaluateLocalAcceptancePolicy(POLICY_SETTLED_EFFECT, claim, ctx).status === 'accepted'` (ensuring provisional unsettled economic state never overwrites the durable snapshot).
    * For **`'authored-crdt'` domains**: persist when `evaluateLocalAcceptancePolicy(POLICY_COLLAB_CONVERGED, claim, ctx).status === 'accepted'` AND `localOutgoingPendingCount === 0` (live synced collaborative state).
* **Mandatory Effect Safety Cannot Be Weakened (`§3.2`):**
  * `createSessionEffects(session, { topic, policy })` / `bindLogEffects` constructs `effectivePolicy = allOf([MANDATORY_EFFECT_FLOOR, policy ?? POLICY_SETTLED_EFFECT])`, where `MANDATORY_EFFECT_FLOOR` hard-enforces: `requireSubject({ logIds: [app.logId], domainIds: [effectsDomainId], programHashes: [EFFECTS_PROGRAM_REF], requireBindingSealed: true })`, `requireOrdering({ allowedModes: ['settled-sequence'], minStability: 'prefix', requireClosedEnvironment: true, allowHalted: false })`, and non-contradicted computation.
  * A caller-provided `policy` can only **strengthen** the gate (e.g., `POLICY_FINAL_PREFIX` or `POLICY_PARANOID_REPLAY`); it can **never** weaken mandatory effect safety! `effects.release(effectId)` mints a `WeakSet`-sealed `VerifiedEffectRelease` strictly on `accepted`, mapping `pending` → `{ kind: 'pending', reason }` and `rejected` → `{ kind: 'unsupported', reason }`.

---

## 4. Integration with Chronolog's Unified Domain Core (`CR-1`, `CR-5`, `CR-8`)

Under `CR-1` and `CR-5`, `DomainFoldEngine`, `DomainSettlementTracker`, `LogSession`, and `LogApplicationSession` become the single upstream runtime.

### 4.1 Exact Per-Domain / Per-Topic API Mapping (`§3.2`, `§4.2`)

| Upstream Component | Today's Mechanism | Unified `CR-5` Mapping onto `ClaimBundle` / `VerifiedClaim` |
|---|---|---|
| **`DomainSettlementTracker`** ([consensus-state.ts](file:///home/werg/chronolog/packages/kernel/src/consensus-state.ts#L308-L335)) | `stabilityAt()` returns `{ stability, faultModel }`; `markIrreversibleEffectReleased()` mutates local recovery state. | Exposes `orderingEvidenceAt(...) -> OrderingEvidence` directly (retiring `stabilityAt()` and retiring local `markIrreversibleEffectReleased()` from takeover validity per `P0.17`). Sets `halted: true` and blocks `prefix` promotion on equivocation/conflict. |
| **`LogSession.queryFinal(domain, topic, input, options?)`** ([log-session.ts](file:///home/werg/chronolog/packages/peer-session/src/log-session.ts#L715-L747)) | Verifies pending claims, queries settled fold, returns `{ kind: 'final', value, binding, cut }` or `{ kind: 'pending', reason }`. | Mints a deeply frozen, branded `VerifiedClaim` bound to `(domain, topic, input, valueDigest)` from the settled `DomainFoldEngine`, `DomainSettlementTracker`, checkpoint provenance (`checkpoint-trusted` + `continuation-complete` vs. `local-replay` + `history-complete`), and `VerifiedAuthorityCut`; accepts `{ policy?: AcceptancePolicy, context?: Partial<LocalPolicyContext> }` (default `POLICY_SETTLED_EFFECT`) and returns `{ kind: 'final', value, binding, cut, claim }` iff `accepted`. |
| **`LogApplicationSession.readView()`** ([log-application.ts](file:///home/werg/chronolog/packages/peer-session/src/log-application.ts#L937-L990)) | Derives a single `revision.basis.state` from pending count. | **Per-domain / per-topic API ONLY** (no collapsed single `view.evidence` shortcut!): `LogReadView` exposes `view.evidenceForDomain(domainId): VerifiedClaim`, `view.evidenceForTopic(topic): VerifiedClaim`, `view.satisfiesDomain(domainId, policy, ctx?): PolicyVerdict`, and `view.satisfiesTopic(topic, policy, ctx?): PolicyVerdict`. |
| **`createLiveView()`** ([live-view.ts](file:///home/werg/chronolog/packages/peer-session/src/live-view.ts#L51-L120)) | Uses `basis` for IndexedDB persistence & revision dedup; emits `{ revision, value, stale: true }`. | Emits unverified `StaleCacheProjection` before live boot (never branded as `VerifiedClaim`); emits per-domain/per-topic `VerifiedClaim` on live reads; re-renders whenever evidence changes even at identical `domainStateRoot`; persists via the domain-mode rule in §3.4 using a versioned bigint-safe codec. |
| **`SHARING.md` Observations** ([SHARING.md](file:///home/werg/chronolog/docs/SHARING.md)) | `ctx.observe` / `observations.verifyStep` returns `pending \| reconciling \| verified`. | Each observed source produces a committed `DependencySlot` (`relation: 'foreign-observation'`) and `VerifiedDependency`. Full replay yields `local-replay` + `history-complete`; a verified `ProofBackend` receipt yields `validity-proven` + `claim-witness-complete`; missing pages yield `status: 'pending'`; incomparable cuts yield `status: 'reconciling'` (never picking a timestamp winner) → `pending` (`DEPENDENCY_RECONCILING`). |
| **`createSessionEffects()` / `bindLogEffects()`** ([effect-release.ts](file:///home/werg/chronolog/packages/peer-session/src/effect-release.ts#L197-L260)) | Hardcodes arrival ordering, sealed binding, co-location, and `queryFinal`. | Enforces `allOf([MANDATORY_EFFECT_FLOOR, callerPolicy ?? POLICY_SETTLED_EFFECT])` so caller policy can never weaken mandatory safety checks (§3.4). |
| **`ProofBackend` (`CR-8`)** (`@chronolog/verify`) | Standalone RISC Zero `sequence-records` verifier. | `verifyClaimBundle` / `verifyClosedClaimBundle` invokes `ProofBackend.verify(receipt, expectedRelation, publicInputs, fuelMeter)` against pinned `ProofBackendDescriptor`, verifies exact 10-tuple `ComputationBinding`, and adds `validity-proven` to `computationFacts`. Substantive PQ backend qualification runs in Phase 5. |

### 4.2 Five Mandatory `createLiveView` / `log-application.ts` Cutover Invariants & Verified Tendriller Consumers (`§3.2`, `§4.2`)

Because Chronolog and Tendriller are pre-launch, `CR-5` performs a **direct clean cutover** with zero legacy `revision.basis.state` / `stabilityAt()` shims—and **explicitly deletes** any single-verdict `view.evidence` / `view.satisfies(policy)` shortcut that would collapse a mixed-domain workspace.

#### Five Mandatory Upstream Cutover Requirements

1. **Re-render on evidence change at identical `domainStateRoot`:** `createLiveView` deduplication ([`live-view.ts:85–91,111–120`](file:///home/werg/chronolog/packages/peer-session/src/live-view.ts#L85-L120)) MUST key updates on `(domainStateRoot, evidenceDigest)` per subscribed domain—so promoting a domain from `checkpoint-trusted` → `local-replay`, `provisional` → `prefix`, or live → `halted` triggers a UI update even when `domainStateRoot` is unchanged (`EV-15`).
2. **Never deserialize cached snapshots into `VerifiedClaim`:** IndexedDB snapshots in `chronolog-views:<profileId>` deserialize strictly into unverified `StaleCacheProjection` values; they are never registered in `VERIFIED_CLAIMS`.
3. **Preserve per-domain mixed-view isolation:** A `createLiveView` reading both an `'authored-crdt'` collaborative topic and a `'settled-sequence'` escrow topic exposes distinct `evidenceForDomain(domainId)` / `evidenceForTopic(topic)` handles and verdicts without collapsing them.
4. **Caller policies cannot weaken mandatory effect checks:** `bindLogEffects` / `createSessionEffects` unconditionally conjoins `MANDATORY_EFFECT_FLOOR` (§3.4).
5. **Versioned bigint-safe cache codec:** All `U64` heights, epochs, weights, and timestamps in persisted view metadata/snapshots MUST serialize through a versioned bigint-safe codec (strict CBOR or tagged schema), never raw `JSON.stringify`.

#### Verified Downstream Tendriller Cutover Files (6 Files — Coordinated via `pnpm dev:sync-downstream ../tendriller`)

Audited directly against `/home/werg/tendriller` (`562a2c66`, matching [Spec 00 §4](00-CHRONOLOG-REFACTORS.md)):

| # | Verified Tendriller File | Required `CR-5` Cutover Change |
|---|---|---|
| **1** | [`contract/serverless.mjs:133`](file:///home/werg/tendriller/contract/serverless.mjs#L133) | Update public revision serialization from `revision.basis` to per-domain frontier + claim summary (bigint-safe). |
| **2** | [`docs/tutorial/shared/helpers/persisted-view.mjs:53–80`](file:///home/werg/tendriller/docs/tutorial/shared/helpers/persisted-view.mjs#L53-L80) | Replace `basis`-based cache eligibility and empty-state read barriers with `StaleCacheProjection`, `ActiveReadBarrier`, and per-domain policy verdicts. |
| **3** | [`docs/tutorial/shared/helpers/hub-tools.mjs:247`](file:///home/werg/tendriller/docs/tutorial/shared/helpers/hub-tools.mjs#L247) | Express separate state/control replay requirements via `evidenceForDomain('authority')` vs. application domain policies (`POLICY_PARANOID_REPLAY` / `POLICY_SETTLED_EFFECT`). |
| **4** | [`scripts/test-consumer.mjs:181`](file:///home/werg/tendriller/scripts/test-consumer.mjs#L181) | Update published TypeScript consumer contract checks to `evidenceForDomain` / `evidenceForTopic` / `satisfiesDomain` / `ClaimBundle` / `VerifiedClaim`. |
| **5** | [`scripts/test/current-snapshot.test.mjs:17–26`](file:///home/werg/tendriller/scripts/test/current-snapshot.test.mjs#L17-L26) | Verify persisted `StaleCacheProjection` vs. live `VerifiedClaim` snapshots and non-forgeability across reload. |
| **6** | [`scripts/test/live-view-first-sync.test.mjs:31–50`](file:///home/werg/tendriller/scripts/test/live-view-first-sync.test.mjs#L31-L50) | Verify revision equality, first synchronization re-render on evidence upgrade at identical `domainStateRoot`, and read-barrier satisfaction. |

---

## 5. Formal Properties, Monotonic Fragment & Phase 2 Verification Obligations

### 5.1 Monotone Fact Sets & The Positive Monotonic Policy Fragment (`P0.11`)

Earlier drafts claimed every policy clause was monotonic under destructive replacement of `availability` or `computation`. That claim is **false** for single-valued replacement (e.g., replacing `committee-retained` with `local-complete` breaks a policy requiring `committee-retained`) and for exact-set or exclusion predicates.

We fix this cleanly in two steps:

1. **Set-union corroboration refinement ($\preceq_{\text{ev}}$):** For a fixed `(bundle.subject, bundle.coverage, bundle.execution, bundle.requiredDependencies)` with `contradicted = null` and `halted = false`, $c_1 \preceq_{\text{ev}} c_2$ holds iff $c_2$ preserves $c_1$'s subject/coverage/execution/disclosure/requiredDependencies and only performs any finite combination of:
   - **Computation fact union:** `c₁.computationFacts ⊆ c₂.computationFacts` (every added fact satisfies exact `ComputationBinding` and `c₂.contradicted = null`).
   - **Availability fact union:** `c₁.localObservations.availabilityFacts ⊆ c₂.localObservations.availabilityFacts` (e.g., adding `history-complete` alongside `continuation-complete` and `externally-retained`—never deleting previously established facts!).
   - **Monotone non-halted ordering progress:** `c₂.verifiedOrdering.halted = false`, `c₂.localObservations.localTrackerHalt = null`, same `(mode, faultModel, contractHash, epoch)`, `height₁ ≤ height₂`, `recoveryFence₁ ≤ recoveryFence₂`, and `stability₁ ≤ stability₂` along `provisional < membership < prefix`.
   - **Monotone dependency upgrade:** For every `slotId ∈ bundle.requiredDependencies`, either status is unchanged with $d_1 \preceq_{\text{ev}} d_2$, or status upgrades from `missing`/`pending`/`reconciling` to `verified` with a valid matching `VerifiedClaim`.
2. **Positive Monotonic Policy Fragment (`MonotonicPolicy`):** A policy $p$ belongs to `MonotonicPolicy` iff every node in $p$ is one of:
   - `allOf` / `anyOf` over `MonotonicPolicy` children;
   - `requireSubject` (invariant on fixed subject);
   - `requireComputation` (existential membership `∃ f ∈ computationFacts` satisfying the clause);
   - `requireAvailability` / `requirePortableAvailability` (existential membership `∃ a ∈ availabilityFacts` satisfying the clause);
   - `requireOrdering` with `allowHalted !== true` (upward-closed on `minStability`, `height`, `recoveryFence`);
   - `requireDisclosure` (invariant on fixed disclosure);
   - `requireDependenciesSatisfy` whose target is in `MonotonicPolicy` (or `'self'` when root is in `MonotonicPolicy`).
   - *(Note: `requireFreshWithin` is monotonic under fixed `LocalPolicyContext` when `frontierObservedAtMs₁ ≤ frontierObservedAtMs₂` and `observedHeight` does not regress; negation, exact-set equality, or exclusion predicates such as "allowed ONLY `committee-retained` and NOT `history-complete`" are **outside** `MonotonicPolicy` and intentionally excluded from the core AST.)*

### 5.2 Explicit Handling of Conflicting Evidence (Non-Silent Halt)

Corroboration monotonicity applies strictly to **consistent** evidence. Conflicting evidence MUST NEVER be merged via timestamp heuristics or silently dropped:

| Conflict Type | Kernel Behavior | Policy Verdict Impact |
|---|---|---|
| Same-epoch equivocation (`DomainSettlementTracker` or portable proof) | Sets `verifiedOrdering.halted = true` (`haltReason = 'equivocation'`) and/or `localTrackerHalt`. | Every policy without `allowHalted: true` (including all settlement/effect presets) returns **`rejected`** (`ORDERING_HALTED`). |
| Competing takeover conflict | Sets `halted = true` (`haltReason = 'takeover-conflict'`). | Returns **`rejected`** (`ORDERING_HALTED`) until a governed takeover establishes a unique authenticated handoff. |
| Computation contradiction (replay/proof disagrees with claimed `ExecutionFrontier`) | Sets `contradicted = { contradictedKind, expectedExecutionFrontierHash, observedExecutionFrontierHash, reason }` (never silently overwrites). | Global pre-check returns **`rejected`** (`COMPUTATION_CONTRADICTED`) for **every** policy. |
| Corroboration binding mismatch (proof binds wrong output, execution root, config, or dependencies) | Rejects corroboration during verification (`CORROBORATION_BINDING_MISMATCH`); never enters `computationFacts`. | Rejected; cannot satisfy `requireComputation` (`EV-13`). |
| Incomparable foreign observation cuts (`SHARING.md`) | Marks dependency `status: 'reconciling'`. | `requireDependenciesSatisfy` returns **`pending`** (`DEPENDENCY_RECONCILING`), never choosing a timestamp winner. |

### 5.3 Meaningful Lean 4 Verification Obligations (Phase 2) (`P0.11`, `§4.2`, `§5`)

In alignment with [Spec 06 §4](06-COMPOSITION-AND-MINIMAL-CORE.md) (keeping **Phase 0** focused strictly on the 18 golden conformance vectors), the Lean 4 reference model (`ChronologLedger/Evidence.lean`) proves the following **five non-vacuous semantic theorems** during **Phase 2** (replacing the retired vacuous reflexivity statement):

```lean
-- T1. Closed Admission Environment Independence (Determinism across replicas & historical replay):
--     For any two verifiers holding the same portable ClaimBundle under identical ClosedPolicyContext
--     (regardless of differing local clocks, local disk availability, read barriers, or host state),
--     closed admission evaluation produces the bit-identical PolicyVerdict.
theorem closed_admission_independent_of_local_env
    (p : ClosedAcceptancePolicy) (b : ClaimBundle) (ctx : ClosedPolicyContext)
    (env1 env2 : LocalVerifierEnv)
    (c1 c2 : VerifiedClaim)
    (h1 : verifyClaimBundle b env1 = .ok c1)
    (h2 : verifyClaimBundle b env2 = .ok c2) :
    evaluateClosedAdmissionPolicy p (toClosedClaim c1) ctx =
    evaluateClosedAdmissionPolicy p (toClosedClaim c2) ctx

-- T2. Positive Monotonic Fragment Soundness:
--     Under set-union corroboration refinement (e1 ⪯_ev e2) and fixed PolicyContext,
--     every policy in the positive monotonic fragment preserves acceptance.
theorem monotonic_fragment_preserves_acceptance
    (p : AcceptancePolicy) (e1 e2 : VerifiedClaim) (ctx : LocalPolicyContext)
    (hMono : MonotonicPolicy p)
    (hRef  : CorroboratesSetUnion e1 e2)
    (hAcc  : (evaluateLocalAcceptancePolicy p e1 ctx).status = .accepted) :
    (evaluateLocalAcceptancePolicy p e2 ctx).status = .accepted

-- T3. Exact Subject, Domain & 10-Tuple Corroboration Binding:
--     (a) Any mismatch in expectedLogId, expectedDomainId, contractHash, programHash, or configHash
--         unconditionally returns .rejected.
--     (b) A ComputationFact whose 10-tuple ComputationBinding differs from the claim's expected binding
--         can never satisfy `requireComputation`.
theorem subject_and_corroboration_binding_sound
    (p : AcceptancePolicy) (e : VerifiedClaim) (ctx : LocalPolicyContext) :
    (SubjectMismatch e.bundle.subject ctx.expectedSubject →
      (evaluateLocalAcceptancePolicy p e ctx).status = .rejected) ∧
    (∀ clause f, f ∈ e.computationFacts →
      f.binding ≠ expectedBinding e →
      ¬ satisfiesComputationClause clause f (expectedBinding e) ctx)

-- T4. Non-Vacuous Halt & Contradiction Rejection:
--     (a) Any halted ordering (portable or local tracker halt) is rejected by every settlement/effect preset.
--     (b) Any contradicted computation is rejected by EVERY policy (closed or local).
theorem halt_and_contradiction_rejected
    (p : AcceptancePolicy) (e : VerifiedClaim) (ctx : LocalPolicyContext) :
    ((IsSettlementOrEffectPreset p ∧ (e.verifiedOrdering.halted = true ∨ e.localObservations.localTrackerHalt.isSome)) →
      (evaluateLocalAcceptancePolicy p e ctx).status = .rejected) ∧
    (e.contradicted.isSome →
      (evaluateLocalAcceptancePolicy p e ctx).status = .rejected)

-- T5. Committed Dependency Completeness & Bounded Termination:
--     `evalAtDepth` is structurally terminating for every finite AST and positive depth bound, and
--     if any committed slot in `bundle.requiredDependencies` is omitted from `verifiedDependencies`,
--     has a mismatched commitment, is not `.verified`, fails its target policy, or exceeds depth,
--     `requireDependenciesSatisfy` never returns `.accepted`.
theorem committed_dependency_completeness
    (clause : DepClause) (e : VerifiedClaim) (slot : DependencySlot) (ctx : LocalPolicyContext)
    (hSlot : slot ∈ e.bundle.requiredDependencies)
    (hReq  : slot.required = true)
    (hRel  : MatchesRelation clause.relations slot.relation)
    (hBad  : SlotOmittedOrFailing clause e slot ctx) :
    (evaluateLocalAcceptancePolicy (.requireDependenciesSatisfy clause) e ctx).status ≠ .accepted
```

### 5.4 Executable Conformance Test Vectors (`EV-01` – `EV-17`) (`§4.2`, `§5`)

* **Phase 0 scope ([Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)):** Only the 18 golden conformance vectors gate Phase 0 wire-tag freeze (including checkpoint continuation parity and unrelated execution root rejection).
* **PR-A2 / Phase 2 scope:** Every runtime target (Node.js, Chromium, Cloudflare `workerd`, and the Lean 4 policy evaluator) MUST pass all **17** policy conformance vectors below (`EV-01`–`EV-12` updated to the three-layer model, plus the 5 new Pass-2 vectors `EV-13`–`EV-17`):

| Vector ID | Scenario | Expected Verdict & Key Obligation |
|---|---|---|
| **`EV-01`** | Cold page-log read booted from verified `chronolog-checkpoint/v3` + 3 tail facts (`settled-sequence`, `tendermint-bft`, `prefix`, `computationFacts = { checkpoint-trusted }`, `availabilityFacts = { continuation-complete }`) | `POLICY_SETTLED_EFFECT` → **`accepted`**; `POLICY_FINAL_CHECKPOINT_TRUSTED` → **`accepted`**; `POLICY_FINAL_PREFIX` → **`rejected`** (`COMPUTATION_BELOW_POLICY`); `POLICY_PARANOID_REPLAY` → **`rejected`** (`COMPUTATION_GENESIS_REPLAY_REQUIRED` + `AVAILABILITY_HISTORY_INCOMPLETE`) |
| **`EV-02`** | Same domain after background full genesis replay adds `local-replay (fromGenesis: true)` to `computationFacts` and `history-complete` to `availabilityFacts` via set union | `POLICY_FINAL_PREFIX` → **`accepted`**; `POLICY_PARANOID_REPLAY` → **`accepted`**; `POLICY_SETTLED_EFFECT` & `POLICY_FINAL_CHECKPOINT_TRUSTED` remain **`accepted`** (verifies **T2**) |
| **`EV-03`** | `DomainSettlementTracker` detects same-epoch equivocation (`halted = true` or `localTrackerHalt != null`) | `POLICY_SETTLED_EFFECT`, `POLICY_FINAL_PREFIX`, `POLICY_FINAL_CHECKPOINT_TRUSTED`, `POLICY_COLLAB_CONVERGED` → **`rejected`** (`ORDERING_HALTED`, verifies **T4**) |
| **`EV-04`** | IndexedDB `StaleCacheProjection` emitted by `createLiveView` before Worker boot | Never branded in `VERIFIED_CLAIMS`; rejected by `evaluateVerifiedLocalPolicy` (`CLAIM_EVIDENCE_UNVERIFIED`); UI renders unverified *"Cached (syncing…)"* preview only |
| **`EV-05`** | `validity-proven` receipt from RISC Zero (`transparent-classical-96`) evaluated against `POLICY_FINAL_PREFIX` (`transparent-pq-128`) | **`rejected`** (`PROOF_SOUNDNESS_INSUFFICIENT`) — prevents silent soundness inflation (`CR-8`) |
| **`EV-06`** | `validity-proven` (`transparent-pq-128`) with `availabilityFacts = ∅` and `ordering.faultModel = 'none'` | `POLICY_FOREIGN_EXPORT` → **`rejected`** (`ORDERING_FAULT_MODEL_UNSUPPORTED`) + **`pending`** (`AVAILABILITY_INCOMPLETE`) — validity proof alone confers neither finality nor availability |
| **`EV-07`** | Audit fork (`logId = forkId`, or wrong `domainId`) with `local-replay`, `history-complete`, `prefix` evaluated against `expectedSubject = { logId: originalLogId, domainId: 'escrow' }` | **`rejected`** (`UNRECOGNIZED_LOG_ID` / `UNRECOGNIZED_DOMAIN_ID`, verifies **T3**) |
| **`EV-08`** | Foreign observation dependency slot with two incomparable source cuts (`status: 'reconciling'`) | `requireDependenciesSatisfy` → **`pending`** (`DEPENDENCY_RECONCILING`, verifies **T5**) |
| **`EV-09`** | Deserialized JSON wire payload or `structuredClone`d worker message claiming `local-replay` + `history-complete` passed directly to `createSessionEffects` / `evaluateVerifiedLocalPolicy` without `verifyClaimBundle`; also mutating a caller-retained `Uint8Array` after bundling | Throws **`CLAIM_EVIDENCE_UNVERIFIED`**; deep-freeze + byte-cloning leaves branded `VerifiedClaim` unmutated (§2.3) |
| **`EV-10`** | Checkpoint root contradicted by subsequent local replay (`executionFrontierHash` mismatch) | `contradicted != null`; **every** policy including `POLICY_DRAFT_LOCAL` → **`rejected`** (`COMPUTATION_CONTRADICTED`, verifies **T4**) |
| **`EV-11`** | Raft CFT domain (`raft-cft`, `prefix`, `settled-sequence`) evaluated against `POLICY_SETTLED_EFFECT` vs. `POLICY_FINAL_PREFIX` | `POLICY_SETTLED_EFFECT` → **`accepted`**; `POLICY_FINAL_PREFIX` → **`rejected`** (`ORDERING_FAULT_MODEL_UNSUPPORTED`) |
| **`EV-12`** | Mixed-domain `LogReadView` (`'authored-crdt'` collab doc + `'settled-sequence'` escrow) queried via `view.satisfiesDomain('collab', POLICY_COLLAB_CONVERGED)` and `view.satisfiesDomain('escrow', POLICY_SETTLED_EFFECT)` | Exact independent per-domain verdicts with zero collapsed single `view.evidence` and zero legacy `basis`/`stabilityAt` shims; `bindLogEffects` preserves `MANDATORY_EFFECT_FLOOR` even if caller passes a weaker policy |
| **`EV-13`** | **Corroboration of wrong execution (Pass-2 §4.2):** Valid `validity-proven` or `local-replay` proof covering the identical `inputFrontierHash` but a different `executionFrontierHash`, `claimedOutputDigest`, `configHash`, or `dependencyCommitmentsDigest` | **`rejected`** (`CORROBORATION_BINDING_MISMATCH` / `COMPUTATION_CONTRADICTED`); cannot enter `computationFacts` or satisfy `requireComputation` (verifies **T3**) |
| **`EV-14`** | **Omitted required dependencies (Pass-2 §4.2):** `ClaimBundle` with mandatory `authority` or `foreign-observation` slot in `requiredDependencies`, supplied with empty or incomplete `verifiedDependencies` map (or exceeding `maxDependencyDepth`) | **`rejected`** (`DEPENDENCY_REQUIRED_OMITTED` / `AUTHORITY_DEPENDENCY_OMITTED` / `DEPENDENCY_DEPTH_EXCEEDED`); empty dependency list never passes `requireDependenciesSatisfy` (verifies **T5**) |
| **`EV-15`** | **Changed evidence at identical state root (Pass-2 §4.2):** Domain upgrades `checkpoint-trusted` → `local-replay`, or `provisional` → `prefix`, or live → `halted` while `domainStateRoot` remains bit-identical | `createLiveView` emits a new render notification carrying the updated `VerifiedClaim` and updated `PolicyVerdict` (§4.2) |
| **`EV-16`** | **Stale proof barriers & wall-clock re-stamping (Pass-2 §4.2):** (a) Old `ClaimBundle` re-verified at current `verifierClockMs` (`freshnessSource: 'local-verification-only'`) against `requireFreshWithin`; (b) claim carrying older `readBarrier.barrierId` / height than `ctx.activeReadBarrier` | (a) **`pending`** (`FRESHNESS_UNOBSERVED` — re-stamping never fabricates recency); (b) **`pending`** (`READ_BARRIER_STALE`); furthermore `evaluateClosedAdmissionPolicy` rejects any policy containing `requireFreshWithin` at type/schema validation (verifies **T1**) |
| **`EV-17`** | **Checkpoint with incomplete historical possession (Pass-2 §4.2):** Sparse checkpoint-first reader on a pruned host holding verified `chronolog-checkpoint/v3` + tail (`availabilityFacts = { continuation-complete }`, missing pre-checkpoint facts) | `POLICY_SETTLED_EFFECT` & `POLICY_FINAL_CHECKPOINT_TRUSTED` → **`accepted`** (O(tail) cold read preserved); `POLICY_PARANOID_REPLAY` → **`rejected`** (`AVAILABILITY_HISTORY_INCOMPLETE`); `POLICY_FINAL_PREFIX` → **`rejected`** (`COMPUTATION_BELOW_POLICY`); forcing genesis replay on pruned host fails closed with `HISTORY_UNAVAILABLE` |

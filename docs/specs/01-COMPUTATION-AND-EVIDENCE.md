# 01 — Computation, Agreement Dimensions & Claim Evidence

**Status:** Active Foundational Specification (Working Draft — **working schemas pending Phase 0 executable conformance vectors**)  
**Upstream Dependencies:** [`00-CHRONOLOG-REFACTORS.md`](00-CHRONOLOG-REFACTORS.md) (`CR-1`, `CR-2`, `CR-3`, `CR-4`, `CR-5`, `CR-8`)  
**Primary Implementation Targets:** `@chronolog/kernel` (`consensus-state.ts`, `domain-fold.ts`, `claim-evidence.ts`), `@chronolog/verify` (`ProofBackend`), `@chronolog/peer-session` (`log-session.ts`, `log-application.ts`, `live-view.ts`, `effect-release.ts`)

> **Schema Stability Notice:** All TypeScript interfaces, Lean 4 types, CBOR tags, and obligation codes in this document are **working schemas** until locked by the Phase 0 executable reference semantics and cross-runtime conformance vectors.

---

## 1. The Eight Orthogonal Agreement Dimensions

Chronolog is a runtime where computations declare the exact agreement guarantees they require rather than inheriting one monolithic consensus mode. A single 1D "finality ladder" (such as the retired `provisional → local-eventual → tsa-soft → bft-prefix → hub-optimistic → zk-final` hierarchy) conflates independent properties of distributed systems and misleads both protocols and application developers.

Every claim produced or consumed by Chronolog and `chronolog-ledger` sits in an **eight-dimensional partial order**:

| # | Dimension | Question Answered | Concrete Examples |
|---|---|---|---|
| **1** | **Authority** | Who may authorize inputs, bind programs, or govern rules? | Single owner, org Datalog policy, capability/object owner, fixed committee, weighted/permissionless validator set |
| **2** | **Ordering** | How is the relative order of admitted inputs established? | Unordered set, causal object DAG (`causal-object`), authored-time total order (`authored-crdt`), single sequencer, CFT Raft / BFT Tendermint (`settled-sequence`) |
| **3** | **Conflict Resolution** | When concurrent valid intents contend, how is the winner decided? | Deterministic CRDT merge, deterministic rejection, bounded escrow / allowance split, serial execution in settled order, deterministic arbitration |
| **4** | **Computation Assurance** | Why should a verifier believe the output matches running the pinned program on those inputs? | Local replay from genesis (`local-replay`), owner/admin checkpoint + tail fold (`checkpoint-trusted`), committee quorum attestation (`committee-attested`), fraud-provable optimistic window (`challenged`), transparent validity proof (`validity-proven`) |
| **5** | **Availability** | Can the verifier (or a future participant) obtain the inputs/state needed to inspect, dispute, or continue? | Held locally in full (`local-complete`), retained by a signed custodian quorum (`committee-retained`), published to a publicly reconstructible DA/log frontier (`publicly-reconstructible`), stale local cache (`stale-cache`) |
| **6** | **Disclosure** | Who can observe the inputs, witnesses, or resulting state? | Public plaintext (`public`), group-encrypted envelope (`group-encrypted`), selective `@chronolog/prolly` key/range proof (`selective-prolly`), zero-knowledge statement (`zero-knowledge`) |
| **7** | **Recovery** | Under what rules can the domain survive key loss, liveness failure, or equivocation? | Owner recovery, governed takeover, timed standby takeover, immutable certified prefix (`protectCertifiedPrefix` + monotonic `recoveryFence`), social/threshold recovery |
| **8** | **Resource Discipline** | What structural invariants constrain state transitions? | Ordinary JSON/SQL data, bounded rights/escrows, linear owned/shared capability objects, Lean-verified total transition programs (`CRL` + `nanoda-lean4.wasm`) |

### 1.1 Why These Dimensions Are Incomparable (No 1D Finality Rank)

No total order exists across realistic computations:

1. **Validity proof ≠ finality or canonicality:** A transparent STARK (`validity-proven`) proves only that a pinned program evaluated over a specific `InputFrontier` yields `stateOrValueRef`. By itself, it does **not** establish which competing input sequence is canonical (Ordering), whether the state bytes remain retrievable to spend successor objects (Availability), whether the read is current (Freshness), whether the issuer's governance is acceptable (Authority), or whether an external merchant recognizes the asset (Economic Recognition).
2. **Local replay vs. remote BFT:** A peer running `local-replay` over an unsequenced collaborative log has strictly stronger *Computation Assurance* and *Availability* (`local-complete`) than a light client accepting a `committee-attested` BFT header without replaying, while having weaker *Ordering* stability (`provisional` vs. `prefix`). Neither dominates the other.
3. **Fault model vs. stability:** Even at identical `prefix` stability, a `raft-cft` committee (`2t > n`, crash-fault-tolerant) and a `tendermint-bft` committee (`3t > 2n`, Byzantine-fault-tolerant) carry fundamentally different trust assumptions—which already broke any single `bft-prefix` tier.
4. **Confidentiality vs. assurance:** A shielded or selective-disclosure transfer can combine strong *Computation Assurance* (`validity-proven`) with minimal *Disclosure* (`zero-knowledge` / `selective-prolly`), whereas an optimistic rollup claim adds external dependencies on *Availability*, watchtower observation, dispute liveness, and *Freshness* timing.
5. **Enterprise recovery vs. immutable settlement:** An organization's payroll log may require strict *Disclosure* (`group-encrypted`) and governed *Recovery* (key-loss takeover), while a cross-organization settlement hub forbids non-governed takeover past a certified prefix (`protectCertifiedPrefix: true`).

### 1.2 Three Strictly Separated Concerns

To eliminate the conflations found in legacy specs and settlement drafts, Chronolog separates:

1. **Input Agreement (`InputFrontier` + `ordering` + `coverage`):** Which authenticated facts/batches are admitted in a domain, in what `DomainOrderingMode`, under what fault model, epoch, height, and linked `authorityHeight`. Settling inputs makes **zero** claim about executing application programs.
2. **Computation Correctness (`ExecutionFrontier` + `computation`):** That evaluating pinned program `programHash` over an exact `InputFrontier` produces `stateOrValueRef` (established by local replay, verified checkpoint + tail, committee attestation, challengeable claim, or `ProofBackend` receipt).
3. **Economic Recognition (Consumer `AcceptancePolicy`):** Whether a relying party treats a computed state or exported asset as economically valid or actionable—combining recognized `logId`/issuance authority, acceptable `faultModel`, `recovery` fence rules, `availability`, `freshness`, and transitive `dependencies`. For example, an audit fork can achieve `local-replay`, `local-complete`, and `prefix` stability on its own `logId` while still being rejected by a merchant's economic recognition policy for an original asset.

---

## 2. Canonical `ClaimEvidence` Model (`CR-5`)

`ClaimEvidence` is the single canonical kernel record describing **what** was computed, **over which inputs**, **under what agreement and disclosure regime**, **how it was verified**, and **what foreign claims it depends on**.

### 2.1 Core Supporting Types (TypeScript — Working Schema)

```ts
/** 32-byte lowercase hex digest (SHA-256). */
export type Hex32 = string

/**
 * Canonical 32-byte principal identifier (CR-3):
 * SHA-256("chronolog/principal/v1" || mldsa65PubKeyBytes).
 */
export type PrincipalId = Hex32

/** Explicit per-domain temporal ordering contract (CR-4). */
export type DomainOrderingMode =
  | 'authored-crdt'     // (authorTimestampMs, principalId, factId) with suffix rewind
  | 'settled-sequence'  // exact sequencer/committee batch order (arrival), zero re-sort
  | 'causal-object'     // partial-order object dependency DAG; total order only on contested shared objects

/** Explicit stability derived from ordering, closure, and computation. */
export type StabilityLevel = 'provisional' | 'membership' | 'prefix'

/** Fault model of the domain's settlement authority (generalized from consensus-state.ts + CR-7). */
export type FinalityFaultModel =
  | { readonly kind: 'none'; readonly revisable: true }
  | { readonly kind: 'single-sequencer'; readonly conditionalOnNonTakeover: true }
  | { readonly kind: 'raft-cft'; readonly majorityWeight: bigint; readonly totalWeight: bigint }
  | { readonly kind: 'tendermint-bft'; readonly byzantineWeight: bigint; readonly totalWeight: bigint }
  | { readonly kind: 'external-notary'; readonly verifierId: string }

/** Exact authenticated input cut (CR-4 InputFrontier). Zero execution claim. */
export interface InputFrontier {
  readonly logId: Hex32
  readonly domainId: string
  readonly cutKind: 'complete-prefix' | 'open-set' | 'causal-closure'
  /** Canonical commitment to the authenticated input set/sequence. */
  readonly frontierRoot: Hex32
  /** Number of signed facts covered (including rejected facts that consume commandIds). */
  readonly factCount: number
  /** Highest settled batch height covered, or null if unsettled. */
  readonly settledHeight: number | null
  /** Settled authored-time watermark (authored-crdt) or batch time (settled-sequence), if any. */
  readonly throughMs: number | null
  /** Exact height and root of the dedicated `authority` domain linked by this cut (CR-2). */
  readonly authorityHeight: number
  readonly authorityRoot: Hex32
  /** True iff the domain forbids ambient external reads (on-log closed environment). */
  readonly closedEnvironment: boolean
}

/** Deterministic execution output produced by folding a pinned program over an InputFrontier (CR-4). */
export interface ExecutionFrontier {
  readonly domainStateRoot: Hex32
  /** Root of `@chronolog/prolly` DomainFoldHeads (authorLastOps keyed by principalId + topicLastOps). */
  readonly foldHeadsRoot: Hex32
  readonly bindingsRoot: Hex32
  readonly importedViewRoots: Readonly<Record<string, Hex32>>
}

/** What specific state, query answer, object version, or certified export this claim is about. */
export type StateOrValueRef =
  | {
      readonly kind: 'domain-state'
      readonly domainStateRoot: Hex32
    }
  | {
      readonly kind: 'topic-query'
      readonly topic: string
      readonly queryInputDigest: Hex32
      readonly valueDigest: Hex32
      readonly domainStateRoot: Hex32
    }
  | {
      readonly kind: 'object-version'
      readonly objectId: Hex32
      readonly version: bigint
      readonly objectDigest: Hex32
      readonly domainStateRoot: Hex32
    }
  | {
      readonly kind: 'certified-export'
      readonly exportId: Hex32
      readonly payloadDigest: Hex32
      readonly domainStateRoot: Hex32
    }

export interface ClaimSubject {
  readonly logId: Hex32
  readonly domainId: string
  /** Canonical CAS hash of the pinned domain/topic program (or bundled interpreter + contract AST). */
  readonly programHash: Hex32
  /** True iff the program binding was sealed in the authority domain at `authorityHeight`. */
  readonly bindingSealed: boolean
  readonly stateOrValueRef: StateOrValueRef
}
```

### 2.2 The Orthogonal Dimension Records & `ClaimEvidence` (TypeScript — Working Schema)

```ts
export interface OrderingEvidence {
  readonly mode: DomainOrderingMode
  readonly faultModel: FinalityFaultModel
  readonly epoch: number
  /** Settled height covered by this claim, or null when purely local/unsettled. */
  readonly height: number | null
  readonly authorityHeight: number
  /** Canonical hash of the highest applied DomainSettlementStatement, if any. */
  readonly statementHash: Hex32 | null
  /** Monotonic recovery fence height from DomainSettlementTracker. */
  readonly recoveryFence: number
  /** True iff the contract forbids weaker/timed takeover over certified prefixes. */
  readonly protectCertifiedPrefix: boolean
  /**
   * True iff same-epoch equivocation or an unresolved competing-takeover conflict
   * currently halts this domain tracker.
   */
  readonly halted: boolean
  readonly haltReason?: 'equivocation' | 'takeover-conflict'
}

/** Soundness classification reported by a CR-8 ProofBackend (never silently inflated). */
export type ProofSoundnessModel =
  | 'transparent-pq-128'
  | 'transparent-pq-conjectured'
  | 'transparent-classical-96'
  | 'custom-qualified'

export type ComputationEvidence =
  | {
      readonly kind: 'local-replay'
      /** 'genesis' = full cold replay; 'verified-prefix' = warm continuation from locally verified prefix. */
      readonly replayBasis: 'genesis' | 'verified-prefix'
      readonly executionFrontier: ExecutionFrontier
      readonly runtimeProfile: 'quickjs-ng' | 'wasm-pure' | 'wasm-strict' | 'sqlite-cas' | 'datalog-jet'
      readonly fuelConsumed: bigint
    }
  | {
      readonly kind: 'checkpoint-trusted'
      /** Page-log checkpoint-first cold read (chronolog-checkpoint/v3) + locally folded tail. */
      readonly checkpointRoot: Hex32
      readonly checkpointHeight: number
      readonly claimerPrincipalId: PrincipalId
      readonly claimerRole: 'owner' | 'admin'
      readonly tailFactsReplayed: number
      readonly executionFrontier: ExecutionFrontier
    }
  | {
      readonly kind: 'committee-attested'
      readonly committeeId: Hex32
      readonly attestedWeight: bigint
      readonly totalWeight: bigint
      readonly statementHash: Hex32
      readonly executionFrontier: ExecutionFrontier
    }
  | {
      readonly kind: 'challenged'
      readonly status: 'challenge-window-open' | 'disputed' | 'uncontested-expired' | 'slashed'
      readonly challengeWindowEndsMs: number
      readonly disputeRef?: Hex32
      readonly executionFrontier: ExecutionFrontier
    }
  | {
      readonly kind: 'validity-proven'
      /** Mirrors CR-8 ProofBackend metadata verbatim. */
      readonly backendId: string
      readonly securityProfile: string
      readonly soundnessModel: ProofSoundnessModel
      readonly vkOrImageDigest: Hex32
      readonly publicJournalHash: Hex32
      readonly receiptDigest: Hex32
      readonly executionFrontier: ExecutionFrontier
    }
  | {
      /** Explicit failure when local replay or proof verification contradicts a claimed frontier. */
      readonly kind: 'contradicted'
      readonly contradictedClaimKind: Exclude<ComputationEvidence['kind'], 'contradicted'>
      readonly reason: string
    }

export type AvailabilityEvidence =
  | {
      readonly kind: 'local-complete'
      /** All original signed facts and CAS dependency closure exist intact in the verifier's local store. */
      readonly verifiedLocalCasClosure: true
      readonly missingNodes: 0
    }
  | {
      readonly kind: 'committee-retained'
      readonly custodianSetId: Hex32
      readonly retainedWeight: bigint
      readonly requiredWeight: bigint
      readonly retentionExpiresAtMs: number | null
    }
  | {
      readonly kind: 'publicly-reconstructible'
      readonly publicationLogId: Hex32
      readonly publicationHeight: number
      readonly dataAvailabilityRoot: Hex32
    }
  | {
      readonly kind: 'stale-cache'
      /** E.g., IndexedDB persisted LiveView snapshot before Worker/WASM hydration finishes. */
      readonly cacheSource: 'indexeddb-live-view' | 'provisional-snapshot'
    }
  | {
      readonly kind: 'incomplete'
      readonly missingFactCount: number
      readonly missingCasCount: number
    }

export type DisclosureEvidence =
  | { readonly kind: 'public' }
  | {
      readonly kind: 'group-encrypted'
      readonly groupId: string // 'default' or opaque 64-hex group id
      readonly epoch: number
    }
  | {
      readonly kind: 'selective-prolly'
      readonly prollyRoot: Hex32
      readonly keyMode: 'hash-keyed' | 'order-keyed'
      readonly disclosedKeyCount: number
    }
  | {
      readonly kind: 'zero-knowledge'
      readonly backendId: string
      readonly publicJournalHash: Hex32
    }

export interface FreshnessEvidence {
  /** Local verifier wall-clock timestamp (ms) when this claim was constructed or verified. */
  readonly observedAtVerifierMs: number
  /** Highest known frontier root/height observed on the network or local sync link at read time. */
  readonly observedFrontierRoot: Hex32 | null
  readonly observedHeight: number | null
  /** Optional read-barrier nonce/height proving the read is not older than a caller-issued barrier. */
  readonly readBarrier?: {
    readonly kind: 'sync-round' | 'committee-ping' | 'authority-height'
    readonly barrierId: Hex32
    readonly satisfiedAtMs: number
  }
  /** True iff served from a persisted pre-hydration cache rather than live domain state. */
  readonly staleCache: boolean
}

export type DependencyRelation =
  | 'authority'
  | 'foreign-observation'
  | 'certified-export'
  | 'escrow-parent'
  | 'recovery-anchor'

export interface ClaimDependency {
  readonly relation: DependencyRelation
  readonly name: string
  /** True when the subject computation read or relies on this dependency. */
  readonly required: boolean
  /** 'reconciling' mirrors SHARING.md when a source has incomparable verified cuts. */
  readonly status: 'verified' | 'pending' | 'reconciling' | 'missing'
  readonly evidence: ClaimEvidence | null
}

/**
 * Canonical ClaimEvidence record (CR-5, working schema).
 * Captures every orthogonal dimension without collapsing them into a 1D finality rank.
 */
export interface ClaimEvidence {
  readonly schema: 'chronolog-claim-evidence/v1-draft'
  readonly subject: ClaimSubject
  readonly coverage: InputFrontier
  readonly ordering: OrderingEvidence
  /** Primary computation evidence plus optional corroborating proofs (e.g., checkpoint + proof). */
  readonly computation: ComputationEvidence
  readonly corroborations?: readonly ComputationEvidence[]
  readonly availability: AvailabilityEvidence
  readonly disclosure: DisclosureEvidence
  readonly stability: StabilityLevel
  readonly freshness: FreshnessEvidence
  /** Bounded acyclic list of recursive dependency claims (max depth enforced by kernel). */
  readonly dependencies: readonly ClaimDependency[]
}
```

> **Process-Local Verification Brand:** Just as `VerifiedEffectRelease` ([effect-release.ts](file:///home/werg/chronolog/packages/peer-session/src/effect-release.ts#L49-L52)) and `VerifiedRevision` ([WITNESSES.md](file:///home/werg/chronolog/docs/WITNESSES.md#L51)) are unforgeable in-process handles, the kernel maintains an internal `WeakSet<ClaimEvidence>` branding `VerifiedClaimEvidence`. Deserialized wire payloads are typed `UnverifiedClaimWire` and **cannot** be passed directly to `evaluatePolicy` for release/admission decisions until `verifyClaimEvidence(wire, verifierEnv)` checks them and returns a branded `VerifiedClaimEvidence` (§5.3).

### 2.3 Conceptual Lean 4 Data Types (Phase 0 Formal Model)

The Lean 4 kernel specification models `ClaimEvidence` as a pure inductive family (with fuel-bounded recursion on `dependencies` so totality and decidability of `evaluatePolicy` hold unconditionally):

```lean
namespace Chronolog.Evidence

abbrev Digest := ByteArray -- constrained to 32 bytes in subtype `Bytes32`
abbrev PrincipalId := Digest

inductive DomainOrderingMode where
  | authoredCrdt
  | settledSequence
  | causalObject
  deriving DecidableEq, Repr

inductive StabilityLevel where
  | provisional
  | membership
  | prefix
  deriving DecidableEq, Repr

inductive FaultModel where
  | none
  | singleSequencer
  | raftCft (majorityWeight totalWeight : Nat)
  | tendermintBft (byzantineWeight totalWeight : Nat)
  | externalNotary (verifierId : String)
  deriving DecidableEq, Repr

inductive ProofSoundnessModel where
  | transparentPq128
  | transparentPqConjectured
  | transparentClassical96
  | customQualified
  deriving DecidableEq, Repr

inductive ComputationEvidence where
  | localReplay (fromGenesis : Bool) (execRoot : Digest) (fuel : Nat)
  | checkpointTrusted (ckptRoot : Digest) (ckptHeight : Nat)
      (claimer : PrincipalId) (isOwnerOrAdmin : Bool) (tailCount : Nat) (execRoot : Digest)
  | committeeAttested (committeeId : Digest) (attestedWeight totalWeight : Nat) (execRoot : Digest)
  | challenged (status : String) (windowEndsMs : Nat) (execRoot : Digest)
  | validityProven (backendId : String) (soundness : ProofSoundnessModel)
      (vkDigest journalHash receiptDigest execRoot : Digest)
  | contradicted (reason : String)
  deriving DecidableEq, Repr

inductive AvailabilityEvidence where
  | localComplete
  | committeeRetained (retainedWeight requiredWeight : Nat) (expiresAtMs : Option Nat)
  | publiclyReconstructible (pubLogId : Digest) (pubHeight : Nat) (daRoot : Digest)
  | staleCache
  | incomplete (missingFacts missingNodes : Nat)
  deriving DecidableEq, Repr

inductive DisclosureEvidence where
  | public
  | groupEncrypted (groupId : String) (epoch : Nat)
  | selectiveProlly (prollyRoot : Digest) (hashKeyed : Bool)
  | zeroKnowledge (backendId : String) (journalHash : Digest)
  deriving DecidableEq, Repr

structure OrderingEvidence where
  mode : DomainOrderingMode
  faultModel : FaultModel
  epoch : Nat
  height : Option Nat
  authorityHeight : Nat
  recoveryFence : Nat
  protectCertifiedPrefix : Bool
  halted : Bool
  deriving DecidableEq, Repr

structure FreshnessEvidence where
  observedAtVerifierMs : Nat
  observedHeight : Option Nat
  hasReadBarrier : Bool
  staleCache : Bool
  deriving DecidableEq, Repr

structure ClaimSubject where
  logId : Digest
  domainId : String
  programHash : Digest
  bindingSealed : Bool
  stateOrValueDigest : Digest
  deriving DecidableEq, Repr

structure InputFrontier where
  logId : Digest
  domainId : String
  frontierRoot : Digest
  factCount : Nat
  settledHeight : Option Nat
  authorityHeight : Nat
  authorityRoot : Digest
  closedEnvironment : Bool
  deriving DecidableEq, Repr

inductive DependencyStatus where
  | verified | pending | reconciling | missing
  deriving DecidableEq, Repr

mutual
  inductive ClaimEvidence where
    | mk
      (subject : ClaimSubject)
      (coverage : InputFrontier)
      (ordering : OrderingEvidence)
      (computation : ComputationEvidence)
      (corroborations : List ComputationEvidence)
      (availability : AvailabilityEvidence)
      (disclosure : DisclosureEvidence)
      (stability : StabilityLevel)
      (freshness : FreshnessEvidence)
      (dependencies : List ClaimDependency) : ClaimEvidence

  inductive ClaimDependency where
    | mk
      (relation : String)
      (required : Bool)
      (status : DependencyStatus)
      (evidence : Option ClaimEvidence) : ClaimDependency
end

end Chronolog.Evidence
```

---

## 3. Composable `AcceptancePolicy` Algebra

Instead of comparing an enum integer (`tier >= FinalityTier.BFT_PREFIX`), consumers write declarative, composable **`AcceptancePolicy`** trees and evaluate them deterministically via one pure function.

### 3.1 Policy AST & Deterministic Evaluator (TypeScript — Working Schema)

```ts
export interface LocalPolicyContext {
  /** Verifier's local monotonic/wall clock in ms (never taken from untrusted statement timestamps). */
  readonly verifierNowMs: number
  /** Expected logId / programHash constraints supplied by the local application, if any. */
  readonly expectedLogId?: Hex32
  readonly expectedDomainId?: string
  /** Optional allowlist of ProofBackend IDs qualified by this host runtime (CR-8). */
  readonly qualifiedProofBackends?: ReadonlySet<string>
  /** Maximum recursive dependency depth (default: 16). */
  readonly maxDependencyDepth?: number
}

export type PolicyObligationSeverity = 'pending' | 'rejected'

export interface PolicyObligation {
  /** Machine-readable code, e.g. 'ORDERING_HALTED', 'COMPUTATION_BELOW_POLICY', 'FRESHNESS_EXPIRED'. */
  readonly code: string
  /** 'pending' = progress can still satisfy it; 'rejected' = structural/safety violation. */
  readonly severity: PolicyObligationSeverity
  /** Path inside the policy/dependency tree where the obligation failed. */
  readonly path: string
  readonly detail: string
}

export type PolicyVerdict =
  | { readonly status: 'accepted'; readonly unmetObligations: readonly [] }
  | { readonly status: 'pending'; readonly unmetObligations: readonly PolicyObligation[] }
  | { readonly status: 'rejected'; readonly unmetObligations: readonly PolicyObligation[] }

export type AcceptancePolicy =
  | { readonly kind: 'allOf'; readonly policies: readonly AcceptancePolicy[] }
  | { readonly kind: 'anyOf'; readonly policies: readonly AcceptancePolicy[] }
  | {
      readonly kind: 'requireSubject'
      readonly logIds?: readonly Hex32[]
      readonly domainIds?: readonly string[]
      readonly programHashes?: readonly Hex32[]
      readonly requireBindingSealed?: boolean
    }
  | {
      readonly kind: 'requireComputation'
      readonly allowed: readonly Exclude<ComputationEvidence['kind'], 'contradicted'>[]
      /** When 'local-replay' is allowed, require replay from genesis (forbids warm/checkpoint bases). */
      readonly requireGenesisReplay?: boolean
      /** When 'validity-proven' is allowed, restrict accepted soundness models and backends. */
      readonly allowedSoundness?: readonly ProofSoundnessModel[]
      readonly allowedBackends?: readonly string[]
      /** When 'committee-attested' is allowed, minimum numerator/denominator weight ratio. */
      readonly minCommitteeFraction?: readonly [number, number]
      /** When 'challenged' is allowed, require window expired with no active dispute. */
      readonly requireUncontestedChallenge?: boolean
    }
  | {
      readonly kind: 'requireOrdering'
      readonly allowedModes?: readonly DomainOrderingMode[]
      readonly allowedFaultModels?: readonly FinalityFaultModel['kind'][]
      readonly minStability?: StabilityLevel
      readonly requireClosedEnvironment?: boolean
      readonly requireProtectCertifiedPrefix?: boolean
      readonly allowHalted?: boolean // default false; halted domains always reject unless explicitly inspected
    }
  | {
      readonly kind: 'requireAvailability'
      readonly allowed: readonly AvailabilityEvidence['kind'][]
      readonly minRetentionLeadMs?: number
    }
  | {
      readonly kind: 'requireDisclosure'
      readonly allowed: readonly DisclosureEvidence['kind'][]
    }
  | {
      readonly kind: 'requireFreshWithin'
      readonly maxAgeMs: number
      readonly allowStaleCache?: boolean // default false
      readonly requireReadBarrier?: boolean
      /** Max lag behind observedHeight before returning 'pending'. */
      readonly maxHeightLag?: number
    }
  | {
      readonly kind: 'requireDependenciesSatisfy'
      readonly relations?: readonly DependencyRelation[]
      readonly policy: AcceptancePolicy
      /** If true, even optional (`required: false`) dependencies must satisfy `policy`. */
      readonly includeOptional?: boolean
    }
```

### 3.2 Evaluation Rules (`evaluatePolicy`)

`evaluatePolicy(policy, evidence, localContext) -> PolicyVerdict` is **pure, total, and deterministic**:

1. **Global integrity pre-checks (always enforced):**
   - If `evidence.subject.logId !== evidence.coverage.logId` or `evidence.subject.domainId !== evidence.coverage.domainId`, return `rejected` (`SUBJECT_COVERAGE_MISMATCH`).
   - If `evidence.computation.kind === 'contradicted'` or any entry in `evidence.corroborations` is `'contradicted'`, return `rejected` (`COMPUTATION_CONTRADICTED`).
   - If `evidence.ordering.halted === true` and the active ordering clause does not set `allowHalted: true`, return `rejected` (`ORDERING_HALTED`).
   - If `localContext.expectedLogId` is set and mismatches `evidence.subject.logId`, return `rejected` (`UNRECOGNIZED_LOG_ID`).
2. **Corroboration matching for `requireComputation`:**
   - The candidate computation set is `[evidence.computation, ...(evidence.corroborations ?? [])]`.
   - `requireComputation` succeeds if **at least one** non-contradicted candidate satisfies all constraints of the clause (for example, a claim that booted from `checkpoint-trusted` and later acquired a `local-replay` or `validity-proven` corroboration satisfies `requireComputation({ allowed: ['validity-proven'] })` without discarding its checkpoint provenance).
3. **Three-valued combinator semantics (`accepted` > `pending` > `rejected` for `anyOf`; `rejected` > `pending` > `accepted` for `allOf`):**
   - **`allOf(p₁, ..., pₙ)`:**
     - `accepted` iff every `pᵢ` is `accepted` (empty `allOf` is `accepted`).
     - `rejected` if any `pᵢ` is `rejected` (aggregates all unmet obligations).
     - `pending` otherwise (at least one `pending`, zero `rejected`).
   - **`anyOf(p₁, ..., pₙ)`:**
     - `accepted` iff at least one `pᵢ` is `accepted` (empty `anyOf` is `rejected`).
     - `pending` if zero `accepted` and at least one `pending`.
     - `rejected` iff every `pᵢ` is `rejected`.
4. **Distinguishing `pending` vs. `rejected`:**
   - **`pending`** denotes a gap that normal protocol progress can close without violating safety: missing local facts/nodes (`incomplete`), waiting for settlement height or `prefix` stability on a domain whose contract *can* reach it, `stale-cache` while hydrating, an active `challenge-window-open`, a `reconciling` or `pending` dependency, or `freshness` lag behind `observedHeight`.
   - **`rejected`** denotes a structural mismatch or safety violation that waiting cannot fix: `halted` equivocation/takeover conflict, `contradicted` computation, wrong `logId`/`domainId`/`programHash`, unsealed program binding when `requireBindingSealed: true`, a domain contract whose `mode` or `faultModel` can never satisfy the clause (e.g., `mode: 'authored-crdt'` when `settled-sequence` is required, or `faultModel.kind === 'none'` when `tendermint-bft` is required), `slashed` challenge, or an unqualified/insufficient `ProofBackend` soundness model.

### 3.3 Built-In Ergonomic Presets

Applications do not need to hand-assemble policy trees for common cases. `@chronolog/kernel` exports six named presets (each a plain immutable `AcceptancePolicy` object that callers can inspect, extend with `allOf`, or override):

| Preset | Ordering & Stability | Computation | Availability & Freshness | Dependencies | Primary Use Case |
|---|---|---|---|---|---|
| **`POLICY_DRAFT_LOCAL`** | Any mode/fault model; `minStability: 'provisional'`; not halted | `local-replay` or `checkpoint-trusted` | `local-complete` or `stale-cache`; `allowStaleCache: true` | Any | Instant local UI paint, offline editing drafts, pre-hydration `createLiveView` |
| **`POLICY_COLLAB_CONVERGED`** | `authored-crdt` or `settled-sequence`; `minStability: 'provisional'`; not halted | `local-replay` or `checkpoint-trusted` | `local-complete`; `allowStaleCache: false` | Required dependencies verified locally | Collaborative docs/boards where live synced state is shown without stale cache |
| **`POLICY_SETTLED_EFFECT`** | `settled-sequence`; `faultModel` ≠ `'none'`; `minStability: 'prefix'`; `closedEnvironment: true`; not halted | `local-replay` or `checkpoint-trusted` (respecting Chronolog's checkpoint-first invariant) or `validity-proven` | `local-complete`; `allowStaleCache: false` | All required dependencies satisfy `POLICY_SETTLED_EFFECT` | Default gate for `createSessionEffects` / `bindLogEffects` (page-log effect release) |
| **`POLICY_BFT_PREFIX`** | `settled-sequence` or `causal-object`; `faultModel: 'tendermint-bft'`; `minStability: 'prefix'`; `protectCertifiedPrefix: true`; `closedEnvironment: true`; not halted | `local-replay`, `checkpoint-trusted`, or `validity-proven` (`transparent-pq-128`) | `local-complete` or `publicly-reconstructible`; `allowStaleCache: false` | All required dependencies satisfy `POLICY_BFT_PREFIX` | High-stakes BFT ledger settlement, shared-object finality, merchant release |
| **`POLICY_PARANOID_REPLAY`** | Same ordering as caller's baseline (`allOf` composable); not halted | **`local-replay` with `requireGenesisReplay: true`** (explicitly forbids `checkpoint-trusted`) | `local-complete`; `allowStaleCache: false` | All required dependencies satisfy `POLICY_PARANOID_REPLAY` | Paranoid pages (`checkpoints: { trust: 'none' }`), forensic audits, zero-trust verification |
| **`POLICY_FOREIGN_EXPORT`** | Recognized source `logIds`; `settled-sequence` or `causal-object`; `faultModel` ∈ `{'tendermint-bft', 'raft-cft', 'external-notary'}` (caller-narrowed); `minStability: 'prefix'`; `bindingSealed: true`; not halted | `local-replay` OR `validity-proven` (caller-qualified `ProofBackend`) | `local-complete`, `committee-retained`, or `publicly-reconstructible`; bounded freshness | Recursive `POLICY_FOREIGN_EXPORT` | Cross-log certified exports, foreign asset admission, shared-sequencer receipts |

> **Preserving Chronolog's Checkpoint-First Invariant:** Notice that `POLICY_DRAFT_LOCAL`, `POLICY_COLLAB_CONVERGED`, `POLICY_SETTLED_EFFECT`, and `POLICY_BFT_PREFIX` all permit `checkpoint-trusted` (an owner/admin-signed `chronolog-checkpoint/v3` verified against the sequencer's chain and `authorityRoot`, plus locally folded tail). Only `POLICY_PARANOID_REPLAY` disables checkpoint trust (`requireGenesisReplay: true`), preserving O(tail) cold reads by default.

### 3.4 Deriving UI Badges & Effect Releases Cleanly

* **UI Badges:** A client evaluates a small ordered table of presets against a view's `ClaimEvidence` to render honest, non-misleading badges—for example:
  * `verdict(POLICY_BFT_PREFIX) === 'accepted'` → *"BFT Final"* (plus optional *"Replay Verified"* if `computation.kind === 'local-replay'`)
  * `verdict(POLICY_SETTLED_EFFECT) === 'accepted'` → *"Settled"* (tooltip surfaces exact `faultModel`, `height`, and whether warm-checkpoint or genesis-replayed)
  * `verdict(POLICY_COLLAB_CONVERGED) === 'accepted'` → *"Synced"*
  * `evidence.freshness.staleCache` → *"Cached (syncing…)"*
  * `evidence.ordering.halted` → *"Halted: Equivocation / Takeover Conflict"* (never silently downgraded to "Draft")
* **Effect Release (`effect-release.ts` / `bindLogEffects`):** `createSessionEffects(session, { topic, policy })` takes an optional `AcceptancePolicy` (defaulting to `POLICY_SETTLED_EFFECT` combined with `requireSubject({ logIds: [app.logId], programHashes: [EFFECTS_PROGRAM_REF], requireBindingSealed: true })`). Every call to `effects.release(effectId)` or `effects.releases()` reads the settled domain evidence, runs `evaluatePolicy(policy, evidence, ctx)`, maps `pending` → `{ kind: 'pending', reason }`, maps `rejected` → `{ kind: 'unsupported', reason }`, and mints a `WeakSet`-sealed `VerifiedEffectRelease` only on `accepted`.

---

## 4. Integration with Chronolog's Unified Domain Core (`CR-1`, `CR-5`, `CR-8`)

Under `CR-1`, `DomainFoldEngine`, `DomainSettlementTracker`, `LogSession`, and `LogApplicationSession` become the single upstream runtime. Every read and sharing API projects onto `ClaimEvidence` as follows:

### 4.1 Exact Component Mapping

| Upstream Component | Today's Mechanism | Unified `CR-5` Mapping onto `ClaimEvidence` |
|---|---|---|
| **`DomainSettlementTracker.stabilityAt()`** ([consensus-state.ts](file:///home/werg/chronolog/packages/kernel/src/consensus-state.ts#L308-L335)) | Returns `{ stability, faultModel }` from `factHeight`, `authorTimeMs`, `computationVerified`, `allImportsSettledAndVerified`. | Feeds `ordering` (`mode`, `faultModel`, `epoch`, `height`, `authorityHeight`, `statementHash`, `recoveryFence`, `protectCertifiedPrefix`, `halted`) and `stability` (`provisional \| membership \| prefix`). Note: if `halted === true`, `ordering.halted` is set explicitly and `stability` never promotes to `prefix`. |
| **`LogSession.queryFinal(domain, topic, input, options?)`** ([log-session.ts](file:///home/werg/chronolog/packages/peer-session/src/log-session.ts#L715-L747)) | Verifies pending claims (`#verifyForRelease`), queries settled fold at `throughMs`, returns `{ kind: 'final', value, binding, cut }` or `{ kind: 'pending', reason }`. | Builds a branded `VerifiedClaimEvidence` for `(domain, topic, input)` from the settled `DomainFoldEngine`, `DomainSettlementTracker`, checkpoint provenance (`checkpoint-trusted` vs. `local-replay`), and `authority` height; accepts optional `{ policy?: AcceptancePolicy }` (default `POLICY_SETTLED_EFFECT`) and returns `{ kind: 'final', value, binding, cut, evidence }` only when `evaluatePolicy` returns `'accepted'`. |
| **`LogApplicationSession.readView()`** ([log-application.ts](file:///home/werg/chronolog/packages/peer-session/src/log-application.ts#L937-L990)) | Captures snapshot with `revision.basis.state` (`'provisional' \| 'settled'`), `stateRoot`, `authorityRoot`, `bindingsRoot`, `importedViewRoots`. | `LogReadView` exposes `evidenceForDomain(domain): VerifiedClaimEvidence`, `evidenceForTopic(topic): VerifiedClaimEvidence`, and `checkPolicy(topic, policy, ctx?): PolicyVerdict`. Each domain has its own independent `InputFrontier` and `ExecutionFrontier` (`CR-2`, `CR-4`). |
| **`createLiveView()`** ([live-view.ts](file:///home/werg/chronolog/packages/peer-session/src/live-view.ts#L51-L120)) | Persists non-provisional snapshots to `chronolog-views:<profileId>` IndexedDB and emits `{ revision, value, stale: true }` before first live read. | Persisted pre-hydration paints attach synthetic `ClaimEvidence` with `availability: { kind: 'stale-cache', cacheSource: 'indexeddb-live-view' }`, `freshness.staleCache = true`, `stability: 'provisional'`. Live derivations attach the read view's real `VerifiedClaimEvidence`. `persist()` writes to IndexedDB only when `evaluatePolicy(POLICY_COLLAB_CONVERGED, evidence, ctx).status === 'accepted'`, preventing stale or provisional state from overwriting durable cache. |
| **`SHARING.md` Observations** ([SHARING.md](file:///home/werg/chronolog/docs/SHARING.md)) | `ctx.observe` / `observations.verifyStep` returns `pending \| reconciling \| verified` over `operation-sequence/v1` replay or proof receipts; knowledge joins per source. | Each observed source produces a `ClaimDependency` (`relation: 'foreign-observation'`). Complete replay yields `computation: 'local-replay'` + `availability: 'local-complete'`; a verified `ProofBackend` receipt yields `computation: 'validity-proven'` (`CR-8`); missing pages yield `status: 'pending'` (`availability: 'incomplete'`); incomparable source cuts yield `status: 'reconciling'` (never picking a timestamp winner), which causes `requireDependenciesSatisfy` to return `'pending'`. |
| **`createSessionEffects()` / `bindLogEffects()`** ([effect-release.ts](file:///home/werg/chronolog/packages/peer-session/src/effect-release.ts#L197-L260)) | Hardcodes `order === 'arrival'`, `isSealed('bind', topic)`, same-domain check, and `queryFinal`. | Expresses all checks through `AcceptancePolicy` (`POLICY_SETTLED_EFFECT` + `requireSubject` with `bindingSealed: true` + domain co-location), while allowing callers to pass stricter policies (e.g., `POLICY_BFT_PREFIX` or `POLICY_PARANOID_REPLAY`). |
| **`ProofBackend` (`CR-8`)** (`@chronolog/verify`) | Standalone RISC Zero `sequence-records` verifier. | `verifyClaimEvidence` invokes the registered `ProofBackend.verify(receipt, publicInputs, fuelMeter)` and stamps `computation: { kind: 'validity-proven', backendId, securityProfile, soundnessModel, vkOrImageDigest, publicJournalHash, receiptDigest, executionFrontier }`. |

### 4.2 Pre-Launch Clean Cutover in Tendriller (Zero Legacy Shims)

Because Chronolog and Tendriller are pre-launch, `CR-5` performs a **direct clean cutover** with zero deprecated `deriveLegacyBasisState` / `legacyStabilityAt` shims retained in `@chronolog/kernel` or `@chronolog/peer-session`:

* `DomainSettlementTracker` exposes `evidenceAt(...) -> ClaimEvidence` directly (retiring `stabilityAt()`).
* `LogReadView` exposes `view.evidence: VerifiedClaimEvidence` and `view.satisfies(policy, ctx?) -> PolicyVerdict` directly alongside `view.stateRoot` and `view.topicLastOpId(topic)` (retiring `revision.basis.state`).
* Tendriller's ~3 call sites (`session/diagnostic-actions.mjs`, `session/log-home.mjs`, `session/log-public-reader.mjs`) and `createLiveView` / `bindLogEffects` are updated directly to `evaluatePolicy(...)` and built-in presets (`POLICY_DRAFT_LOCAL`, `POLICY_COLLAB_CONVERGED`, `POLICY_SETTLED_EFFECT`) in one coordinated `pnpm dev:sync-downstream ../tendriller` pass.

---

## 5. Formal Properties & Phase 0 Verification Obligations

### 5.1 Evidence Corroboration Monotonicity

Let $\preceq_{\text{ev}}$ be the **corroboration refinement preorder** on `ClaimEvidence` for a fixed `(subject, coverage)` pair: $e_1 \preceq_{\text{ev}} e_2$ holds when $e_2$ preserves all fields of $e_1$ and only *adds non-contradicting corroborating evidence*, namely any finite combination of:

1. Appending a verified non-contradicted `ComputationEvidence` to `corroborations` (or promoting `checkpoint-trusted` → `local-replay` with identical `executionFrontier`).
2. Advancing `ordering.height` monotonically within the same non-halted epoch (or governed successor epoch) while keeping `coverage` covered and `ordering.halted = false`.
3. Promoting `availability` from `stale-cache` / `incomplete` → `committee-retained` / `publicly-reconstructible` → `local-complete`.
4. Promoting `stability` along `provisional < membership < prefix` once the domain's settlement and closure preconditions hold.
5. Upgrading a `ClaimDependency` from `pending` / `missing` / `reconciling` to `verified` with evidence $d_2$ satisfying $d_1 \preceq_{\text{ev}} d_2$.

**Monotonic policy fragment:** Every combinator in §3.1 is monotonic with respect to $\preceq_{\text{ev}}$ (assuming `verifierNowMs` is fixed for `requireFreshWithin`). Adding corroborating evidence **never** downgrades an already `accepted` verdict to `pending` or `rejected`.

### 5.2 Explicit Handling of Conflicting Evidence (Non-Silent Halt)

Corroboration monotonicity applies strictly to **consistent** evidence. Conflicting evidence MUST NEVER be merged via timestamp heuristics or silently dropped:

| Conflict Type | Kernel Behavior | Policy Verdict Impact |
|---|---|---|
| Same-epoch equivocation (`DomainSettlementTracker`) | Sets `ordering.halted = true`, `haltReason = 'equivocation'`, emits `EquivocationEvidence`. | Every policy with `allowHalted !== true` returns **`rejected`** (`ORDERING_HALTED`). |
| Competing takeover conflict | Sets `ordering.halted = true`, `haltReason = 'takeover-conflict'`, emits `TakeoverConflictEvidence`. | Returns **`rejected`** (`ORDERING_HALTED`) until a governed takeover advances past the conflict. |
| Computation contradiction (e.g., local replay disagrees with `checkpoint-trusted` or `committee-attested` `domainStateRoot`) | Marks `computation = { kind: 'contradicted', ... }` (never silently overwrites `checkpoint-trusted`). | Global pre-check returns **`rejected`** (`COMPUTATION_CONTRADICTED`) for every policy. |
| Incomparable foreign observation cuts (`SHARING.md`) | Marks dependency `status: 'reconciling'`. | `requireDependenciesSatisfy` returns **`pending`** (`DEPENDENCY_RECONCILING`), never choosing a timestamp winner. |

### 5.3 Non-Forgeability of Process-Local Verified Claims

A serialized `ClaimEvidence` structure transmitted over HTTP, WebRTC, or storage is **untrusted data** (`UnverifiedClaimWire`):

1. **Brand isolation:** `@chronolog/kernel` maintains a module-private `WeakSet<object>` (`VERIFIED_CLAIMS`). Only kernel verification routines (`LogSession`, `DomainFoldEngine`, `verifyClaimEvidence`) may freeze a `ClaimEvidence` object and register it in `VERIFIED_CLAIMS`.
2. **Boundary enforcement:** `isVerifiedClaimEvidence(x)` checks `VERIFIED_CLAIMS.has(x)`. Security-sensitive consumers (`createSessionEffects`, foreign asset admission, `LogSession.queryFinal`, `evaluateVerifiedPolicy`) **reject** any unbranded object (`CLAIM_EVIDENCE_UNVERIFIED`) even if its JSON fields claim `computation.kind === 'local-replay'` or `availability.kind === 'local-complete'`.
3. **Wire verification:** Re-hydrating a wire claim (`verifyClaimEvidence(wire, env)`) never trusts the sender's `computation`, `availability`, or `ordering` flags; it verifies signatures against the domain's `DomainSettlementTracker`, verifies `ProofBackend.verify()` locally, or runs isolated replay in a closed CAS view (`WITNESSES.md`), and stamps `freshness.observedAtVerifierMs` from the **verifier's own clock**.

### 5.4 Phase 0 Lean 4 Verification Obligations

Before freezing wire tags in Phase 0, the Lean 4 reference model (`Chronolog.Evidence`) must prove the following five theorems (checked by `lean4` and compiled to executable test parity against the TypeScript kernel):

```lean
-- T1. Totality & Determinism: evaluatePolicy is a pure total function (no partiality, no ambient IO).
theorem evaluatePolicy_deterministic
    (p : AcceptancePolicy) (e : ClaimEvidence) (ctx : LocalPolicyContext) :
    evaluatePolicy p e ctx = evaluatePolicy p e ctx := rfl

-- T2. Corroboration Monotonicity: adding consistent corroborating evidence never weakens acceptance.
theorem evaluatePolicy_monotone
    (p : AcceptancePolicy) (e1 e2 : ClaimEvidence) (ctx : LocalPolicyContext)
    (hMono : MonotonicPolicy p)
    (hRef  : Corroborates e1 e2)
    (hAcc  : (evaluatePolicy p e1 ctx).status = .accepted) :
    (evaluatePolicy p e2 ctx).status = .accepted

-- T3. Equivocation / Halt Safety: a halted ordering never satisfies settled/BFT effect policies.
theorem halted_never_accepted_for_settlement
    (p : AcceptancePolicy) (e : ClaimEvidence) (ctx : LocalPolicyContext)
    (hPol  : p = POLICY_SETTLED_EFFECT ∨ p = POLICY_BFT_PREFIX)
    (hHalt : e.ordering.halted = true) :
    (evaluatePolicy p e ctx).status = .rejected

-- T4. Contradiction Safety: contradicted computation is rejected by every policy.
theorem contradicted_always_rejected
    (p : AcceptancePolicy) (e : ClaimEvidence) (ctx : LocalPolicyContext)
    (hBad  : HasContradiction e) :
    (evaluatePolicy p e ctx).status = .rejected

-- T5. Transitive Dependency Closure: if a required dependency fails `pDep`,
--     `requireDependenciesSatisfy pDep` never accepts the parent claim.
theorem dependency_failure_propagates
    (pDep : AcceptancePolicy) (e : ClaimEvidence) (d : ClaimDependency) (ctx : LocalPolicyContext)
    (hMem  : d ∈ e.dependencies)
    (hReq  : d.required = true)
    (hFail : d.status ≠ .verified ∨
             ∀ de, d.evidence = some de → (evaluatePolicy pDep de ctx).status ≠ .accepted) :
    (evaluatePolicy (.requireDependenciesSatisfy pDep) e ctx).status ≠ .accepted
```

### 5.5 Phase 0 Executable Conformance Test Vectors

Every runtime target (Node.js, Chromium, Cloudflare `workerd`, and the Lean 4 reference evaluator) must pass the following conformance suite before wire schemas are frozen:

| Vector ID | Scenario | Expected Verdict & Key Obligation |
|---|---|---|
| **`EV-01`** | Cold page-log read booted from verified `chronolog-checkpoint/v3` + 3 tail facts replayed (`settled-sequence`, `tendermint-bft`, `prefix`) | `POLICY_SETTLED_EFFECT` → **`accepted`**; `POLICY_BFT_PREFIX` → **`accepted`**; `POLICY_PARANOID_REPLAY` → **`rejected`** (`COMPUTATION_GENESIS_REPLAY_REQUIRED`) |
| **`EV-02`** | Same domain after background full replay from genesis adds `local-replay` corroboration | `POLICY_PARANOID_REPLAY` → **`accepted`**; all previously accepted policies remain **`accepted`** (verifies **T2**) |
| **`EV-03`** | `DomainSettlementTracker` receives same-epoch equivocation at settled height | `ordering.halted = true`; `POLICY_SETTLED_EFFECT`, `POLICY_BFT_PREFIX`, `POLICY_COLLAB_CONVERGED` → **`rejected`** (`ORDERING_HALTED`, verifies **T3**) |
| **`EV-04`** | IndexedDB stale snapshot emitted by `createLiveView` before Worker boot (`staleCache: true`) | `POLICY_DRAFT_LOCAL` → **`accepted`**; `POLICY_COLLAB_CONVERGED` → **`pending`** (`STALE_CACHE_FORBIDDEN`); `POLICY_SETTLED_EFFECT` → **`pending`** |
| **`EV-05`** | `validity-proven` claim from RISC Zero backend (`transparent-classical-96`) evaluated against `POLICY_BFT_PREFIX` (`transparent-pq-128`) | **`rejected`** (`PROOF_SOUNDNESS_INSUFFICIENT`) — prevents silent soundness inflation (`CR-8`) |
| **`EV-06`** | `validity-proven` claim with valid `transparent-pq-128` receipt, `availability: 'incomplete'`, `ordering.faultModel: 'none'` | `POLICY_FOREIGN_EXPORT` → **`rejected`** (`ORDERING_FAULT_MODEL_UNSUPPORTED`) + **`pending`** (`AVAILABILITY_INCOMPLETE`) — proves validity proof alone does not confer finality |
| **`EV-07`** | Audit fork (`logId = forkId`) with `local-replay`, `local-complete`, `prefix` evaluated against merchant policy pinned to `expectedLogId = originalLogId` | **`rejected`** (`UNRECOGNIZED_LOG_ID`) — enforces separation of computation correctness from economic recognition |
| **`EV-08`** | Foreign observation dependency with two incomparable source cuts (`status: 'reconciling'`) | `requireDependenciesSatisfy(POLICY_FOREIGN_EXPORT)` → **`pending`** (`DEPENDENCY_RECONCILING`, verifies **T5**) |
| **`EV-09`** | Deserialized JSON wire object claiming `computation.kind = 'local-replay'` passed directly to `createSessionEffects` / `evaluateVerifiedPolicy` without `verifyClaimEvidence` | Throws `CLAIM_EVIDENCE_UNVERIFIED` — enforces process-local non-forgeability (§5.3) |
| **`EV-10`** | Checkpoint root contradicted by subsequent local replay (`domainStateRoot` mismatch) | `computation.kind = 'contradicted'`; every policy including `POLICY_DRAFT_LOCAL` → **`rejected`** (`COMPUTATION_CONTRADICTED`, verifies **T4**) |
| **`EV-11`** | Raft CFT domain (`raft-cft`, `prefix`, `settled-sequence`) evaluated against `POLICY_SETTLED_EFFECT` vs. `POLICY_BFT_PREFIX` | `POLICY_SETTLED_EFFECT` → **`accepted`**; `POLICY_BFT_PREFIX` → **`rejected`** (`ORDERING_FAULT_MODEL_UNSUPPORTED`) |
| **`EV-12`** | Direct `view.satisfies(POLICY_SETTLED_EFFECT)` & `view.satisfies(POLICY_COLLAB_CONVERGED)` across provisional, settled, stale-cache, and halted `ClaimEvidence` inputs | Exact `accepted` / `pending` / `rejected` verdicts with zero legacy `basis`/`stabilityAt` shims; `halted` strictly `rejected` (`ORDERING_HALTED`) |

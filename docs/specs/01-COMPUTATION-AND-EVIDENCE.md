# 01 — Computation, Agreement Dimensions & Claim Evidence

**Status:** Active foundational specification (Pass 4, 2026-12-14).  
**Upstream Baseline:** [00 — Chronolog Integration](00-CHRONOLOG-REFACTORS.md) on Chronolog main `a20f857a`. Each domain declares its finality verifier in the `authority` domain (Spec 00 §3.1). On main every domain uses `none` or `anchor-quorum`: Chronolog's anchor finality, decided by `decideDomain` from the declared signers' anchor statements (Spec 00 §3.3). `bft-qc` (a weighted committee's `SettlementQC` and execution QC over a final cut) is offline evidence only (Spec 00 §3.2). Nothing depends on a trusted notary (a notary is one anchor policy option). Applications never wait for finality in normal paths; every final view in this spec is an opt-in.  
**Companion Specifications:** [02 — Temporal Semantics](02-TEMPORAL-SEMANTICS.md) · [03 — Resources and Authority](03-RESOURCES-AND-AUTHORITY.md) · [05 — Authenticated State and Witnesses](05-AUTHENTICATED-STATE-AND-WITNESSES.md) · [06 — Composition and Minimal Core](06-COMPOSITION-AND-MINIMAL-CORE.md)  
**Primary Implementation Targets:** `@chronolog/verify` (the proof-verifier registry, Spec 00 §5.2 `CR-8`), `@chronolog/peer-session` (`log-session.ts`, `log-anchors.ts`, `log-application.ts`, `live-view.ts`, `effect-release.ts`). Ledger side: `packages/core/src/types.ts` (every type below), `packages/core/src/evidence.ts` (evaluators, presets, `verifyCertifiedExport`), `packages/core/src/local-claim.ts` (the `VerifiedClaim` handle), `packages/core/src/final-cut.ts` (`finalCutOf`, `verifyFinalCuts`), `packages/core/src/domains.ts` (`FinalityVerifier`, `anchorPolicyHash`, `decideAnchorFinality`).

> **Sole Canonical Ownership ([Spec 00 §2.1](00-CHRONOLOG-REFACTORS.md)):** This document is the **sole authoritative owner** of `ClaimBundle`, `VerifiedClaim`, `PolicyContext` (`LocalPolicyContext | ClosedPolicyContext`), `AvailabilityClaim` (`history-complete`, `continuation-complete`, `claim-witness-complete`, `externally-retained`), `AcceptancePolicy` (`ClosedAcceptancePolicy` and the full `AcceptancePolicy`, which adds the local clauses), and the closed vs. local policy evaluation semantics.
>
> **Imported Frontier & Codec Contracts (`P0.1`, `P0.2`):** `Digest32`, `PrincipalId`, `U64`, `CommittedAuthorityLink`, `FinalCutAuthorityLink`, `CommittedDependencyLinks`, `InputFrontier`, `ExecutionFrontier`, and `CertifiedFrontier` are **owned by [Spec 02](02-TEMPORAL-SEMANTICS.md)** and imported verbatim—never redefined here. All portable wire structures use the **Strict Ledger CBOR** profile (`encodeLedgerCbor` / `decodeLedgerCbor`) and Normative Hash Preimage Registry in [Spec 00 §2.2–§2.3](00-CHRONOLOG-REFACTORS.md).
>
> **Roadmap Alignment ([Spec 06 §4](06-COMPOSITION-AND-MINIMAL-CORE.md)):** Wire tags freeze only after Phase 0 independent Lean 4 + TypeScript evaluators pass the **11 golden conformance vectors** (`conformance/golden-vectors.test.ts`) ([Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)). Runtime `ClaimBundle`/`VerifiedClaim`/`AcceptancePolicy` cutover (`CR-5`), Lean 4 policy theorems (`T1`–`T5`, not yet mechanized), and the full policy conformance suite (`EV-01`–`EV-17`) execute in **Phase 2** (with closed on-log `CertifiedExport` policy admission exercised in **Phase 4** and substantive proof-backend qualification in **Phase 5**).

---

## 1. The Eight Orthogonal Agreement Dimensions

Chronolog is a runtime where computations declare the exact agreement guarantees they require rather than inheriting one monolithic consensus mode. A single 1D "finality ladder" (such as the retired `provisional → local-eventual → tsa-soft → bft-prefix → hub-optimistic → zk-final` hierarchy) conflates independent properties of distributed systems and misleads both protocols and application developers.

Every claim produced or consumed by Chronolog and `chronolog-ledger` sits in an **eight-dimensional partial order**:

| # | Dimension | Question Answered | Concrete Examples |
|---|---|---|---|
| **1** | **Authority** | Who may authorize inputs, bind programs, or govern rules? | Single owner, org Datalog policy, capability/object owner, fixed committee, weighted/permissionless validator set |
| **2** | **Ordering** | How is the relative order of admitted inputs established? | Unordered set; authored order `(authorTime, factId)` with a final prefix decided by the domain's finality verifier (`authored-order`, on main: anchors under a notary, owners or committee policy); certified batch order (`settled-sequence`, not on main) |
| **3** | **Conflict Resolution** | When concurrent valid intents contend, how is the winner decided? | Deterministic CRDT merge, deterministic rejection, bounded escrow / allowance split, serial execution in settled order, deterministic arbitration |
| **4** | **Computation Assurance** | Why should a verifier believe the output matches running the pinned program on those inputs? | Local replay from genesis or verified prefix (`local-replay`), owner/admin Chronolog checkpoint + tail fold (`checkpoint-trusted`), `bft-qc` execution QC (`committee-attested`), fraud-provable optimistic window (`challenged`), transparent validity proof (`validity-proven`) |
| **5** | **Availability** | What inputs/witnesses are available to inspect, dispute, or continue? | Complete genesis history + CAS closure (`history-complete`), verified Chronolog checkpoint base + tail + CAS closure (`continuation-complete`), minimal claim/prolly proof bundle (`claim-witness-complete`), signed custodian quorum or public DA (`externally-retained`); local non-complete diagnostics (`stale-cache`, `incomplete`) |
| **6** | **Disclosure** | Who can observe the inputs, witnesses, or resulting state? | Public plaintext (`public`), group-encrypted envelope (`group-encrypted`), selective `@chronolog/prolly` key/range proof (`selective-prolly`), zero-knowledge statement (`zero-knowledge`) |
| **7** | **Recovery** | Under what rules can the domain survive key loss, liveness failure, or equivocation? | Owner key recovery, social/threshold recovery; a final prefix never moves back, so no recovery rewrites it |
| **8** | **Resource Discipline** | What structural invariants constrain state transitions? | Ordinary JSON/SQL data, bounded rights/escrows, versioned capability objects, Lean-verified total transition programs (`CRL` + `nanoda-lean4.wasm`) |

### 1.1 Why These Dimensions Are Incomparable (No 1D Finality Rank)

No total order exists across realistic computations:

1. **Validity proof ≠ finality, availability, or canonicality:** A transparent STARK (`validity-proven`) proves only that a pinned program evaluated over a specific `InputFrontier` yields `ExecutionFrontier`. By itself, it does **not** establish which competing input sequence is canonical (Ordering), whether the state bytes remain retrievable to spend successor objects (Availability), whether the read is current (Freshness), whether the issuer's governance is acceptable (Authority), or whether an external merchant recognizes the asset (Economic Recognition).
2. **Anchor-final input ordering + owner checkpoint ≠ certified execution (`P0.11`):** A sparse page-log reader booted from an owner/admin-signed checkpoint on a domain with anchor finality holds `ordering.faultModel = { kind: 'anchor-quorum', … }`, `computation = 'checkpoint-trusted'`, and `availability = 'continuation-complete'`. The anchors make the input prefix final; they say nothing about execution. Trusting the checkpoint means trusting the owner/admin who signed the fold—it does **not** constitute independent replay or committee-certified execution.
3. **Local replay vs. remote committee:** A peer running `local-replay` (`history-complete`) over the provisional edits of a collaborative log has strictly stronger *Computation Assurance* and *Availability* than a light client accepting a `committee-attested` execution certificate (`claim-witness-complete`) without replaying, while having weaker *Ordering* stability (`provisional` vs. `prefix`). Neither dominates the other.
4. **Fault model vs. stability:** Even at identical `prefix` stability, a notary policy (one key decides) and a committee policy (accept with `q` of `n` listings, refuse once `n − q + 1` veto) carry different trust assumptions. The `anchor-quorum` fault model records the policy hash, the deciding quorum and the signer total, so a relying party can tell them apart (`minAnchorQuorum`).
5. **Enterprise recovery vs. immutable settlement:** An organization's payroll log may require strict *Disclosure* (`group-encrypted`) and governed key *Recovery*, while a cross-organization settlement hub relies on a final prefix that nothing rewrites. Anchor finality gives that: the cut never moves back and decisions never change, whatever any replica dispatched locally ([Spec 02 §1.1](02-TEMPORAL-SEMANTICS.md)).

### 1.2 Three Strictly Separated Concerns

To eliminate the conflations found in legacy specs and settlement drafts, Chronolog separates:

1. **Input Agreement (`InputFrontier` + `verifiedOrdering`):** Which authenticated facts are admitted in a domain, in what lane, under what `contractHash`, `faultModel` and final cut, and against which authenticated `authority` execution cut. Settling inputs makes **zero** claim about executing application programs.
2. **Computation Correctness (`ExecutionFrontier` + `computationFacts`):** That evaluating pinned `(programHash, configHash)` over an exact `InputFrontier` and exact `requiredDependencies` produces `ExecutionFrontier` and the specific `claimedOutputDigest` (established by local replay, verified checkpoint + tail, `bft-qc` execution QC, challengeable derivation, or a receipt from a backend in the proof-verifier registry).
3. **Economic Recognition (Consumer `AcceptancePolicy`):** Whether a relying party treats a computed state or exported asset as economically valid or actionable—combining recognized `logId`/`domainId`/issuance authority, acceptable `faultModel`, `availability`, `freshness` (in local acceptance), and committed `requiredDependencies`. An audit fork can achieve `local-replay`, `history-complete`, and `prefix` stability on its own `logId` while still being rejected by a merchant's economic recognition policy pinned to the original `logId`.

---

## 2. Three-Layer Evidence Architecture (`CR-5`, `P0.1`, `P0.11`)

A single `ClaimEvidence` object that mixes portable signed proofs with local wall clocks, local CAS availability caches, local read barriers, and ambient halts breaks deterministic consensus admission: two replicas with identical signed inputs (or an auditor replaying a year later) would evaluate foreign evidence differently.

Accordingly, Chronolog splits evidence strictly into **three layers**:

```mermaid
flowchart LR
    CB["Layer 1: ClaimBundle<br/>Portable deterministic Strict Ledger CBOR<br/>(zero local clocks, caches, or ambient halts)"]
    CB -->|"verifyCertifiedExport, closedEnvironment: true<br/>(pinned trust anchors only)"| CVC["ClosedVerifiedClaim<br/>(deterministic closed execution)"]
    CB -->|"verifyCertifiedExport, closedEnvironment: false<br/>(+ LocalObservations)"| VC["Layer 2: VerifiedClaim<br/>Process-local handle (local-claim.ts)<br/>(never deserialized from JSON/IDB)"]
    CVC -->|"evaluateClosedAdmissionPolicy<br/>+ ClosedPolicyContext"| CV["Deterministic PolicyVerdict<br/>(identical across replicas & years)"]
    VC -->|"evaluateLocalAcceptancePolicy<br/>+ LocalPolicyContext"| LV["Local PolicyVerdict<br/>(UI badges, effect release, offline verify)"]
```

At HEAD the only verifier is `verifyCertifiedExport(obj, policy, env)` (`evidence.ts`). It accepts a `CertifiedExport` whose `claimBundle` covers a `final-cut` input (`FinalCutInput`, carrying a Chronolog finality certificate that `verifyFinalCuts` accepted and passed in as `env.finalCuts`) with `committee-quorum` QCs over it (the `bft-qc` evidence of Spec 06 §2), and whose `opening.stateProof` is a Chronolog prolly inclusion proof of `objects/<hex stateKey>` under the execution's tables root (domain `chronolog-ledger/tables/v1`, order-keyed; else `export:wrong_proof_kind` or `export:bad_prolly_proof`). The proven value must decode as a `VersionedObject` with `objectId === core.stateKey`, `domainId === core.sourceDomainId` and a datum whose `exportId` is the export's (else `export:core_binding_mismatch`); an optional `opening.checkpointHeader` (Chronolog checkpoint header JSON) must name that tables root for `core.sourceTopic` (else `export:bad_opening_chain`). It builds a `ClosedVerifiedClaim` (`env.closedEnvironment: true`) or a `VerifiedClaim` (`false`, minted by `localHandle`), and runs the matching evaluator. A general `verifyClaimBundle` / `verifyClosedClaimBundle` for every coverage kind, including anchor-final page-log cuts, is the Phase 2 `CR-5` cutover (Spec 00 §5.2) and does not exist yet.

### 2.1 Imported Canonical Frontier Types (Owned by Spec 02 — Verbatim) (`P0.1`)

Spec 01 **does not define** `InputFrontier`, `ExecutionFrontier` or `CertifiedFrontier`. They are imported verbatim from [Spec 02 §2](02-TEMPORAL-SEMANTICS.md) (all in `packages/core/src/types.ts`), using [Spec 00 §2.3](00-CHRONOLOG-REFACTORS.md) binary/integer primitives:

```ts
import type {
  Digest32,                  // Uint8Array, exact 32 bytes (CBOR bstr(32))
  PrincipalId,               // SHA-256("chronolog/principal/v1" || mldsa65PubKey[1952])
  U64,                       // bigint (0n .. 2n**64n - 1n)
  DomainOrderingMode,        // 'authored-crdt' | 'settled-sequence' (OrderingEvidence.mode)
  CommittedAuthorityLink,    // { authorityCutMs, authorityStatementHash, authorityRoot } (ProvisionalOverlayInput.authorityLink)
  FinalCutAuthorityLink,     // { authorityCutMs, authorityRoot } (FinalCutInput.authorityLink)
  CommittedDependencyLinks,  // { localViews?: { [name]: { throughMs, viewRoot } }, foreignImports?: { [name]: { logId, domainId, finalThroughMs, statementHash, domainStateRoot } } }
  InputFrontier,             // ProvisionalOverlayInput | FinalCutInput
  FinalCutInput,             // { kind: 'final-cut', logId, domainId, orderingMode, contractHash: Digest32 | null, certificate: FinalityCertificate (vendored, packages/core/src/chronolog-finality/), authorityLink: FinalCutAuthorityLink, dependencies, closedEnvironment }
  ExecutionFrontier,         // { inputFrontierHash, domainStateRoot, statementFuelUsed }, encoded as that 3-element array
  CertifiedFrontier,         // { inputFrontier, inputCert, execution?: { executedInputFrontier, executedInputCert, executionFrontier, executionCert, tipAncestry? } }
} from './02-temporal-semantics'
```

Canonical digests follow [Spec 00 §2.2](00-CHRONOLOG-REFACTORS.md):
- `inputFrontierHash = hashDomain('inputFrontier', encodeLedgerCbor(encodeInputFrontier(inputFrontier)))`. For a `FinalCutInput` the preimage is the 9-element array `['final-cut', logId, domainId, orderingMode, contractHash, certificateRef, { authorityCutMs, authorityRoot }, dependencies, closedEnvironment]`, where `certificateRef` is the 32 bytes of `finalityCertificateRef(certificate)`; a `ProvisionalOverlayInput` is encoded as its map.
- A `FinalCutInput` stores nothing its Chronolog finality certificate (`chronolog-finality-certificate/v1`) already holds. `finalCutOf(input)` (`final-cut.ts`) derives the values used below and throws `TypeError('final-cut:lane')` for a certificate not on the `authored-order` lane: `finalThroughMs = certificate.cut.finalThroughMs`, `statementHash` = `finalityCertificateRef(certificate)`, `predecessorHash` = `certificate.start.verifierStateRoot` (null from the genesis), `inputCommitment` = the root `certificate.decided.accepted`, `factCount = certificate.decided.count.accepted`, and `authorityStatementHash` = the ref `certificate.authority` (null for the authority domain). `authorityLink.authorityCutMs` must equal the cut of the authority certificate (the certificate's own cut for the authority domain); `verifyCertifiedExport` checks this against `env.finalCuts` (Spec 02).
- `domainStateRoot` is the ledger's **tables root**: the 32-byte CAS hash of the root header of the one order-keyed Chronolog prolly tree (domain `chronolog-ledger/tables/v1`) holding all seven ledger tables under keys `<table>/<lowercase hex key>` (Spec 05). The same value appears in `ExecutionFrontier`, `StateOrValueRef`, witnesses, `LedgerStepStatement` and certified exports.
- `executionFrontierHash = hashDomain('executionFrontier', encodeLedgerCbor(encodeExecutionFrontier(executionFrontier)))`

### 2.2 Exact Subject Identity, Availability Classes & Layer 1 (`ClaimBundle`) (`P0.11`)

Every claim binds the exact subject, contract, authority execution root, program/config pair, specific claimed output, and committed dependency slots:

```ts
/** Explicit stability derived from ordering, closure, and computation. */
export type StabilityLevel = 'provisional' | 'membership' | 'prefix'

/**
 * What a final ordering relies on: the finality verifier the domain declared in the authority domain.
 * `none`: nothing becomes final. `anchor-quorum`: Chronolog anchor finality under a notary, owners or
 * committee policy; quorum and total count signers until weighted anchors land (Spec 00 §5.2 `CR-7`).
 * No ledger code builds an `anchor-quorum` fault model yet. `bft-qc`: a weighted committee's quorum
 * certificates, offline evidence only on main (Spec 06 §2); `verifyCertifiedExport` sets it from the
 * commit QC. `quorumWeight` is the weight that decided; either is sound while faulty weight stays below
 * `2 * quorumWeight - totalWeight`.
 */
export type FinalityFaultModel =
  | { readonly kind: 'none'; readonly revisable: true }
  | {
      readonly kind: 'anchor-quorum'
      readonly policyHash: Digest32   // anchorPolicyHash(policy) of the domain's declared anchor policy (domains.ts)
      readonly quorumWeight: U64
      readonly totalWeight: U64
    }
  | {
      readonly kind: 'bft-qc'
      readonly committeeConfigHash: Digest32
      readonly quorumWeight: U64
      readonly totalWeight: U64
    }

/** What specific state, query answer, object version, or certified export this claim is about. */
export type StateOrValueRef =   // every domainStateRoot is the ledger tables root (§2.1)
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
      readonly claimedOutputDigest: Digest32 // canonical VersionedObject digest; opened by a prolly proof of `objects/<hex objectId>`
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
 * Commits exact contract, program and authority execution identities.
 */
export interface ClaimSubject {
  readonly logId: Digest32
  readonly domainId: string
  /** Contract hash of an economic domain; null for collaborative domains, whose policy is committed by `policyHash`. */
  readonly contractHash: Digest32 | null
  /** Canonical CAS hash of the pinned domain/topic program (or bundled interpreter + CRL AST). */
  readonly programHash: Digest32
  /** Canonical hash of the binding's execution configuration (the canonical empty hash when there is none). */
  readonly configHash: Digest32
  /** True iff the program binding was sealed in the authority domain at `authorityCutMs`. */
  readonly bindingSealed: boolean
  /** The authority domain's final cut (`coverage.authorityLink.authorityCutMs`) and its executed `authorityRoot`. */
  readonly authorityCutMs: U64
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

/** Proof-verifier registry descriptor & receipt (Spec 00 §3.1, §5.2 `CR-8`; substantive PQ qualification in Phase 5). */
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
  /** Optional opening of `stateOrValueRef`: a Chronolog `chronolog-prolly-proof/v1` inclusion/absence proof under the tables root, or a `chronolog-ledger-witness/v3` TransitionWitness (the recorded CAS nodes the transition reads, plus the programs). Not read by any verifier at HEAD. */
  readonly stateWitnessCbor?: Uint8Array
  /** Optional validity proof receipts from registered backends corroborating this exact execution & output. */
  readonly proofReceipts?: readonly ProofReceipt[]
  /** Optional signed custodian retention attestations (portable external availability evidence). */
  readonly retentionAttestationsCbor?: readonly Uint8Array[]
  /** Optional public DA / publication anchor proof (portable external availability evidence). */
  readonly daAnchorsCbor?: readonly Uint8Array[]
  /** Optional portable equivocation proof for this domain (e.g. two conflicting anchor statements of one signer). */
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
       * Verifier holds a verified Chronolog checkpoint base + all tail facts through `coverage`
       * + CAS closure needed to fold forward and answer reads/queries.
       * This is what sparse checkpoint-first page-log readers hold!
       */
      readonly kind: 'continuation-complete'
      readonly checkpointRoot: Digest32
      readonly checkpointThroughMs: U64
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
            readonly publicationMs: U64
            readonly dataAvailabilityRoot: Digest32
          }
    }

/** Non-complete local diagnostic state (never satisfies positive availability clauses). */
export type LocalAvailabilityDiagnostic =
  | { readonly kind: 'complete' }
  | { readonly kind: 'incomplete'; readonly missingFactCount: U64; readonly missingCasCount: U64 }
```

### 2.3 Exact Corroboration Identity & Layer 2 (`VerifiedClaim`) (`P0.11`)

Every verified computation fact (primary or corroborating) MUST carry an explicit **`ComputationBinding`** matching the exact 9-tuple of the claim. A valid proof or replay for a different output, different execution root, different config, or different dependency set can **never** corroborate the claim:

```ts
/** Exact 9-tuple binding a computation proof/replay to ONE specific claim & output. */
export interface ComputationBinding {
  readonly logId: Digest32
  readonly domainId: string
  readonly contractHash: Digest32 | null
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
      /** Verified Chronolog checkpoint (its stateRoot commits to the ledger topic state, hence the tables root) + locally folded tail. NEVER committee-certified execution! */
      readonly checkpointFormat: 'chronolog-log-checkpoint/v2'
      readonly checkpointRoot: Digest32
      readonly checkpointThroughMs: U64
      readonly claimerPrincipalId: PrincipalId
      readonly claimerRole: 'owner' | 'admin'
      readonly tailFactsReplayed: U64
    }
  | {
      /** `bft-qc` evidence: the committee's execution QC over the executed final cut (Spec 06 §2). */
      readonly kind: 'committee-attested'
      readonly binding: ComputationBinding
      readonly committeeId: Digest32
      readonly attestedWeight: U64
      readonly totalWeight: U64
      /** The final cut the execution QC covers (`committee-exec-cert.executedThroughMs`). */
      readonly executedThroughMs: U64
      readonly statementHash: Digest32
    }
  | {
      readonly kind: 'challenged'
      readonly binding: ComputationBinding
      readonly status: 'challenge-window-open' | 'disputed' | 'uncontested-expired' | 'slashed'
      /** Committed time when the challenge window closes. */
      readonly challengeWindowEndsMs: U64
      readonly disputeRef?: Digest32
    }
  | {
      readonly kind: 'validity-proven'
      readonly binding: ComputationBinding
      /** Mirrors ProofBackendDescriptor + ProofReceipt verbatim. */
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
  /** Equals `coverage.orderingMode` (checked as ORDERING_MISMATCH). */
  readonly mode: DomainOrderingMode
  readonly faultModel: FinalityFaultModel
  readonly contractHash: Digest32 | null
  /** The final cut (author time) the ordering covers: `coverage.certificate.cut.finalThroughMs` for a `final-cut` input, else null. */
  readonly throughMs: U64 | null
  readonly authorityCutMs: U64
  readonly authorityRoot: Digest32
  /** `finalityCertificateRef(coverage.certificate)` for a `final-cut` input, else null. */
  readonly statementHash: Digest32 | null
  readonly closedEnvironment: boolean
  readonly stability: StabilityLevel
  /** True iff a portable equivocation proof halts this domain. */
  readonly halted: boolean
  readonly haltReason?: 'equivocation'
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
  | 'observed-frontier-sync'   // frontier recency directly observed from active peer sync or anchor signers
  | 'read-barrier-proof'       // fresh response to a caller-issued barrier nonce/cut
  | 'committee-ping'           // live tip observation from the domain's signers or committee
  | 'local-verification-only'  // old bundle re-verified locally with no current frontier observation

export interface ReadBarrierObservation {
  readonly kind: 'sync-round' | 'committee-ping' | 'authority-cut'
  readonly barrierId: Digest32
  readonly barrierIssuedAtMs: U64
  readonly observedFrontierHash: Digest32
  readonly observedThroughMs: U64 | null
  readonly satisfiedAtMs: U64
}

export interface LocalFreshnessObservation {
  readonly freshnessSource: FreshnessSource
  /** Local verifier clock when verification ran (informational; NOT proof of state recency). */
  readonly verifiedAtClockMs: U64
  /** Local verifier clock when frontier recency was actually observed, or null if `local-verification-only`. */
  readonly frontierObservedAtMs: U64 | null
  readonly observedFrontierHash: Digest32 | null
  /** The final cut (author time) observed at the frontier. */
  readonly observedThroughMs: U64 | null
  readonly readBarrier?: ReadBarrierObservation
}

export interface LocalObservations {
  /** Monotone set of verified availability facts (set union on refinement). */
  readonly availabilityFacts: ReadonlySet<AvailabilityClaim>
  readonly availabilityDiagnostic: LocalAvailabilityDiagnostic
  readonly freshness: LocalFreshnessObservation
  /** Locally observed halt (an anchor-signer equivocation seen by `AnchorBook`), even if not carried
   *  inside the portable ClaimBundle. */
  readonly localHalt: {
    readonly reason: 'equivocation'
    readonly detectedAtMs: U64
  } | null
}

export interface VerifiedDependency {
  readonly slot: DependencySlot
  /** 'reconciling': a source's verified cuts are incomparable (Chronolog `PageObservationState.status` 'incomparable'). */
  readonly status: 'verified' | 'pending' | 'reconciling' | 'missing'
  readonly claim: VerifiedClaim | null
}

/**
 * LAYER 2 — Process-local verification capability. Minted ONLY by `localHandle` (`local-claim.ts`),
 * which at HEAD only `verifyCertifiedExport` calls.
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
 * Closed-environment projection (`verifyCertifiedExport` with `closedEnvironment: true`).
 * Carries no localObservations (local clocks, local disk availability, local barriers, ambient halts).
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

#### Process-Local Handle & Worker Boundary Contract (`P0.11`)

A frozen object plus a brand is not enough: a caller could mutate a nested object, `Set`, `Map` or `Uint8Array` inside a branded `VerifiedClaim` and forge a stronger claim. A process-local brand also does not survive `postMessage` / `structuredClone` across Worker boundaries.

`packages/core/src/local-claim.ts` implements rules 1 and 4; rules 2 and 3 and the upstream callers in rule 4 belong to the Phase 2 `CR-5` cutover (Spec 00 §5.2):

1. **Private snapshot, copy on access:** `localHandle(claim)` takes a `structuredClone` snapshot of the claim, returns a frozen handle whose every property getter returns a fresh `structuredClone` of the snapshot's field, and records `handle → snapshot` in a module-private `WeakMap`. `isVerifiedClaim(x)` tests membership; `claimSnapshot(handle)` returns the snapshot. Mutating the caller's input after minting, or any value read from the handle, changes no verdict.
2. **Never deserialize JSON or IndexedDB into `VerifiedClaim`:** Wire `ClaimBundle` CBOR, JSON payloads, and persisted IndexedDB snapshots (`chronolog-views:<profileId>`) are untrusted data. Deserialized pre-hydration UI caches are typed **`StaleCacheProjection`** (unverified preview state + `staleCache: true`) and are never passed to `localHandle`.
3. **Worker boundary crossing:** When a `LogSession` runs in a dedicated Worker and the UI runs on the main thread:
   - **Security-sensitive verification & effect release** run inside the owning Worker (which holds the real `VerifiedClaim`), or the receiving Worker re-verifies the portable `ClaimBundle` bytes to mint its own `VerifiedClaim`.
   - **Owner-worker UI channel:** The owning Worker may send serializable UI projections (`{ value, claimSummary, policyVerdicts }`) over its private `MessagePort`; a `structuredClone`d copy on the main thread is not a `VerifiedClaim`.
4. **Hard boundary check:** `evaluateLocalAcceptancePolicy` evaluates `claimSnapshot(claim)` and returns `rejected` (`CLAIM_EVIDENCE_UNVERIFIED`) for any object `localHandle` did not mint. `createSessionEffects`, `LogSession.queryFinal` and foreign admission must apply the same check once they take a `VerifiedClaim` (`CR-5`).

### 2.4 Layer 3 — `PolicyContext` & The Two Evaluation Environments (`P0.11`)

To enforce strict determinism inside settled domain folds while supporting rich local freshness, availability, and read-barrier policies at the edge, Chronolog defines **two distinct policy contexts and evaluators**:

| Dimension | Environment 1: Closed On-Log Admission (`evaluateClosedAdmissionPolicy`) | Environment 2: Local Acceptance (`evaluateLocalAcceptancePolicy`) |
|---|---|---|
| **Where used** | `verifyCertifiedExport` with `closedEnvironment: true`. The kernel's `readReferences` (`packages/ledger-program/src/kernel.ts`) calls it this way for a `certified-export` read-only ref, with `committedTimeMs = ctx.effectiveTimeMs`, when the batch context carries `exports`, `exportPolicy` and `exportVerifier`; the page-log reducer passes none, so a fold refuses export refs with `export:invalid_ref` at HEAD ([Spec 06 §1.3](06-COMPOSITION-AND-MINIMAL-CORE.md)) | `verifyCertifiedExport` with `closedEnvironment: false` (Carol offline verifier); after `CR-5`, `createLiveView`, `bindLogEffects` / `createSessionEffects`, `LogSession.queryFinal` |
| **Input claim** | `ClosedVerifiedClaim` (derived purely from signed `ClaimBundle` bytes) | `VerifiedClaim` (`ClaimBundle` + `localObservations`) |
| **Permitted context inputs** | `expectedSubject`, pinned on-log `trustAnchors` (at the authority cut, including `qualifiedProofBackends`), deterministic **`committedTimeMs`**, `maxDependencyDepth` | `expectedSubject`, `trustAnchors` (including `qualifiedProofBackends`), local **`verifierClockMs`**, `activeReadBarrier`, `maxDependencyDepth` |
| **Forbidden inputs** | Local wall clock, local CAS disk possession (`history-complete`/`continuation-complete`), local read barriers, ambient locally observed halts, stale caches | None (inspects full `VerifiedClaim` + `localObservations`, while refusing unbranded objects and stale-cache handles) |
| **Determinism** | **Bit-identical** across all replicas and arbitrary future historical replays (zero clock drift) | Deterministic function of `(policy, VerifiedClaim, LocalPolicyContext)` |

```ts
/** Checked only for the root claim, never for dependency claims. */
export interface ExpectedSubject {
  readonly logId?: Digest32
  readonly domainId?: string
  readonly contractHash?: Digest32
  readonly programHash?: Digest32
  readonly configHash?: Digest32
}

export interface PinnedTrustAnchors {
  /** Recognized log IDs and their pinned settlement-policy signer / governance public keys & weights. */
  readonly recognizedLogs: ReadonlyMap<string, {
    readonly logId: Digest32
    readonly pinnedCommitteeKeys?: readonly Uint8Array[]
    readonly pinnedAuthorityRoot?: Digest32
  }>
  /** Pinned proof-verifier registry descriptors qualified by this domain/host. */
  readonly qualifiedProofBackends: ReadonlyMap<string, ProofBackendDescriptor>
}

/** Context for Environment 1: Closed On-Log Admission (zero local clocks or ambient state). */
export interface ClosedPolicyContext {
  readonly expectedSubject: ExpectedSubject
  readonly trustAnchors: PinnedTrustAnchors
  /** The consuming fact's `effectiveTimeMs` (its signed author time, `tx.authorTimestampMs`; NEVER host wall clock). */
  readonly committedTimeMs: U64
  /** Hard finite recursion bound for dependency checking (must be >= 1). */
  readonly maxDependencyDepth: number
}

export interface ActiveReadBarrier {
  readonly kind: 'sync-round' | 'committee-ping' | 'authority-cut'
  readonly barrierId: Digest32
  readonly issuedAtMs: U64
  /** Least final cut: compared with `verifiedOrdering.throughMs`. */
  readonly minRequiredThroughMs?: U64
}

/** Context for Environment 2: Local Acceptance (UI, effect release, offline verification). */
export interface LocalPolicyContext {
  readonly expectedSubject: ExpectedSubject
  readonly trustAnchors: PinnedTrustAnchors
  /** Verifier's local monotonic/wall clock in ms (never taken from untrusted statement timestamps). */
  readonly verifierClockMs: U64
  /** Optional caller-issued read barrier that `localObservations.freshness.readBarrier` must match and dominate. */
  readonly activeReadBarrier?: ActiveReadBarrier
  /** Hard finite recursion bound for dependency checking (must be >= 1). */
  readonly maxDependencyDepth: number
}

export type PolicyContext = LocalPolicyContext | ClosedPolicyContext
```

### 2.5 Conceptual Lean 4 Data Types (Phase 2 Formal Model)

Design, Phase 2. The sketch below is the target shape of the Phase 2 model ([Spec 06 §4](06-COMPOSITION-AND-MINIMAL-CORE.md)): `ClaimBundle`, `VerifiedClaim`, `ClosedPolicyContext` and `LocalPolicyContext` with finite set representations (canonical duplicate-free lists) and explicit depth-indexed structural recursion. None of it is in the Lean sources yet. `formal/lean/ChronologLedger/Evidence.lean` (namespace `ChronologLedger`) holds a smaller model today: a `ClaimSubject` with `domainStateRoot` and `claimedOutputDigest` in place of `stateOrValueRef`, a `ComputationFact` structure over `Assurance`, `ClosedVerifiedClaim`, a `VerifiedClaim` with a few local flags, a `ClosedPolicyContext` with flat expected fields, and no `LocalPolicyContext`. The sketch's field names follow `types.ts` except where noted:

```lean
namespace ChronologLedger

abbrev Digest32 := ByteArray -- constrained to 32 bytes
abbrev PrincipalId := Digest32
abbrev U64 := Nat            -- constrained to < 2^64

inductive DomainOrderingMode where
  | authoredCrdt
  | settledSequence
  deriving DecidableEq, Repr

inductive StabilityLevel where
  | provisional | membership | prefix
  deriving DecidableEq, Repr

inductive FaultModel where
  | none
  | anchorQuorum (policyHash : Digest32) (quorumWeight totalWeight : U64)
  | bftQc (committeeConfigHash : Digest32) (quorumWeight totalWeight : U64)
  deriving DecidableEq, Repr

inductive ProofSoundnessModel where
  | transparentPq128 | transparentPqConjectured | transparentClassical96 | customQualified
  deriving DecidableEq, Repr

structure ComputationBinding where
  logId : Digest32
  domainId : String
  contractHash : Option Digest32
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
      (ckptThroughMs : U64) (claimer : PrincipalId) (isOwnerOrAdmin : Bool) (tailCount : U64)
  | committeeAttested (binding : ComputationBinding) (committeeId : Digest32)
      (attestedWeight totalWeight executedThroughMs : U64)
  | challenged (binding : ComputationBinding) (status : String)
      (windowEndsMs : U64)
  | validityProven (binding : ComputationBinding) (backendId : String)
      (soundness : ProofSoundnessModel) (relationId verifierDigest imageDigest journalDigest receiptDigest : Digest32)
  deriving DecidableEq, Repr

inductive AvailabilityClaim where
  | historyComplete
  | continuationComplete (ckptRoot : Digest32) (ckptThroughMs : U64)
  | claimWitnessComplete (witnessDigest : Digest32)
  | externallyRetainedCommittee (custodianSetId : Digest32) (retainedWeight requiredWeight : U64) (expiresAtMs : Option U64)
  | externallyRetainedDa (pubLogId : Digest32) (publicationMs : U64) (daRoot : Digest32)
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
  programHash : Digest32
  configHash : Digest32
  bindingSealed : Bool
  authorityCutMs : U64
  authorityRoot : Digest32
  domainStateRoot : Digest32       -- flattened from stateOrValueRef, as in Evidence.lean
  claimedOutputDigest : Digest32
  deriving DecidableEq, Repr

-- InputFrontier and ExecutionFrontier are imported directly from ChronologLedger.Frontiers (Spec 02).
-- VerifiedClaim carries monotone fact sets:
--   computationFacts  : List ComputationFact     (set semantics: membership `∈`)
--   availabilityFacts : List AvailabilityClaim   (set semantics: membership `∈`)
--   requiredDependencies : List DependencySlot   (committed inside ClaimBundle)
--   verifiedDependencies : List (String × DependencyStatus × Option VerifiedClaim)
end ChronologLedger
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
      /** Least `quorumWeight` of an `anchor-quorum` fault model (a notary decides alone with 1); any other kind fails. */
      readonly minAnchorQuorum?: U64
      readonly minStability?: StabilityLevel
      readonly requireClosedEnvironment?: boolean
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
      readonly maxCutLagMs?: U64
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

`evaluateClosedAdmissionPolicy(policy, closedClaim, closedCtx)` and `evaluateLocalAcceptancePolicy(policy, claim, localCtx)` (`evidence.ts`) share one bounded recursive evaluator. Before evaluating, `evaluateLocalAcceptancePolicy` looks up the claim's private snapshot and returns `rejected` (`CLAIM_EVIDENCE_UNVERIFIED`) for an unminted object. `evaluateClosedAdmissionPolicy` returns `rejected` (`LOCAL_CLAUSE_FORBIDDEN`) if the claim carries `localObservations`, the context carries `verifierClockMs`, or the policy tree (including `requireDependenciesSatisfy` targets) contains `requireAvailability` or `requireFreshWithin`. Each failed check below records an obligation `{ code, severity, path, detail }`:

1. **Limits:** `ctx.maxDependencyDepth` must be a safe integer `>= 1` (else `INVALID_POLICY_DEPTH`). More than 4096 visited nodes or nesting deeper than 64 rejects with `POLICY_LIMIT_EXCEEDED`. An unknown clause kind rejects with `UNKNOWN_POLICY`.
2. **Integrity pre-checks**, run on the root claim and again on every dependency claim before its policy, in this order (each `rejected`):
   - `bundle.schema === 'chronolog-claim-bundle/v1-draft'`, `subject.logId === coverage.logId`, `subject.domainId === coverage.domainId` (else `SUBJECT_COVERAGE_MISMATCH`).
   - `subject.authorityCutMs === coverage.authorityLink.authorityCutMs` and the `authorityRoot`s match (else `AUTHORITY_CUT_MISMATCH`).
   - For `final-cut`, `finalCutOf(coverage)` succeeds (the certificate is on the `authored-order` lane); `coverage.orderingMode === verifiedOrdering.mode`; and for `final-cut` `subject.contractHash === coverage.contractHash` (else `ORDERING_MISMATCH`).
   - `inputFrontierHash(coverage) === claim.inputFrontierHash`, and `bundle.execution.inputFrontierHash` matches when present (else `EXECUTION_INPUT_MISMATCH`).
   - `claim.executionFrontierHash` is the hash of `bundle.execution` (or null without one), and `subject.stateOrValueRef.domainStateRoot === bundle.execution.domainStateRoot` (else `SUBJECT_EXECUTION_MISMATCH`).
   - Root claim only: every field set in `ctx.expectedSubject` matches (`UNRECOGNIZED_LOG_ID`, `UNRECOGNIZED_DOMAIN_ID`, `UNRECOGNIZED_CONTRACT_HASH`, `UNRECOGNIZED_PROGRAM_HASH`, `UNRECOGNIZED_CONFIG_HASH`).
   - `claim.contradicted === null` (else `COMPUTATION_CONTRADICTED`, for every policy).
   - `verifiedOrdering` agrees with the bundle: `closedEnvironment`, `authorityCutMs`, `authorityRoot`, `contractHash`, and for `final-cut` `throughMs === certificate.cut.finalThroughMs` and `statementHash === finalityCertificateRef(certificate)` (else `ORDERING_MISMATCH`).
   - `dependencyCommitments.length === requiredDependencies.length`, slot IDs are unique, and `dependencyCommitments[i] === requiredDependencies[i].commitment` (else `DEPENDENCY_COMMITMENT_MISMATCH`).
   - Every fact in `claim.computationFacts` has `binding` equal to `computationBinding(bundle)`, the 9-tuple `(subject.logId, subject.domainId, subject.contractHash, subject.programHash, subject.configHash, inputFrontierHash(coverage), executionFrontierHash(execution), subject.stateOrValueRef.claimedOutputDigest, SHA-256(encodeLedgerCbor(dependencyCommitments)))`; a fact without `bundle.execution` also fails (else `CORROBORATION_BINDING_MISMATCH`). One mismatched fact rejects the whole claim.
3. **Halt:** If `verifiedOrdering.halted` (or, locally, `localObservations.localHalt !== null`), every node rejects with `ORDERING_HALTED` except a non-empty `anyOf` and a `requireOrdering` with `allowHalted: true`. An `allOf` root therefore rejects a halted claim whatever its children say.
4. **`requireSubject`:** each listed set must contain the subject's value (the same `UNRECOGNIZED_*` codes); `requireBindingSealed` with `bindingSealed === false` rejects with `BINDING_UNSEALED`.
5. **`requireOrdering`:** `allowedModes` (`ORDERING_MODE_MISMATCH`), `allowedFaultModels` (`FAULT_MODEL_MISMATCH`), `minAnchorQuorum` (fault model must be `anchor-quorum` with `quorumWeight >= minAnchorQuorum`, else `FAULT_MODEL_MISMATCH`), `requireClosedEnvironment` (`OPEN_ENVIRONMENT`); all `rejected`. `minStability` above the claim's stability along `provisional < membership < prefix` is `pending` (`STABILITY_INSUFFICIENT`).
6. **`requireComputation`:** `accepted` iff at least one fact in `computationFacts` satisfies the clause:
   - its kind is in `allowed`; `requireGenesisReplay` needs `local-replay` with `replayBasis: 'genesis'`;
   - `committee-attested`: `attestedWeight <= totalWeight`, `totalWeight > 0` and `attestedWeight * d >= totalWeight * n` for `minCommitteeFraction = [n, d]` (default `[0, 1]`);
   - `validity-proven`: `ctx.trustAnchors.qualifiedProofBackends.get(backendId)` exists with equal `backendId`, `securityProfile`, `soundnessModel`, `relationId`, `verifierDigest` and `imageDigest`, and the fact passes `allowedBackends` and `allowedSoundness`;
   - `challenged`: `slashed` and `disputed` never satisfy; with `requireUncontestedChallenge` the status must be `uncontested-expired` and the window closed (`now >= challengeWindowEndsMs`, where `now` is `committedTimeMs` in the closed env and `verifierClockMs` in the local env). Without it, an open window satisfies.

   Otherwise: `rejected` (`PROOF_SOUNDNESS_INSUFFICIENT`) if `validity-proven` is allowed and some `validity-proven` fact's soundness is outside `allowedSoundness`; `pending` (`COMPUTATION_PENDING`) if there are no facts or a challenge window is open; else `rejected` (`COMPUTATION_DISALLOWED`).
7. **`requireDisclosure`:** `verifiedDisclosure.kind` must be in `allowed` (else `rejected`: `DISCLOSURE_DISALLOWED`).
8. **`requireAvailability` / `requirePortableAvailability`:** `accepted` iff some fact in `localObservations.availabilityFacts` (local env) or `portableAvailabilityFacts` (closed env) has an allowed kind; a `committee-retained` fact counts only if `retainedWeight >= requiredWeight` and its `retentionExpiresAtMs` is null or later than `now + minRetentionLeadMs` (`now` is `committedTimeMs` or `verifierClockMs`). Otherwise `pending` (`AVAILABILITY_INSUFFICIENT`).
9. **`requireFreshWithin`** (local env only; else `LOCAL_CLAUSE_FORBIDDEN`), with `f = localObservations.freshness`, every failure `pending`:
   - `f.freshnessSource === 'local-verification-only'`, `f.frontierObservedAtMs === null`, or a source outside `allowedFreshnessSources` → `FRESHNESS_UNOBSERVED` (re-stamping an old claim with the current clock proves no recency).
   - `verifierClockMs - f.frontierObservedAtMs > maxAgeMs` → `FRESHNESS_EXPIRED`.
   - `maxCutLagMs` set, both `f.observedThroughMs` and `verifiedOrdering.throughMs` non-null, and `f.observedThroughMs - verifiedOrdering.throughMs > maxCutLagMs` → `CUT_LAG_EXCEEDED`.
   - `requireReadBarrier`: `ctx.activeReadBarrier` and `f.readBarrier` exist with equal `kind` and `barrierId`, `f.readBarrier.satisfiedAtMs >= activeReadBarrier.issuedAtMs`, and if `minRequiredThroughMs` is set `verifiedOrdering.throughMs` is non-null and at least it; else `READ_BARRIER_STALE`.
10. **`requireDependenciesSatisfy`:**
    - Unless `requireAuthoritySlot === false` or `subject.domainId === 'authority'`, `bundle.requiredDependencies` must contain an `authority` slot (else `rejected`: `AUTHORITY_DEPENDENCY_OMITTED`).
    - For each slot in `bundle.requiredDependencies` with `required || includeOptional` and a relation in `relations` (if given): `dep = claim.verifiedDependencies.get(slot.slotId)` must exist with `dep.slot` equal to the whole slot (else `rejected`: `DEPENDENCY_REQUIRED_OMITTED`). Status `reconciling` records `pending` (`DEPENDENCY_RECONCILING`); `pending`, `missing` or `claim === null` records `pending` (`DEPENDENCY_MISSING`). The dependency claim's subject must have `logId === slot.expectedLogId` and `domainId === slot.expectedDomainId` (else `rejected`: `DEPENDENCY_SUBJECT_MISMATCH`). `nextDepth = target.kind === 'self' ? min(depth - 1, target.maxDepth) : depth - 1`; `nextDepth < 0` rejects with `DEPENDENCY_DEPTH_EXCEEDED`. The evaluator then applies the root policy (`self`) or `target.policy` to the dependency claim at `nextDepth`, integrity checks first.
    - Because iteration is driven by `bundle.requiredDependencies` and the `authority` slot is required, an empty `verifiedDependencies` map never passes vacuously.
11. **Combinators:** `allOf` is `accepted` iff every child is (empty `allOf` → `accepted`), `rejected` if any child is, `pending` otherwise. `anyOf` is `accepted` iff some child is, `pending` if none is and some child is `pending`, `rejected` otherwise; an empty `anyOf` rejects with `EMPTY_DISJUNCTION`. A non-accepted verdict carries every child's obligations.
12. **`pending` vs. `rejected`:** `pending` marks gaps that more evidence or time can close: insufficient stability, missing computation facts, an open challenge window, missing availability, `reconciling`/`pending`/`missing` dependencies, unobserved or stale freshness and read barriers. `rejected` marks what waiting cannot cure: integrity failures, halts, contradictions, binding mismatches, unrecognized subject fields, unsealed bindings, omitted slots, exceeded depth, disallowed lanes, fault models or computation kinds, insufficient proof soundness, and local clauses in a closed policy.

### 3.3 Built-In Ergonomic Presets (Honest Trust Classification & Sparse-Checkpoint Compatibility) (`P0.11`)

`packages/core/src/evidence.ts` (`@chronolog-ledger/core`) exports eight deeply frozen preset policies. Each is an `allOf`; `ordered` below is `requireOrdering({ allowedFaultModels: ['anchor-quorum', 'bft-qc'], minStability: 'prefix', requireClosedEnvironment: true })` and `deps` is `requireDependenciesSatisfy({ target: { kind: 'self', maxDepth: 8 } })` (an `authority` slot is required unless the subject is the `authority` domain). No preset sets `allowHalted`, so every preset rejects a halted claim (§3.2 rule 3). Every preset keeps the trust classification exact: it never counts an owner-signed checkpoint as committee-certified execution, and never forces sparse checkpoint-first page-log readers to hold `history-complete`:

| Preset | Type | Ordering | Computation (`requireComputation`) | Availability | Dependencies | Primary Use Case |
|---|---|---|---|---|---|---|
| **`POLICY_DRAFT_LOCAL`** | `AcceptancePolicy` (local) | No clause | `local-replay` or `checkpoint-trusted` | `requireAvailability`: `history-complete`, `continuation-complete` or `claim-witness-complete` | None | Instant live local UI paint and offline drafts (a pre-hydration `StaleCacheProjection` is an unverified preview, never a `VerifiedClaim`) |
| **`POLICY_COLLAB_CONVERGED`** | `AcceptancePolicy` (local) | No clause (accepts `provisional`) | `local-replay` or `checkpoint-trusted` | `requireAvailability`: `history-complete` or `continuation-complete` | `deps` | Live synced collaborative docs/boards |
| **`POLICY_SETTLED_EFFECT`** | `AcceptancePolicy` (local) | `ordered` | `local-replay`, `checkpoint-trusted` *(owner/admin checkpoint-first)* or `validity-proven` (any soundness) | `requireAvailability`: `history-complete` or **`continuation-complete`** | `deps` | Default gate for effect release on page logs once `CR-5` lands (trusting the owner/admin checkpoint matches Chronolog's checkpoint-first reads) |
| **`POLICY_FINAL_CHECKPOINT_TRUSTED`** | `AcceptancePolicy` (local) | `ordered` | `local-replay`, `checkpoint-trusted` or `validity-proven`, `allowedSoundness: ['transparent-pq-128']` | `requireAvailability`: `history-complete` or **`continuation-complete`** | `deps` | Sparse checkpoint-first readers on an anchor-final domain who trust owner/admin checkpoint folds (badge *"Final · Checkpoint Trusted"*) |
| **`POLICY_FINAL_PREFIX`** | `ClosedAcceptancePolicy` | `ordered` (narrow with `minAnchorQuorum`) | `anyOf`: `local-replay`; or `validity-proven` (`transparent-pq-128`) together with portable `claim-witness-complete` **and** `externally-retained` *(forbids `checkpoint-trusted` and `committee-attested`)* | Only in the `validity-proven` branch; the `local-replay` branch has no availability clause | `deps` | Opt-in high-stakes settlement and independent verification (Carol Option A full replay, or a Phase 5 PQ validity proof) |
| **`POLICY_COMMITTEE_ATTESTED`** | `ClosedAcceptancePolicy` | `ordered` | `committee-attested` (`minCommitteeFraction: [2n, 3n]`), `local-replay` or `validity-proven` (`transparent-pq-128`) | `requirePortableAvailability`: `claim-witness-complete` or `externally-retained` | `deps` | Light clients accepting the `bft-qc` execution QC (Carol Option B, [Spec 06](06-COMPOSITION-AND-MINIMAL-CORE.md)) |
| **`POLICY_PARANOID_REPLAY`** | `AcceptancePolicy` (local) | No clause (compose with the caller's ordering) | `local-replay` with `requireGenesisReplay: true` *(forbids `checkpoint-trusted`, `committee-attested`)* | `requireAvailability`: **`history-complete`** only | `deps` | Paranoid pages (`checkpoints: { trust: 'none' }`), forensic audits, full-history replay |
| **`POLICY_FOREIGN_EXPORT`** | `ClosedAcceptancePolicy` | `requireSubject({ requireBindingSealed: true })` + `ordered` | `local-replay` or `validity-proven` (`transparent-pq-128`, registered in `qualifiedProofBackends`) | `requirePortableAvailability`: `claim-witness-complete` or `externally-retained` | `deps` | Closed admission of `CertifiedExport`s ([Spec 06 §1.3](06-COMPOSITION-AND-MINIMAL-CORE.md)); the recognized source `logId` is checked by `verifyCertifiedExport` against `trustAnchors.recognizedLogs`, not by the preset |

> **Preserving Chronolog's Checkpoint-First Invariant Honestly:** Sparse checkpoint-first page-log readers hold `computation: 'checkpoint-trusted'` + `availability: 'continuation-complete'` (verified Chronolog checkpoint + tail). They satisfy `POLICY_DRAFT_LOCAL`, `POLICY_COLLAB_CONVERGED`, `POLICY_SETTLED_EFFECT`, and `POLICY_FINAL_CHECKPOINT_TRUSTED` in O(tail) cost without full genesis replay. They do **NOT** falsely satisfy `POLICY_FINAL_PREFIX` (independent execution) or `POLICY_PARANOID_REPLAY` (`history-complete` genesis replay).

### 3.4 Honest UI Badges, Persistence Rules & Effect Release

This section is the upstream `CR-5` design (Phase 2, Spec 00 §5.2). None of `StaleCacheProjection`, `MANDATORY_EFFECT_FLOOR` or the per-domain evidence handles exists in Chronolog or the ledger at HEAD; the presets they use do.

* **Honest UI Badges (per domain/topic):** provisional state renders at once and is never hidden behind these badges; a final badge appears when the opt-in final view (`whenFinal`, `queryFinal`, `factStatus`) reaches the data.
  * `verdict(POLICY_FINAL_PREFIX) === 'accepted'` → *"Final · Verified"* (independent replay or PQ validity proof)
  * `verdict(POLICY_FINAL_CHECKPOINT_TRUSTED) === 'accepted'` → *"Final · Checkpoint Trusted"* (never labeled *"Certified Execution"*)
  * `verdict(POLICY_COMMITTEE_ATTESTED) === 'accepted'` → *"Final · Committee Attested"*
  * `verdict(POLICY_SETTLED_EFFECT) === 'accepted'` → *"Settled"* (tooltip surfaces exact `faultModel`, final cut, and `checkpoint-trusted` vs. `local-replay`)
  * `verdict(POLICY_COLLAB_CONVERGED) === 'accepted'` → *"Synced"*
  * Unverified `StaleCacheProjection` before live hydration → *"Cached (syncing…)"*
  * `verifiedOrdering.halted || localObservations.localHalt !== null` → *"Halted: Equivocation"* (never silently downgraded to "Draft")
* **IndexedDB Persistence Rule for `createLiveView`:**
  * `POLICY_COLLAB_CONVERGED` explicitly permits `stability: 'provisional'` (for collaborative domains, whose edits show at once; their final prefix is an opt-in).
  * Therefore `createLiveView` MUST NOT claim that `POLICY_COLLAB_CONVERGED` blocks provisional persistence! Instead, durable cache persistence uses an explicit per-domain predicate:
    * **Never persist** an unverified `StaleCacheProjection`, a halted domain, a contradicted claim, or a domain with unsynced local outgoing edits (`localOutgoingPendingCount > 0`).
    * For **economic domains**: persist only when `evaluateLocalAcceptancePolicy(POLICY_SETTLED_EFFECT, claim, ctx).status === 'accepted'` (ensuring provisional unsettled economic state never overwrites the durable snapshot).
    * For **collaborative domains**: persist when `evaluateLocalAcceptancePolicy(POLICY_COLLAB_CONVERGED, claim, ctx).status === 'accepted'` AND `localOutgoingPendingCount === 0` (live synced collaborative state).
* **Mandatory Effect Safety Cannot Be Weakened:**
  * `createSessionEffects(session, { topic, policy })` / `bindLogEffects` constructs `effectivePolicy = allOf([MANDATORY_EFFECT_FLOOR, policy ?? POLICY_SETTLED_EFFECT])`, where `MANDATORY_EFFECT_FLOOR` hard-enforces: `requireSubject({ logIds: [app.logId], domainIds: [effectsDomainId], programHashes: [EFFECTS_PROGRAM_REF], requireBindingSealed: true })`, `requireOrdering({ minStability: 'prefix', requireClosedEnvironment: true, allowHalted: false })`, and non-contradicted computation.
  * A caller-provided `policy` can only **strengthen** the gate (e.g., `POLICY_FINAL_PREFIX` or `POLICY_PARANOID_REPLAY`); it can **never** weaken mandatory effect safety! `effects.release(effectId)` mints a `WeakSet`-sealed `VerifiedEffectRelease` strictly on `accepted`, mapping `pending` → `{ kind: 'pending', reason }` and `rejected` → `{ kind: 'unsupported', reason }`.

---

## 4. Integration with Chronolog's Domain Core (`CR-5`, `CR-8`)

`LogSession` and `LogApplicationSession` are the single upstream runtime. Ordering evidence comes from the domain's finality verifier; on main that is anchor finality (`decideDomain`, `AnchorBook` in `log-anchors.ts`). Every final-view API in this table is an opt-in: ordinary reads and writes use the provisional overlay and never wait. The "Today's Mechanism" column matches the vendored `@chronolog/peer-session` `0.2.1-ga20f857a` types; the right-hand column is the `CR-5` design, none of which exists upstream yet (no `evidenceForDomain`, `satisfiesDomain` or `queryFinal` options). On the ledger side, `domains.ts` has `anchorPolicyHash(policy)` and `decideAnchorFinality` (Chronolog's `AnchorBook` and `decideDomain` applied offline), but no ledger code builds `OrderingEvidence` from an anchor cut; the only `OrderingEvidence` the ledger builds is the `bft-qc` one in `verifyCertifiedExport`.

### 4.1 Exact Per-Domain / Per-Topic API Mapping (`§3.2`, `§4.2`)

| Upstream Component | Today's Mechanism | Unified `CR-5` Mapping onto `ClaimBundle` / `VerifiedClaim` |
|---|---|---|
| **Anchor finality** (`decideDomain`, `AnchorBook`, `log-anchors.ts`) | `decideDomain` returns `DomainDecisions`: each held fact `accepted`, `refused` or `undecided` (`FactDecision`) and `finalThroughMs` (null while nothing is final); the cut never moves backwards. `AnchorBook.add` returns `'equivocation'` and records an `AnchorEquivocation` (two statements of one signer at one `seq`). `LogSession.factStatus` (`provisional`, `accepted`, `final`, `refused`, `unknown`) and `refusalOf` report decisions. | Reduced `CR-5` evidence, `view.evidenceForDomain(domain)`: ordering `provisional`, `final` through the anchor cut, or `refused`. The ledger maps a final cut to `OrderingEvidence` with `faultModel = { kind: 'anchor-quorum', policyHash: anchorPolicyHash(policy), quorumWeight, totalWeight }`. A locally observed equivocation sets `localHalt` and blocks `prefix` promotion. Local effect delivery plays no part in any decision. |
| **`LogSession.queryFinal(domain, topic, input)`** (`log-session.ts`, opt-in) | Runs pending claims, queries the fold of the domain's anchor-final prefix, returns `{ kind: 'final', value, binding, cut }` or `{ kind: 'pending', reason }` (`not-folded`, `prefix-incomplete`, `topic-not-bound`, `unverified-claims`). | Gains `options?: { policy?: AcceptancePolicy, context?: Partial<LocalPolicyContext> }` (default `POLICY_SETTLED_EFFECT`) and mints a deeply frozen, branded `VerifiedClaim` bound to `(domain, topic, input, valueDigest)` from the domain's final fold, the anchor cut, checkpoint provenance (`checkpoint-trusted` + `continuation-complete` vs. `local-replay` + `history-complete`) and the authority cut; returns `{ kind: 'final', value, binding, cut, claim }` iff `accepted`. |
| **`LogApplicationSession.readView()`** (`log-application.ts`) | Returns a `LogReadView` whose `revision: LogRevision` carries one `basis.state: 'provisional' \| 'settled'` for the whole application. | **Per-domain / per-topic API ONLY** (no collapsed single `view.evidence` shortcut!): `LogReadView` exposes `view.evidenceForDomain(domainId): VerifiedClaim`, `view.evidenceForTopic(topic): VerifiedClaim`, `view.satisfiesDomain(domainId, policy, ctx?): PolicyVerdict`, and `view.satisfiesTopic(topic, policy, ctx?): PolicyVerdict`. |
| **`createLiveView()`** (`live-view.ts`) | Uses `revision.basis` for persistence (provisional state is never persisted) and `revision.digest` for dedup; paints a stored `LiveViewSnapshot` `{ revision, value, stale: true }` before the first read. | Emits unverified `StaleCacheProjection` before live boot (never branded as `VerifiedClaim`); emits per-domain/per-topic `VerifiedClaim` on live reads; re-renders whenever evidence changes even at identical `domainStateRoot`; persists via the domain-mode rule in §3.4 using a versioned bigint-safe codec. |
| **Page observations** (`PageObservations`, `log-observations.ts`) | Per connection, `PageObservationState.status` is `verified`, `behind`, `incomparable`, `pending` or `conflict`, with `evidence: 'replay' \| 'page-proof'`. | Each observed source produces a committed `DependencySlot` (`relation: 'foreign-observation'`) and `VerifiedDependency`. Full replay yields `local-replay` + `history-complete`; a `page-proof` receipt verified by a registered proof backend yields `validity-proven` + `claim-witness-complete`; `pending` and `behind` yield `status: 'pending'`; `incomparable` yields `status: 'reconciling'` (never picking a timestamp winner) → `pending` (`DEPENDENCY_RECONCILING`); `conflict` is a contradiction. |
| **`createSessionEffects(session, { topic })` / `bindLogEffects(app, config, topic)`** (`effect-release.ts`, `effects-program.ts`) | Takes no policy; releases a `VerifiedEffectRelease` only for a record in the log's final prefix (`queryFinal`) under the sealed `chronolog/effects` binding. | Enforces `allOf([MANDATORY_EFFECT_FLOOR, callerPolicy ?? POLICY_SETTLED_EFFECT])` so caller policy can never weaken mandatory safety checks (§3.4). |
| **Proof-verifier registry (`CR-8`)** (`@chronolog/verify`) | One sequence proof verifier (`createSequenceProofVerifier`, pinned by `SEQUENCE_VERIFIER_SHA256`, exported from `proofs.ts`); no registry on main yet. | Registry of `ProofBackendDescriptor`s, named in domain declarations (Spec 00 §3.1, §5.2); its first entry is the unified sequence verifier, so there is still one verifier implementation. A verifier checks a receipt against the pinned descriptor and the exact 9-tuple `ComputationBinding` and adds `validity-proven` to `computationFacts`; an unregistered or mismatched backend is refused deterministically. Until it lands, the ledger's `LedgerProofBackendRegistry` (`packages/runtime/src/proof-backend.ts`) does this: `verifyValidityProofExecution` refuses with `PROOF_BACKEND_UNKNOWN`, `PROOF_BACKEND_MISMATCH`, `PROOF_RELATION_MISMATCH`, `PROOF_RECEIPT_INVALID`, `PROOF_FUEL_INVALID` or `CORROBORATION_BINDING_MISMATCH`, and `verifyCertifiedExport` takes its result through `env.verifyValidityProof`. The CRL interpreter is pinned by digest the same way (`CRL_INTERPRETER_SHA256`, `wasm-interpreter.ts`). Substantive PQ backend qualification runs in Phase 5. |

### 4.2 Five Mandatory `createLiveView` / `log-application.ts` Cutover Invariants & Verified Tendriller Consumers (`§3.2`, `§4.2`)

Because Chronolog and Tendriller are pre-launch, `CR-5` performs a **direct clean cutover** with zero legacy `revision.basis.state` / `stabilityAt()` shims—and **explicitly deletes** any single-verdict `view.evidence` / `view.satisfies(policy)` shortcut that would collapse a mixed-domain workspace.

#### Five Mandatory Upstream Cutover Requirements

1. **Re-render on evidence change at identical `domainStateRoot`:** `createLiveView` deduplication (`live-view.ts`, today keyed on `revision.digest`) MUST key updates on `(domainStateRoot, evidenceDigest)` per subscribed domain—so promoting a domain from `checkpoint-trusted` → `local-replay`, `provisional` → `prefix`, or live → `halted` triggers a UI update even when `domainStateRoot` is unchanged (`EV-15`).
2. **Never deserialize cached snapshots into `VerifiedClaim`:** IndexedDB snapshots in `chronolog-views:<profileId>` deserialize strictly into unverified `StaleCacheProjection` values; they are never passed to `localHandle`.
3. **Preserve per-domain mixed-view isolation:** A `createLiveView` reading both a collaborative topic and an escrow topic exposes distinct `evidenceForDomain(domainId)` / `evidenceForTopic(topic)` handles and verdicts without collapsing them.
4. **Caller policies cannot weaken mandatory effect checks:** `bindLogEffects` / `createSessionEffects` unconditionally conjoins `MANDATORY_EFFECT_FLOOR` (§3.4).
5. **Versioned bigint-safe cache codec:** All `U64` cuts, weights and timestamps in persisted view metadata/snapshots MUST serialize through a versioned bigint-safe codec (strict CBOR or tagged schema), never raw `JSON.stringify`.

#### Verified Downstream Tendriller Cutover Files (6 Files — Coordinated via `pnpm dev:sync-downstream ../tendriller`)

Audited directly against `/home/werg/tendriller` (`562a2c66`):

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
   - **Monotone non-halted ordering progress:** `c₂.verifiedOrdering.halted = false`, `c₂.localObservations.localHalt = null`, same `(mode, faultModel, contractHash)`, `throughMs₁ ≤ throughMs₂`, and `stability₁ ≤ stability₂` along `provisional < membership < prefix`.
   - **Monotone dependency upgrade:** For every `slotId ∈ bundle.requiredDependencies`, either status is unchanged with $d_1 \preceq_{\text{ev}} d_2$, or status upgrades from `missing`/`pending`/`reconciling` to `verified` with a valid matching `VerifiedClaim`.
2. **Positive Monotonic Policy Fragment (`MonotonicPolicy`):** A policy $p$ belongs to `MonotonicPolicy` iff every node in $p$ is one of:
   - `allOf` / `anyOf` over `MonotonicPolicy` children;
   - `requireSubject` (invariant on fixed subject);
   - `requireComputation` (existential membership `∃ f ∈ computationFacts` satisfying the clause);
   - `requireAvailability` / `requirePortableAvailability` (existential membership `∃ a ∈ availabilityFacts` satisfying the clause);
   - `requireOrdering` with `allowHalted !== true` (upward-closed on `minStability` and the final cut);
   - `requireDisclosure` (invariant on fixed disclosure);
   - `requireDependenciesSatisfy` whose target is in `MonotonicPolicy` (or `'self'` when root is in `MonotonicPolicy`).
   - *(Note: `requireFreshWithin` is monotonic under fixed `LocalPolicyContext` when `frontierObservedAtMs₁ ≤ frontierObservedAtMs₂` and `observedThroughMs` does not regress; negation, exact-set equality, or exclusion predicates such as "allowed ONLY `committee-retained` and NOT `history-complete`" are **outside** `MonotonicPolicy` and intentionally excluded from the core AST.)*

### 5.2 Explicit Handling of Conflicting Evidence (Non-Silent Halt)

Corroboration monotonicity applies strictly to **consistent** evidence. Conflicting evidence MUST NEVER be merged via timestamp heuristics or silently dropped:

| Conflict Type | Kernel Behavior | Policy Verdict Impact |
|---|---|---|
| Equivocation (an anchor signer's forked chain seen by `AnchorBook`, a locally observed conflict, or a portable proof) | Sets `verifiedOrdering.halted = true` (`haltReason = 'equivocation'`) and/or `localHalt`. | Every policy without `allowHalted: true` (including all settlement/effect presets) returns **`rejected`** (`ORDERING_HALTED`). |
| Computation contradiction (replay/proof disagrees with claimed `ExecutionFrontier`) | Sets `contradicted = { contradictedKind, expectedExecutionFrontierHash, observedExecutionFrontierHash, reason }` (never silently overwrites). | Global pre-check returns **`rejected`** (`COMPUTATION_CONTRADICTED`) for **every** policy. |
| Corroboration binding mismatch (proof binds wrong output, execution root, config, or dependencies) | Rejects corroboration during verification (`CORROBORATION_BINDING_MISMATCH`); never enters `computationFacts`. | Rejected; cannot satisfy `requireComputation` (`EV-13`). |
| Incomparable foreign observation cuts (`SHARING.md`) | Marks dependency `status: 'reconciling'`. | `requireDependenciesSatisfy` returns **`pending`** (`DEPENDENCY_RECONCILING`), never choosing a timestamp winner. |

### 5.3 Meaningful Lean 4 Verification Obligations (Phase 2) (`P0.11`, `§4.2`, `§5`)

In alignment with [Spec 06 §4](06-COMPOSITION-AND-MINIMAL-CORE.md) (keeping **Phase 0** focused strictly on the golden conformance vectors), the Lean 4 reference model (`ChronologLedger/Evidence.lean`) is to prove the following **five non-vacuous semantic theorems** during **Phase 2** (replacing the retired vacuous reflexivity statement).

> **Status (2026-12-14): T1–T5 are not yet mechanized.** None of the five theorems below exists in `formal/lean/ChronologLedger/`; they are obligations, not results. The closest proved statement is `fork_non_redemption` (`Theorems.lean`): Lean's `verifyCertifiedExport` never redeems an export whose `core.sourceLogId` differs from the policy's pinned source log. That is the `logId` case of T3(a) at the export verifier, not for `evaluateClosedAdmissionPolicy`. Do not cite T1–T5 as proved until they appear in the Lean sources and build.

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

-- T3. Exact Subject, Domain & 9-Tuple Corroboration Binding:
--     (a) Any mismatch in expectedLogId, expectedDomainId, contractHash, programHash, or configHash
--         unconditionally returns .rejected.
--     (b) A ComputationFact whose 9-tuple ComputationBinding differs from the claim's expected binding
--         can never satisfy `requireComputation`.
theorem subject_and_corroboration_binding_sound
    (p : AcceptancePolicy) (e : VerifiedClaim) (ctx : LocalPolicyContext) :
    (SubjectMismatch e.bundle.subject ctx.expectedSubject →
      (evaluateLocalAcceptancePolicy p e ctx).status = .rejected) ∧
    (∀ clause f, f ∈ e.computationFacts →
      f.binding ≠ expectedBinding e →
      ¬ satisfiesComputationClause clause f (expectedBinding e) ctx)

-- T4. Non-Vacuous Halt & Contradiction Rejection:
--     (a) Any halted ordering (portable or local halt) is rejected by every settlement/effect preset.
--     (b) Any contradicted computation is rejected by EVERY policy (closed or local).
theorem halt_and_contradiction_rejected
    (p : AcceptancePolicy) (e : VerifiedClaim) (ctx : LocalPolicyContext) :
    ((IsSettlementOrEffectPreset p ∧ (e.verifiedOrdering.halted = true ∨ e.localObservations.localHalt.isSome)) →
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

* **Phase 0 scope ([Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)):** Only the golden conformance vectors gate Phase 0 wire-tag freeze (including checkpoint continuation parity and unrelated execution root rejection).
* **Phase 2 scope:** Every runtime target (Node.js, Chromium, Cloudflare `workerd`, and the Lean 4 policy evaluator) MUST pass all **17** policy conformance vectors below. Codes are those `evidence.ts` emits; a verdict lists every child obligation, so "plus the pending obligation" means the obligation appears alongside the rejecting one.

| Vector ID | Scenario | Expected Verdict & Key Obligation |
|---|---|---|
| **`EV-01`** | Cold page-log read booted from a verified Chronolog checkpoint + 3 tail facts (`authored-crdt` mode, `anchor-quorum`, `prefix`, an `authority` slot, `computationFacts = { checkpoint-trusted }`, `availabilityFacts = { continuation-complete }`) | `POLICY_SETTLED_EFFECT` → **`accepted`**; `POLICY_FINAL_CHECKPOINT_TRUSTED` → **`accepted`**; `POLICY_FINAL_PREFIX` → **`rejected`** (`COMPUTATION_DISALLOWED`); `POLICY_PARANOID_REPLAY` → **`rejected`** (`COMPUTATION_DISALLOWED`, plus the pending obligation `AVAILABILITY_INSUFFICIENT`) |
| **`EV-02`** | Same domain after background full genesis replay adds `local-replay` (`replayBasis: 'genesis'`) to `computationFacts` and `history-complete` to `availabilityFacts` via set union | `POLICY_FINAL_PREFIX` → **`accepted`**; `POLICY_PARANOID_REPLAY` → **`accepted`**; `POLICY_SETTLED_EFFECT` & `POLICY_FINAL_CHECKPOINT_TRUSTED` remain **`accepted`** (verifies **T2**) |
| **`EV-03`** | Equivocation observed locally or proven portably (`halted = true` or `localHalt != null`) | `POLICY_SETTLED_EFFECT`, `POLICY_FINAL_PREFIX`, `POLICY_FINAL_CHECKPOINT_TRUSTED`, `POLICY_COLLAB_CONVERGED` → **`rejected`** (`ORDERING_HALTED`, verifies **T4**) |
| **`EV-04`** | IndexedDB `StaleCacheProjection` emitted by `createLiveView` before Worker boot | Never passed to `localHandle`; `evaluateLocalAcceptancePolicy` → **`rejected`** (`CLAIM_EVIDENCE_UNVERIFIED`); UI renders unverified *"Cached (syncing…)"* preview only |
| **`EV-05`** | `validity-proven` fact whose backend reports `transparent-classical-96` (or `transparent-pq-conjectured`), evaluated against `POLICY_FINAL_PREFIX` (`transparent-pq-128`) | **`rejected`** (`PROOF_SOUNDNESS_INSUFFICIENT` among the obligations); a registry pin expecting `transparent-pq-128` refuses the receipt with `PROOF_BACKEND_MISMATCH`. No soundness inflation |
| **`EV-06`** | `validity-proven` (`transparent-pq-128`) with `availabilityFacts = ∅` and `ordering.faultModel = 'none'` | `POLICY_FOREIGN_EXPORT` → **`rejected`** (`FAULT_MODEL_MISMATCH`, plus the pending obligation `AVAILABILITY_INSUFFICIENT`): a validity proof alone confers neither finality nor availability |
| **`EV-07`** | Audit fork (`logId = forkId`, or wrong `domainId`) with `local-replay`, `history-complete`, `prefix` evaluated against `expectedSubject = { logId: originalLogId, domainId: 'escrow' }` | **`rejected`** (`UNRECOGNIZED_LOG_ID` / `UNRECOGNIZED_DOMAIN_ID`, verifies **T3**) |
| **`EV-08`** | Foreign observation dependency slot with two incomparable source cuts (`status: 'reconciling'`) | `requireDependenciesSatisfy` → **`pending`** (`DEPENDENCY_RECONCILING`, verifies **T5**) |
| **`EV-09`** | Deserialized JSON wire payload or `structuredClone`d worker message claiming `local-replay` + `history-complete` passed directly to `evaluateLocalAcceptancePolicy` (or, after `CR-5`, `createSessionEffects`) without `localHandle`; also mutating a caller-retained `Uint8Array`, or a value read from the handle, after minting | **`rejected`** (`CLAIM_EVIDENCE_UNVERIFIED`); the private snapshot and copy-on-access getters leave the verdict unchanged (§2.3) |
| **`EV-10`** | Checkpoint root contradicted by subsequent local replay (`executionFrontierHash` mismatch) | `contradicted != null`; **every** policy including `POLICY_DRAFT_LOCAL` → **`rejected`** (`COMPUTATION_CONTRADICTED`, verifies **T4**) |
| **`EV-11`** | Notary-policy domain (`anchor-quorum` with `quorumWeight = totalWeight = 1n`, `prefix`) evaluated against `POLICY_SETTLED_EFFECT` vs. a caller policy narrowed with `requireOrdering({ minAnchorQuorum: 3n })` | `POLICY_SETTLED_EFFECT` → **`accepted`**; narrowed policy → **`rejected`** (`FAULT_MODEL_MISMATCH`) |
| **`EV-12`** | Mixed-domain `LogReadView` (collaborative doc + escrow) queried via `view.satisfiesDomain('collab', POLICY_COLLAB_CONVERGED)` and `view.satisfiesDomain('escrow', POLICY_SETTLED_EFFECT)` | Exact independent per-domain verdicts with zero collapsed single `view.evidence` and zero legacy `basis`/`stabilityAt` shims; `bindLogEffects` preserves `MANDATORY_EFFECT_FLOOR` even if caller passes a weaker policy |
| **`EV-13`** | **Corroboration of wrong execution:** Valid `validity-proven` or `local-replay` proof covering the identical `inputFrontierHash` but a different `executionFrontierHash`, `claimedOutputDigest`, `configHash`, or `dependencyCommitmentsDigest` | `LedgerProofBackendRegistry.verifyValidityProofExecution` refuses (`CORROBORATION_BINDING_MISMATCH`), so `verifyCertifiedExport` adds no fact; a claim whose `computationFacts` holds such a fact is **`rejected`** by the integrity pre-check (`CORROBORATION_BINDING_MISMATCH`), or `COMPUTATION_CONTRADICTED` when a contradiction was recorded (verifies **T3**) |
| **`EV-14`** | **Omitted required dependencies:** `ClaimBundle` with mandatory `authority` or `foreign-observation` slot in `requiredDependencies`, supplied with empty or incomplete `verifiedDependencies` map (or exceeding `maxDependencyDepth`) | **`rejected`** (`DEPENDENCY_REQUIRED_OMITTED` / `AUTHORITY_DEPENDENCY_OMITTED` / `DEPENDENCY_DEPTH_EXCEEDED`); empty dependency list never passes `requireDependenciesSatisfy` (verifies **T5**) |
| **`EV-15`** | **Changed evidence at identical state root:** Domain upgrades `checkpoint-trusted` → `local-replay`, or `provisional` → `prefix`, or live → `halted` while `domainStateRoot` remains bit-identical | `createLiveView` emits a new render notification carrying the updated `VerifiedClaim` and updated `PolicyVerdict` (§4.2) |
| **`EV-16`** | **Stale proof barriers & wall-clock re-stamping:** (a) Old `ClaimBundle` re-verified at current `verifierClockMs` (`freshnessSource: 'local-verification-only'`) against `requireFreshWithin`; (b) claim carrying an older `readBarrier.barrierId` / cut than `ctx.activeReadBarrier` | (a) **`pending`** (`FRESHNESS_UNOBSERVED` — re-stamping never fabricates recency); (b) **`pending`** (`READ_BARRIER_STALE`); `requireFreshWithin` is not a `ClosedAcceptancePolicy` clause, and `evaluateClosedAdmissionPolicy` rejects any policy tree containing it before evaluation (`LOCAL_CLAUSE_FORBIDDEN`, verifies **T1**) |
| **`EV-17`** | **Checkpoint with incomplete historical possession:** Sparse checkpoint-first reader on a pruned host holding a verified Chronolog checkpoint + tail (`availabilityFacts = { continuation-complete }`, missing pre-checkpoint facts) | `POLICY_SETTLED_EFFECT` & `POLICY_FINAL_CHECKPOINT_TRUSTED` → **`accepted`** (O(tail) cold read preserved); `POLICY_PARANOID_REPLAY` → **`rejected`** (`COMPUTATION_DISALLOWED`, plus the pending obligation `AVAILABILITY_INSUFFICIENT`); `POLICY_FINAL_PREFIX` → **`rejected`** (`COMPUTATION_DISALLOWED`); a genesis replay on the pruned host has no history to replay and adds no `local-replay` fact |

**Tests at HEAD.** Only parts of four vectors are tested: `EV-05` and `EV-13` at the registry level (`conformance/phase5-proof.test.ts`, the `EV-05` `it.each` and the `EV-13` case), the local-halt case of `EV-03` for a `requireFreshWithin` policy (`ORDERING_HALTED`) and `CUT_LAG_EXCEEDED` from `requireFreshWithin` (`conformance/golden-vectors.test.ts`, end of the `GV-18` case). No test calls `evaluateClosedAdmissionPolicy` directly or evaluates a preset on a hand-built claim; `EV-01`–`EV-02`, `EV-04`, `EV-06`–`EV-12` and `EV-14`–`EV-17` have no test. `EV-04`, `EV-12` and `EV-15` need the upstream `CR-5` APIs.

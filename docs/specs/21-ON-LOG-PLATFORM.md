# 21 · Full-Stack On-Log Operating Environment

Status: Design, **not built** (2026-12-26). A first version of the workbench, the registry and the trust receipt was written that evening and taken out again: its checks compared fields that the submitter had filled in, so a made-up proof passed as well as a real one. What does exist: reproducible builds and their pins (`scripts/check-module.sh`), and two proof checkers for interfaces (`packages/ui`, Lean and `nanoda`). Receipts for any app belong in Chronolog, not here.

---

## 1. Purpose: Zero Off-Log Glue

Specs 00–19 prove the ledger kernel, contracts, review window, and provable UIs, but three practical gaps remained outside the log:

1. **Builds and proofs ran on private developer machines**, leaving releases unbound to their source tree and build derivation (Spec 18 S4 & S5).
2. **Contracts, laws, alternative UIs, Library Packs, and `/pkg/*` Wasm tools had no decentralized, forkable discovery layer**, leaving users with no uniform way to query verified artifacts against their own verification policy (Spec 19 §7).
3. **End-to-end security posture was summarized in prose**, rather than automatically derived from the content-addressed dependency graph of an artifact and its proof/comparison/attestation evidence (Spec 18 §4).

Spec 21 eliminates off-log glue. Source trees, deterministic builds, multi-checker proof runs, S4 release manifests, verified registries, multi-ledger workspaces, and auto-computed trust receipts all live as canonical CBOR objects on post-quantum Chronolog logs.

### Core Invariants

1. **Whoever relies on something brings the pins (Spec 01):** Policies—required proof checkers, allowed axioms, pinned checker binaries, and trusted Library Packs—are supplied by the verifier, never read from untrusted evidence.
2. **Fail closed on anything missing or unverified:** Missing dependencies, hash mismatches, cyclic provenance graphs, extra host-injected files, or forbidden axioms cause rejection—never silent fallback.
3. **Strictly post-quantum and Tier-1 deterministic:** ML-DSA-65, ML-KEM-768, SHA-256, and BLAKE3 only. Canonical Ledger CBOR (Spec 00 §2.3) everywhere, zero floats, whole-number `U64`/`U256` quantities.
4. **No single-kernel proof monopoly:** Any log or user policy may require independent confirmation from multiple proof checkers (e.g., both Lean's `lean-program.wasm` and `nanoda.wasm`, or Rattle bytecode proofs alongside Aeneas Rust-source proofs).

---

## 2. On-Log Workbench

The workbench replaces CI servers and local build pipelines with reproducible, content-addressed Chronolog derivations (`chronolog-drv/v2`).

### 2.1 Source Repositories on `chronolog/vfs`

Source trees for contracts, laws, Lean proofs, and JSX-in-Lean UIs reside in `chronolog/vfs` topics. Every build or proof derivation binds the exact 32-byte `sourceVfsRoot` digest of the tree it reads. Concurrent edits that invalidate an in-flight build or publication are rejected atomically via VFS `assertReads` (`basedOnReads`).

### 2.2 Deterministic `wasi-proc-v3` Build & Proof Derivations

Workbench jobs execute under Chronolog's `wasi-proc-v3` (or `wasi-cas-v1`) profile with `/mnt` mounted read-only from `sourceVfsRoot`, immutable CAS toolchains mounted at `/pkg/<name>`, ephemeral `/tmp`, and explicit `maxFuel` and `maxMemoryBytes` bounds.

Five canonical job kinds (`WorkbenchJob`) are defined:

| `job` | Purpose | Primary Inputs | Primary Output |
| :--- | :--- | :--- | :--- |
| `build-wasm` | Compile Rust/Rattle/Lean contract or UI bundle to reproducible Wasm / release artifacts | `sourceVfsRoot`, `/pkg/*` toolchain | Deterministic Wasm module or release bundle hash |
| `check-lean` | Check Lean 4 proofs (`lean-program.wasm`) against pinned libraries and axiom limits | `sourceVfsRoot`, optional `buildOutputRef` | Proof check verdict + deterministic marks |
| `check-nanoda` | Independent second-kernel check (`nanoda.wasm`) over the same Lean environment | `sourceVfsRoot`, optional `buildOutputRef` | Independent kernel verdict + marks |
| `check-rattle` | Verify Rattle bytecode proofs directly over compiled Wasm bytes (`docs/RATTLE.md`) | `sourceVfsRoot`, `buildOutputRef` (exact `.wasm`) | Bytecode proof verdict + marks |
| `prove-wasi` | Produce a post-quantum hash-based execution proof (e.g., RISC0/STARK) of a `wasi-proc-v3` run | `sourceVfsRoot`, derivation inputs | Execution proof receipt (S5) |

A `WorkbenchDerivation` canonically sorts `tools` (by `pkgPath`), `inputs` (by `name`), and `params` (by key) so that equivalent build specifications always yield the exact same `derivationId` under `chronolog-ledger/workbench-drv/v1`.

### 2.3 S4/S5 Source-to-Release Provenance Chain

End-to-end S4 ("the page I run is built from the source that its log names, by the build that it names") and S5 ("this file is what that program makes of those inputs, whoever ran it") are verified by `verifyDerivationChain`:

1. `buildJob` has `job = 'build-wasm'`, binds `sourceVfsRoot`, pins `/pkg/*` tools, declares positive resource bounds, and (when specified) matches `expectedOutputRef = buildOutputRef`.
2. `proofJob` has a proof/check job kind, binds the **same** `sourceVfsRoot`, includes `buildOutputRef` among its `inputs` (binding the proof to the built artifact), and matches `expectedOutputRef = proofOutputRef`.
3. Optional `WorkbenchOutputClaim` records confirm `exitCode = 0`, `fuelUsed <= maxFuel`, `memoryUsedBytes <= maxMemoryBytes`, and exact `derivationRef` / `outputRef` equality.
4. `ReleaseManifest` binds the same `sourceVfsRoot`, points `derivationRef` to `buildDerivationId` or `proofDerivationId`, and includes a file entry whose `sha256` equals `buildOutputRef`.

### 2.4 Live `simulate()` + `bound` Inspection

Before signing any transaction or publishing a release, the workbench runs `app.simulate(asked)` against the current authenticated state snapshot (without publishing a fact or reserving an ID; `DERIVATIONS.md`), displays the canonical Rust `crates/ledger` `review` output alongside every ask's `bound` (`maxGive`) and `RowTerms`, and submits via `app.submit({ ...asked, from: trial })` only after explicit approval—reusing verified read sets without recomputing unchanged work.

### 2.5 Paid Remote Proof-Search & Verification Jobs

Heavy proof search (Aeneas/Lean tactic synthesis, Rattle synthesis, or `prove-wasi` STARK generation) can be outsourced permissionlessly on-log:

1. A requester lays a ledger escrow row (`RowTerms` with a timeout guaranteeing `always_leave`) parameterized by `(derivationRef, expectedStatementDigest)` or a `LawsSpec` hash.
2. Any remote worker fetches `sourceVfsRoot` and `/pkg/*` tools from CAS, runs the search off-path, and submits the resulting proof artifact and `chronolog-drv/v2` claim (or `ADMIT_CLAIM` reveal).
3. Enrolled checkers or independent re-derivations verify the proof deterministically; dishonest claims are challenged and sanctioned in `$builders` (`DERIVATIONS.md`) or convicted via `ADMIT_REFUTE` (Spec 17 §6).
4. Once verified at the finality cut, the escrow row pays the worker atomically without trusting the worker with any key or authority.

---

## 3. Decentralized Verified Registries

Any log may host a `VerifiedRegistry` topic; any user or community may fork one, mirror entries, or attach independent `MultiCheckerVerdict` records without needing `publisher` rights on the originating log.

### 3.1 Registry Entry Kinds

Every `RegistryEntry` carries common provenance metadata (`name`, `version`, `publisher`, `artifactRef`, `derivationRef`, `verdicts`, `receiptId`) and one of five kind-specific payloads:

| `kind` | Indexed By | Additional Fields |
| :--- | :--- | :--- |
| `contract` | `theoremSignatures`, `lawsRef`, `artifactRef` | `lawsRef`, `theoremSignatures`, `meansRef` |
| `law` | `theoremSignatures`, `lawsSpecRef` | `lawsSpecRef`, `exitRef`, `theoremSignatures`, `checkerModuleRefs` |
| `ui` | `targetRulesRef`, `libraryPackRef`, `theoremSignatures` | `targetRulesRef`, `libraryPackRef`, `releaseManifestRef`, `theoremSignatures`, `tier` (`tier-1` \| `tier-2` \| `tier-3`) |
| `library-pack` | `artifactRef`, `dtsTableRef` | `dtsTableRef`, `elementCount`, `browserAttestations` (Chromium, Firefox, WebKit hostile-test results) |
| `tool-pkg` | `pkgPath`, `artifactRef` | `pkgPath` (`/pkg/*`), `runtime` (`wasi-proc-v3` \| `wasi-cas-v1`), `libRootRef` |

### 3.2 Log-Reducible Event Stream & Forking

Registry state is a pure fold over `RegistryLogEvent` entries:

- `publish { entry }`: adds a content-addressed `RegistryEntry` under its `registryEntryId`. Duplicate identical publishes are idempotent; conflicting mutations are rejected.
- `addVerdict { entryId, verdict }`: appends an independent `MultiCheckerVerdict` (e.g., a `nanoda` re-check or Rattle bytecode verification) to an existing entry.
- `revoke { entryId, reason }`: marks an entry revoked (filtered out by default on queries, retained for audit).

Because entries are content-addressed and queries are policy-driven (`requiredCheckers`, `allowedLeanAxioms`, `pinnedCheckers`, `requireAllThreeBrowsers`, `requireDerivation`, `rejectRefused`), forking a registry simply copies its event prefix and applies local curation or stricter checker policies.

### 3.3 S4 Release Manifests (`ReleaseManifest`)

A `ReleaseManifest` binds every file served for an app or tool release to its exact SHA-256 hash, byte length, MIME type, `derivationRef`, `sourceVfsRoot`, optional `rulesRef`, and optional `libraryPackRef`.

`verifyReleaseManifest(manifest, actualFiles, options)` enforces:

1. **Exact canonical manifest:** non-empty file list, strictly sorted unique relative paths, no leading `/`, no `..` traversal, no NUL bytes.
2. **Zero host-mutated HTML/JS:** host-supplied configuration (if any) must live in a separate non-executable `hostConfigPath` (e.g. `host-config.json`, never `.html`, `.htm`, `.js`, `.mjs`, `.cjs`, `.wasm`, `.svg`, and never colliding with a manifest path). Any byte modification to a manifest HTML/JS file fails with `HOST_MUTATED_ASSET`.
3. **No extraneous files:** any file in `actualFiles` absent from `manifest.files` (other than a valid `hostConfigPath`) fails with `EXTRANEOUS_FILE` or `EXTRANEOUS_EXECUTABLE_FILE`.
4. **Derivation linkage:** when expected `derivationRef`, `sourceVfsRoot`, `rulesRef`, or `libraryPackRef` pins are supplied, every one must match identically.

---

## 4. Multi-Ledger Composable Workspaces

Spec 19 §7 introduced `Ui.Together` (`App.together`) over one ledger, one topic, and owner actions. A **Composable Workspace** generalizes this across $k \ge 1$ sovereign ledgers and auxiliary topics:

$$\text{Workspace} = \bigl(\text{Ledger}_1 \times \dots \times \text{Ledger}_k\bigr) \times \bigl(\text{Topic}_1 \times \dots \times \text{Topic}_m\bigr) \times \text{OwnerActs}$$

### 4.1 Cross-Log Certified Reads (`shows`)

When a workspace view or contract reads state from $\text{Ledger}_B$ while acting on $\text{Ledger}_A$:

1. Chronolog verifies $\text{Ledger}_B$'s finality certificate and `StateTree` inclusion proof before delivering the shown row to the program or `view` (Spec 06).
2. Every displayed balance, row, or asset carries its full provenance tuple `(ledgerId, domain, stateRoot, finalityStatus)` so the renderer and `means` never conflate two ledgers' assets or display provisional state as final (Spec 18 S2).

### 4.2 Atomic Cosigning Under One Canonical `review`

For transactions spanning multiple contracts, signers, or ledgers:

1. **Scoped signatures (Spec 18 §6):** each signer's signature explicitly names the ask indices it speaks for and the maximum value (`bound` / `maxGive`) each ask may spend.
2. **Unified `WorkspaceReview`:** the Guard Worker and cross-origin Passkey Approval Window run each participating ledger's canonical `crates/ledger` `review` over its `IntentBody` and assemble a single structured Top-Layer confirmation sheet listing every outgoing/incoming asset tagged with its `(ledgerId, issuer, nameSource)` and every `RowTerms` / `wayOut` guarantee.
3. **Cross-ledger atomicity without a trusted coordinator:** multi-ledger swaps and settlements compose via certified-read escrow rows (`shows` + `RowTerms` deadlines) so that either both legs settle under one agreed plan or every participant retains an unconditional `always_leave` / `wayOut` exit path.
4. **Compositional laws:** every per-ledger safety and quietness theorem (`App.together_did`, `App.Quiet.together`, `Window.never_more_than_shown`, `TruthfulFinality`, `LoudDispute`) lifts to the workspace because each command retains its owning ledger's `means` and signing boundary.

---

## 5. Auto-Computed Trust Receipts & Provenance Graphs

Implementing Spec 18 §4 ("The list of what is proved"), a `TrustReceipt` is **never authored by hand**. It is computed deterministically by `composeTrustReceipt(rootArtifact, claims, policy)` from the content-addressed dependency DAG.

### 5.1 Evidence Taxonomy (`EvidenceKind`)

Every `ArtifactClaim` node in the DAG attaches one or more typed evidence items:

| `kind` | Meaning | Residual TCB Effect |
| :--- | :--- | :--- |
| `proved` | Formally checked by a pinned kernel (`lean` \| `nanoda` \| `rattle` \| `risc0`) with `checkerModuleRef`, non-empty `statementIds`, `axioms`, and `proofRef` | Adds deduplicated `checker-kernel` trust entry for `(checker, checkerModuleRef)` |
| `compared` | Differential parity suite (`suiteName`, `suiteRef`, `referenceEngine`, `casesPassed`, `parityDigest`) | Adds `differential-comparison` residual assumption |
| `attested` | Quorum, TEE, or 3-browser hostile test matrix (`authorityKind`, `threshold`, `signers`, `attestationRef`, `note`) | Adds `external-attestation` residual assumption |
| `trusted` | Explicit unproved TCB component (`component`, `reason`, `scope`) | Adds `trusted-tcb` residual assumption |

### 5.2 Fail-Closed Composition Rules

`composeTrustReceipt(rootArtifact, claims, policy)` enforces all of the following before returning a `TrustReceipt`:

1. **Completeness & integrity:** `rootArtifact` and every transitive dependency must exist in `claims`; duplicate claims with differing content fail (`CONFLICTING_CLAIM`); if `claims` is a map or `policy.verifyBytes` is supplied, every hash mismatch fails (`HASH_MISMATCH`); any node with empty `evidence` fails (`EMPTY_EVIDENCE`).
2. **Acyclicity & bounded depth:** 3-color DFS detects any cycle (`CYCLE_DETECTED`) and enforces `maxDepth` (default 32, `MAX_DEPTH_EXCEEDED`).
3. **Axiom discipline:** for every `'proved'` evidence entry with `checker` in `{'lean', 'nanoda'}`, every axiom in `axioms` MUST belong to `policy.allowedLeanAxioms` — defaulting strictly to `{propext, Classical.choice, Quot.sound}`. Any forbidden axiom (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, custom axioms) fails (`FORBIDDEN_AXIOM`). Empty `statementIds` fails (`INVALID_EVIDENCE`).
4. **Multi-checker policy enforcement:** when `policy.requiredCheckers` is non-empty (e.g. `['lean', 'nanoda']`), every subject node must carry passing `'proved'` evidence from **all** required checkers, and the required checkers must agree on the proved `statementIds` set (`MISSING_REQUIRED_CHECKER` / `CHECKER_STATEMENT_MISMATCH`). If `policy.pinnedCheckers` pins a checker's module hash, any mismatch fails (`UNPINNED_CHECKER`).
5. **Policy disallow gates:** `allowCompared: false`, `allowAttested: false`, or `allowTrusted: false` rejects any DAG containing that evidence kind (`DISALLOWED_EVIDENCE`); `requireProvedRoot: true` requires `'proved'` evidence on the root artifact.
6. **Automatic minimal residual TCB & deterministic `receiptId`:** nodes are emitted in canonical topological post-order, `residualTrust` is automatically derived, deduplicated, and canonically sorted, and `receiptId` is computed over the canonical CBOR body under `chronolog-ledger/trust-receipt/v1`.

`formatTrustSummary(receipt)` renders a concise human-readable security posture report suitable for inspection dialogs and CLI verification.

---

## 6. Canonical Schemas & Hash Preimage Registry

All types in this specification are encoded in Strict Ledger CBOR (Spec 00 §2.3) using `@chronolog-ledger/core` `codec`. No floats, no negative integers, no non-text map keys.

### 6.1 Owned Types

| Module | Canonical Types Owned |
| :--- | :--- |
| (design) `trust-receipt` | `CheckerKernel`, `ArtifactRole`, `EvidenceKind`, `ProofAttestation`, `ArtifactClaim`, `ResidualTrustItem`, `TrustReceiptBody`, `TrustReceipt`, `TrustPolicy` |
| (design) `registry` | `MultiCheckerVerdict`, `BrowserEngine`, `BrowserHostileTestAttestation`, `ReleaseFileEntry`, `ReleaseManifest`, `RegistryEntry`, `RegistryLogEvent` |
| (design) `workbench` | `WorkbenchJob`, `PinnedTool`, `DerivationInput`, `WorkbenchDerivation`, `WorkbenchOutputClaim` |

### 6.2 Hash Preimage Tags

Every digest uses `prefixedHash(tag, canonicalCborBytes)` = `SHA-256(asciiTag ‖ bytes)` (Spec 00 §2.2):

| Preimage Tag | Payload | Purpose |
| :--- | :--- | :--- |
| `chronolog-ledger/trust-receipt/v1` | `TrustReceiptBody` CBOR | Deterministic `receiptId` of a composed trust receipt |
| `chronolog-ledger/artifact-claim/v1` | `ArtifactClaim` CBOR | Digest of one provenance graph node |
| `chronolog-ledger/proof-attestation/v1` | `ProofAttestation` CBOR | Digest of a standalone checker proof attestation |
| `chronolog-ledger/trust-policy/v1` | Canonicalized `TrustPolicy` CBOR | `policyDigest` recorded inside a `TrustReceipt` |
| `chronolog-ledger/registry-entry/v1` | `RegistryEntry` CBOR | Content-addressed ID of a verified registry entry |
| `chronolog-ledger/release-manifest/v1` | `ReleaseManifest` CBOR | Content-addressed ID of an S4 release manifest |
| `chronolog-ledger/theorem-sig/v1` | UTF-8 theorem signature string | Index key for querying contracts, laws, and UIs by theorem |
| `chronolog-ledger/workbench-drv/v1` | `WorkbenchDerivation` CBOR | Deterministic ID of a `wasi-proc-v3` workbench derivation |

---

## 7. End-to-End Security Summary

| Spec 18 Sentence | How Spec 21 Closes It |
| :--- | :--- |
| **S1** (Nothing leaves but what was shown and agreed) | Composable workspace `review` + scoped signatures + Guard Worker / Passkey Approval Window |
| **S2** (Truthful balances & finality) | Cross-log `shows` with `(ledgerId, domain, stateRoot, finalityStatus)` + UI `TruthfulFinality` proofs indexed in `VerifiedRegistry` |
| **S3** (Atomic execution or loud dispute) | `simulate()` + `bound` inspection + `LoudDispute` / `HaltedOnDispute` UI laws |
| **S4** (Page built from named source by named build) | `WorkbenchDerivation` + `ReleaseManifest` + `verifyReleaseManifest` + `verifyDerivationChain` |
| **S5** (Deterministic output for pinned inputs) | `wasi-proc-v3` derivations, `WorkbenchOutputClaim`, `prove-wasi`, and `$builders` challenge/sanction |
| **List of what is proved** | `composeTrustReceipt` + `formatTrustSummary` with multi-checker (`lean` + `nanoda` / `rattle`) and strict axiom enforcement |

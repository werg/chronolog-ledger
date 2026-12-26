# 24 · Axiom-Guided Agent Programming & Provable UI Axiom Kit

Status: The axiom kit (`formal/ui/Ui/Axioms.lean`) and one interface that uses it (`formal/pay/AgentControl.lean`) are there and proved. **§3, §5 and §6 are design, not built:** the admission code for generated interfaces (`packages/ui/src/agent-ui.ts`) took a proof's verdict from whoever submitted it and was removed on 2026-12-26. `AgentControl` is proved about a state of its own, which is not the treasury of Spec 22: in it any writer may fund, cap and stop the agent. So it shows the method and does not control an agent.

Builds directly on:
- **Spec 01 (`01-COMPUTATION-AND-EVIDENCE.md`)**: relying parties bring their own pins; missing verification is refusal, never tacit acceptance.
- **Spec 17 (`17-LAWS.md`)**: contract laws (`wayOut`, `my_share_keeps`, Rattle/Aeneas proofs).
- **Spec 18 (`18-END-TO-END.md`)**: epistemic finality and equivocation dispute guarantees (`S2` truthful finality, `S3` loud dispute & outbound halt).
- **Spec 19 (`19-PROVABLE-UI.md`)**: `World`/`Rules`/`Signed`, truthful `means`, `SameEffect`, `Guard.Run`, Rattle-proved `guard.wasm`, Tendriller signed shell, and independent checking via `lean-program.wasm` and `nanoda`.

---

## 1. Why Axiom-Guided Programming & Constitutions

When an autonomous coding agent generates a bespoke UI or treasury controller on demand, human line-by-line review does not scale and prompt instructions are not enforcement. Instead, Chronolog Ledger separates **interface synthesis** from **behavioral admission**:

1. **The log owner and the user state axioms ("Constitutions")**, not UI layouts. Each axiom is a machine-checked Lean 4 proposition over `Ui.Guard.Run`, `Ui.World.means`, and `Ui.View`.
2. **Any agent (or human) may synthesize a UI**, using JSX-in-Lean (`Ui.Jsx`) over pinned library packs (`elements.json`, `radix.json`), together with proofs that the UI satisfies every required axiom.
3. **The user's device checks the proofs locally under two independent proof kernels** (`lean-program.wasm` and `nanoda`) against pinned `rulesHash`, `libraryPackHash`, `guardWasmHash`, and Lean's strict three-axiom allowlist (`propext`, `Classical.choice`, `Quot.sound`).
4. **Even if an agent writes hostile layout code**, the isolated Rattle-proved `guard.wasm` beside the key enforces `means` and one-gesture-one-command, while the checked constitution guarantees whole-history liveness, mandatory disclosure, anti-dark-pattern parity, dispute truth, and 2-run non-interference.

---

## 2. Standard Financial & UI Axiom Kits (`formal/ui/Ui/Axioms.lean`)

`Ui.Axioms` provides reusable, composable combinators over `Ui.HistoryLaw`, `Ui.Guard.Run`, `Ui.World.means`, and `Ui.View`. Every combinator and preservation theorem is verified in Lean 4 using only `[propext, Classical.choice, Quot.sound]`.

| Axiom Class | Lean Combinator (`Ui.Axioms.*` / `Finality.*`) | What It Guarantees |
|---|---|---|
| **Conjunction (Log ∧ User)** | `conjoin`, `conjoin_keeps`, `conjoinAll`, `conjoinAll_keeps` | Intersects arbitrary `HistoryLaw`s so a log's release constitution and a user's personal device constitution both hold simultaneously on every `Guard.Run`. |
| **Exit / Kill-Switch Liveness** | `alwaysReachable`, `exitLiveness`, `unconditionalExit`, `exitLiveness_of_view`, `unconditionalExit_of_view` | From every reachable `(k, m)` satisfying a state predicate (or unconditionally across **all** states and local models), an unmasked, enabled sending place for an exit or kill-switch command exists, passes `means`, and has zero `unread` items (`App.CanSend`). |
| **Mandatory Fee / Cap / Term Disclosure** | `noHiddenTerms`, `noHiddenTermsTrace`, `noHiddenTermsTrace_keeps` | Every sensitive command permitted by `means` yields a `Sentence` with `Sentence.safe = true` containing every required disclosure `Field` (fees, caps, amounts, recipients, provenance). Lifted automatically to `HistoryLaw` for **every** app over the world. |
| **Anti-Dark-Pattern Parity** | `antiDarkPatternParity`, `antiDarkPatternParity_of_unconditionalExit` | Whenever a reachable screen exposes a valid sending control for a risky/outbound command (funding, committing, swapping), the **exact same** screen also exposes a valid unmasked sending control for the paired protective/exit command. |
| **Leak-Freedom & 2-Run Non-Interference** | `quietLinksAndMedia`, `boundedLinksAndMedia`, `twoRunNonInterference`, `twoRunFullNonInterference`, `twoRunNonInterference_of_quiet` | Bounds all outbound links and CAS image fetches across every trace event, and proves relational 2-run non-interference: any two `Guard.Run` traces with aligned public observations emit identical side-channel observations (`links`, `fetches`) and public traces (`TraceEvent.public`), regardless of private state differences. |
| **Truthful Finality & Loud Dispute** | `Finality.TruthfulFinality`, `Finality.LoudDispute`, `Finality.HaltedOnDispute`, `Ui.Axioms.noDisputedOutbound` | Provisional balances disclose their exact finality cut (S2); certified equivocation disputes appear unmasked on every reachable screen (S3); outbound transfers halt while emergency exits/kill-switches stay open. |

### 2.1 Composing Log Constitutions with User Personal Constitutions

A log publishes its default `UiAxiomBundle` alongside `rules` and `means`. A user's device maintains a personal `UiAxiomBundle` (for example, always requiring an unconditional kill-switch, strict quietness, and dual-kernel verification).

`composeAxiomPolicy(logBundle, userBundle)` merges both bundles fail-closed:
- **Pin agreement:** `rulesHash` and `libraryPackHash` MUST match across both bundles; if both specify `guardWasmHash`, they MUST match (if only one pins it, the non-null pin is adopted).
- **Axiom union:** The effective constitution requires the **union** of all log axioms and all user axioms (rejecting any conflicting `id → theorem/category` mapping).
- **Foundational axiom intersection:** `allowedAxioms` is the **intersection** of `logBundle.checkerPolicy.allowedAxioms`, `userBundle.checkerPolicy.allowedAxioms`, and `STANDARD_LEAN_AXIOMS` (`propext`, `Classical.choice`, `Quot.sound`). Neither bundle may introduce a non-standard axiom (`sorryAx`, `Lean.ofReduceBool`, custom axioms).
- **Dual-kernel floor:** `requiredCheckers` always includes **both** `'lean'` and `'nanoda'`, regardless of whether one bundle asked for only one checker.
- **Strictest safety flags:** `requireSameEffect` and `requireGuardWasmPin` are combined with logical OR.

---

## 3. Just-In-Time Generative Verified UIs

End-to-end flow for rendering an agent-synthesized bespoke interface on a user's device without trusting the LLM or the generated code:

```
User Goal + Log Constitution + User Personal Constitution
  │
  ▼  1. composeAxiomPolicy(logBundle, userBundle)
Pinned Effective Policy (rulesHash, libraryPackHash, guardWasmHash, Log ∧ User Axioms, lean + nanoda)
  │
  ▼  2. Autonomous Agent Synthesis (untrusted)
JSX-in-Lean Module (`Ui.Jsx`) + Lean 4 Proofs of `SameEffect` & Merged Axioms
  │
  ▼  3. Canonical Proposal Packaging
`GenerativeUiProposal` (canonical CBOR: moduleName, rulesHash, libraryPackHash, guardWasmHash, leanExportHash, claimedAxioms)
  │
  ▼  4. Local Dual-Kernel Verification (on user's device, fail-closed)
  ├─ Kernel A: `lean-program.wasm` (`packages/ui/src/lean.ts`)
  └─ Kernel B: independent Rust `nanoda` kernel (`packages/ui/src/second.ts`)
  │
  ▼  5. evaluateGenerativeProposal(proposal, policy, verifications)
  ├─ refused → typed `ProposalRefusal[]` (never loaded, never rendered)
  └─ admitted → compile checked program in App Worker (`localVerified`)
  │
  ▼  6. Isolated Execution & Signing
Tendriller Signed Shell (`tendril verify`) + App Worker + Rattle-Proved `guard.wasm` (`ProvedGuardWasm`)
```

### 3.1 Admission Invariants (Fail-Closed)

`evaluateGenerativeProposal` MUST refuse any proposal if ANY of the following fail:
1. `proposal.rulesHash ≠ policy.rulesHash` (`rules_hash_mismatch`).
2. `proposal.libraryPackHash ≠ policy.libraryPackHash` (`library_pack_hash_mismatch`).
3. `policy.requireGuardWasmPin` or `policy.guardWasmHash ≠ null` and `proposal.guardWasmHash` is missing or mismatches (`guard_wasm_hash_mismatch`).
4. Any required axiom in `policy.axioms` is not claimed by `proposal.claimedAxioms` (`unclaimed_required_axiom`).
5. Duplicate verification reports exist for the same checker kernel (`duplicate_checker_report`).
6. Any required checker in `policy.checkerPolicy.requiredCheckers` (always both `lean` and `nanoda` when produced by `composeAxiomPolicy`) is absent (`missing_checker_verification`).
7. Any verification report has `ok === false` (`checker_failed`), verifies a different `proposalExportHash` (`export_hash_mismatch`), or verifies a different `rulesHash` (`rules_hash_mismatch`).
8. Any verification report uses ANY axiom outside `STANDARD_LEAN_AXIOMS ∩ policy.checkerPolicy.allowedAxioms` (`forbidden_axiom`).
9. `policy.checkerPolicy.requireSameEffect` is `true` and any verification report has `sameEffectProved === false` (`missing_same_effect_proof`).
10. Any required axiom in `policy.axioms` is missing from any verification report's `provedAxioms` (`missing_proved_axiom`).

---

## 4. Reference Proved Agent Control UI (`formal/pay/AgentControl.lean`)

`AgentControl` demonstrates the Axiom Kit on an **Autonomous Agent Treasury & Multi-Party Governance** interface written in Material UI JSX-in-Lean:

- **State:** `agentName`, `ownerName`, `status : AgentStatus` (`active | frozen`), `reserve`, `dailyCap`, `spentToday`, `dispute : Option String`.
- **Commands:**
  - `fundAgent (amount : Nat)` — adds runway reserve (outbound; sheet confirmation; halted during disputes or while frozen).
  - `setDailyCap (newCap : Nat)` — updates daily/epoch spend cap (outbound; sheet confirmation; halted during disputes or while frozen).
  - `pauseAgent` — freezes the agent without draining (protective; action button; permitted during disputes).
  - `killSwitch` — **unconditional** emergency halt and runway drain to owner (protective; sheet confirmation; permitted in **every** state).
- **Machine-Checked Theorems (`#print axioms` guarded to `[propext, Classical.choice, Quot.sound]`):**
  - `AgentControl.same_effect` (`rules.SameEffect`)
  - `AgentControl.no_hidden_terms` (`Ui.Axioms.noHiddenTerms`)
  - `AgentControl.halted_on_dispute` (`Finality.HaltedOnDispute`)
  - `AgentControl.keeps` (`app.KeepsHistory promise` via `Ui.Axioms.conjoin_keeps` of `quietLinksAndMedia`, `noDisputedOutbound`, and `noHiddenTermsTrace`)
  - `AgentControl.loud_dispute` (`Finality.LoudDispute`)
  - `AgentControl.kill_switch_in_view` & `AgentControl.kill_switch_always_available` (`Ui.Axioms.unconditionalExit`)
  - `AgentControl.anti_dark_pattern` (`Ui.Axioms.antiDarkPatternParity`)
  - `AgentControl.two_run_non_interference` (`Ui.Axioms.twoRunNonInterference`)
  - `AgentControl.keeps_constitution` (full conjoined Agent Control Constitution)

---

## 5. Proof-Carrying Agent Pull Requests & TCB Shrinkage Roadmap

### 5.1 Proof-Carrying Agent Pull Requests

When an agent proposes an update to a log's shared app (rather than a device-local JIT UI), it submits a **Proof-Carrying Pull Request** via the log's `releases` topic (`packages/ui/src/release.ts`, `formal/ui/Releases.lean`):
1. The agent hands in `(releaseExport, spec)` (`handIn`) along with its `GenerativeUiProposal` metadata.
2. `onlyItsWords(beforeSpec, afterSpec)` enforces that library packs, theorem statements, and closed `Ui` definitions cannot silently drift.
3. Both `lean-program.wasm` (deterministic log derivation) and `nanoda` (device-local second checker) verify the release export and every theorem in the constitution.
4. An administrator reviews the Guard-rendered `Releases` sheet (`Releases.says_which`, flagging whether `means` changed) and signs admission (`takeRelease`).

### 5.2 Roadmap for Shrinking the Remaining TCB

Today's command-meaning and history-law TCB is documented in Spec 19 §8. The following staged eliminations shrink it toward a minimal, end-to-end verified binary core:

| Stage | Current TCB Component | Target Elimination |
|---|---|---|
| **Stage 1 · Modular CAS-Linked Rattle Checker** | Standalone Rattle build verifying `guard.wasm` offline and pinning its SHA-256 (`GUARD_WASM_SHA256`) | Run a deterministic, CAS-linked Rattle proof checker directly over Wasm module bytes referenced by `cas:sha256-...`, enabling on-device and on-log verification of Rattle proofs for both the Guard and submitted fund/agent strategies without trusting any external build machine. |
| **Stage 2 · Rattle-Compiled `means`** | `translate.ts` interpreting Lean `means` in JavaScript inside the Guard Worker for `Rules` topics | Compile `means` and `Sentence.unread` to zero-import Wasm via Rattle, proving byte-level equivalence to the Lean specification and removing `translate.ts` completely from the command-meaning TCB. |
| **Stage 3 · Verified Wasm Linker** | Unverified glue linking multiple Wasm modules (`guard.wasm` + `means.wasm` + library helpers) | Replace ad-hoc linking with a formally verified linker proving that linking independently Rattle-proved modules preserves all per-module safety and memory-isolation invariants on the linked output bytes. |
| **Stage 4 · Aeneas-Verified Ledger `review`** | Differential parity tests (`review-parity`) binding Rust `crates/ledger` `review` to Lean `Review.lean` | Extract and prove `review` directly from its Rust source via Aeneas in Lean 4, closing the final semantic gap between ledger transaction review and `OnLedger.from_press_to_ledger`. |

---

## 6. Canonical Schemas (design)

All structures use canonical ledger CBOR (`@chronolog-ledger/core` `codec.record`), with strict field counts (unknown or missing fields are refused), UTF-8 text map keys, 32-byte SHA-256 digests (`codec.id`), unsigned 64-bit integer timestamps (`codec.u64`), and zero floating-point values.

### 6.1 `DualCheckerPolicy`

```text
DualCheckerPolicy = {
  version:             "v1",
  requiredCheckers:    Array<"lean" | "nanoda">,
  allowedAxioms:       Array<NonEmptyText>,      // strict subset of ["propext", "Classical.choice", "Quot.sound"]
  requireSameEffect:   Bool,
  requireGuardWasmPin: Bool,
}
```

Content digest domain: `SHA-256("chronolog-ledger/dual-checker-policy/v1" || cbor(DualCheckerPolicy))`.

### 6.2 `UiAxiomBundle`

```text
AxiomSpec = {
  id:          NonEmptyText,
  theorem:     NonEmptyText,
  category:    "liveness" | "disclosure" | "anti-dark-pattern" | "non-interference" | "finality" | "dispute" | "custom",
  description: Text,
}

UiAxiomBundle = {
  version:         "v1",
  name:            NonEmptyText,
  rulesHash:       Bytes32,
  libraryPackHash: Bytes32,
  guardWasmHash:   Bytes32 | null,
  axioms:          Array<AxiomSpec>,
  checkerPolicy:   DualCheckerPolicy,
}
```

Content digest domain: `SHA-256("chronolog-ledger/ui-axiom-bundle/v1" || cbor(UiAxiomBundle))`.

### 6.3 `GenerativeUiProposal`

```text
GenerativeUiProposal = {
  version:         "v1",
  proposalId:      NonEmptyText,
  moduleName:      NonEmptyText,
  rulesHash:       Bytes32,
  libraryPackHash: Bytes32,
  guardWasmHash:   Bytes32 | null,
  leanExportHash:  Bytes32,
  authorAgent:     NonEmptyText,
  claimedAxioms:   Array<NonEmptyText>,
  createdAtMs:     U64,
}
```

Content digest domain: `SHA-256("chronolog-ledger/generative-ui-proposal/v1" || cbor(GenerativeUiProposal))`.

### 6.4 `CheckerVerification`

```text
CheckerVerification = {
  checker:            "lean" | "nanoda",
  checkerBinaryHash:  Bytes32,
  proposalExportHash: Bytes32,
  rulesHash:          Bytes32,
  provedAxioms:       Array<NonEmptyText>,
  usedAxioms:         Array<NonEmptyText>,
  sameEffectProved:   Bool,
  ok:                 Bool,
  error:              Text | null,
}
```

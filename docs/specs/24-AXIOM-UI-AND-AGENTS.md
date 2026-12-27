# 24 · Axiom-Guided Agent Programming & Provable UI Axiom Kit

Status: built, but for §5.2. The kit is `formal/ui/Ui/Axioms.lean`, the app that uses it `formal/pay/AgentControl.lean`. An app that anybody or anything wrote is let in by its proofs alone (§3): on a log by `packages/ui/src/release.ts`, on a device by `verifyAlternativeUi`.

Builds directly on:
- **Spec 01 (`01-COMPUTATION-AND-EVIDENCE.md`)**: relying parties bring their own pins; missing verification is refusal, never tacit acceptance.
- **Spec 17 (`17-LAWS.md`)**: contract laws (`wayOut`, `my_share_keeps`, Rattle/Aeneas proofs).
- **Spec 18 (`18-END-TO-END.md`)**: epistemic finality and equivocation dispute guarantees (`S2` truthful finality, `S3` loud dispute & outbound halt).
- **Spec 19 (`19-PROVABLE-UI.md`)**: `World`/`Rules`/`Signed`, truthful `means`, `SameEffect`, `Guard.Run`, Rattle-proved `guard.wasm`, Tendriller signed shell, and the two checkers of a release (§8 there).

---

## 1. Why Axiom-Guided Programming & Constitutions

When an autonomous coding agent generates a bespoke UI or treasury controller on demand, human line-by-line review does not scale and prompt instructions are not enforcement. Instead, Chronolog Ledger separates **interface synthesis** from **behavioral admission**:

1. **The log owner and the user state axioms ("Constitutions")**, not UI layouts. Each axiom is a machine-checked Lean 4 proposition over `Ui.Guard.Run`, `Ui.World.means`, and `Ui.View`.
2. **Any agent (or human) may synthesize a UI**, using JSX-in-Lean (`Ui.Jsx`) over pinned library packs (`elements.json`, `radix.json`), together with proofs that the UI satisfies every required axiom.
3. **The user's device checks the proofs by itself**, with two kernels that share no code, against every spec that the user holds it to (§3).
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

### 2.1 A log's laws and one's own

What somebody asks of an app is a **spec** (Spec 19 §8): one theorem by its name and statement, and the pins of all that its words rest on. The log's owner makes one (`ui spec Board`), and so does whoever has a law of their own: a theorem in a module of theirs about the same app, `ui spec Board mine`.

A device holds an app to as many specs as it likes, and **every one has to pass over the same bytes**. Nothing has to be merged for that:

- **Rules, libraries and the Guard's functions are pinned in each spec.** Two specs that mean different things by one name can't both be met, so an app over other rules than the log's is refused by the log's spec, whatever the other says.
- **Both laws hold for each run of the app,** since both theorems are about it. `conjoinAll` says the same inside Lean, for whoever would rather prove one theorem.
- **No axioms but Lean's three, in any of them.** The checkers take no others, whatever a spec says.
- **`same_effect` is the owner's to prove,** and `ui spec` makes no spec without it.

## 3. Letting in an app that nobody trusts

```
What the user wants, the log's rules, the laws of both
  │  an agent writes the app in Lean, with its proofs (`Ui.Jsx`)
  ▼
Release: the export of the app and its theorems, packed (`ui release Board keeps mine`)
  │  on the device: verifyAlternativeUi({ module, release, specs })
  ├─ for each spec: `lean-program` (nanoda) compares every pin and the statement, and checks the proofs
  ├─ for each spec: `lean-second` (con-ron) checks the same proofs
  ▼
The program as the kernel read it: the same bytes for each spec, or nothing at all
  │  localVerified
  ▼
The app's own Worker, with the Guard beside the key as for every app (`guard.wasm`)
```

There is no form for an agent to fill in. Which rules, which library and which laws an app is for is in what the checkers read, so there is nothing it could say about itself that anybody would have to compare. Whatever is missing, differs or isn't proved is an error, and then no code comes out.

| Asked of an app | What holds it to that |
|---|---|
| The log's rules, and its words for each command | pins of `rules` and of all that it rests on |
| The library that the device has | pins of `Ui.` and of the element tables, where `closed` refuses any name that a spec doesn't know |
| Each law of the log and of the user | the theorem of each spec, with just that statement |
| No axiom but Lean's three | both kernels |
| The Guard | the device's own. An app brings none |

---

## 4. An app that uses the kit: `formal/pay/AgentControl.lean`

What an agent has, what it may pay, and what it spent, for whoever owns its purse. Its commands are the exact `IntentBody` bytes of `packages/kit/src/agent.ts`, held against the kit in `packages/page/src/app.test.ts` on a real ledger. `ofAgent` (`packages/page/src/app.ts`) tells it the state.

| Command | On the ledger | In a dispute |
|---|---|---|
| Put money in | `fund`. Everybody can | halted |
| Set limits: for each payment, and for each period | `amend`. The owner; the other limits stay | halted |
| Let agent go on | `setFrozen { false }`. The owner | halted |
| Pause agent | `setFrozen { true }`. The owner | open |
| Stop agent | `killSwitch`, to the owner; `setFrozen { true }` where nothing can come back | open |

Proved, on Lean's three axioms alone:

- `same_effect`: the same words are the same bytes. `no_hidden_terms`: whatever gives the agent money or room stands on a sheet with every limit that then holds.
- `halted_on_dispute`, `loud_dispute`, `loud_change`, `truthful_finality` (Spec 18 S2 and S3, Spec 12 §4).
- `always_can_stop`: on every screen the owner can stop it, also in a dispute, with an empty purse and while another command is on its way. `anti_dark_pattern`: so also on every screen that offers to give it more room.
- `keeps`, `two_run_non_interference`: nothing goes out by itself.
- `from_press_to_ledger` (`OnLedger.lean`), for any app over these rules: what leaves the owner's own balance is at most what they put in, over any history.

---

## 5. Proof-Carrying Agent Pull Requests & What Is Left to Trust

### 5.1 Proof-Carrying Agent Pull Requests

When an agent proposes an update to a log's shared app (rather than a device-local JIT UI), it submits a **Proof-Carrying Pull Request** via the log's `releases` topic (`packages/ui/src/release.ts`, `formal/ui/Releases.lean`):
1. The agent hands in `(releaseExport, spec)` (`handIn`).
2. `onlyItsWords(beforeSpec, afterSpec)` enforces that library packs, theorem statements, and closed `Ui` definitions cannot silently drift.
3. The log derives the verdict of both checkers over the release, and takes it only if both say yes.
4. An administrator reviews the Guard-rendered `Releases` sheet (`Releases.says_which`, flagging whether `means` changed) and signs admission (`takeRelease`).

### 5.2 What could still go from what is trusted (not built)

Today's command-meaning and history-law TCB is documented in Spec 19 §8. The following staged eliminations shrink it toward a minimal, end-to-end verified binary core:

| Stage | Current TCB Component | Target Elimination |
|---|---|---|
| **Stage 1 · Modular CAS-Linked Rattle Checker** | Standalone Rattle build verifying `guard.wasm` offline and pinning its SHA-256 (`GUARD_WASM_SHA256`) | Run a deterministic, CAS-linked Rattle proof checker directly over Wasm module bytes referenced by `cas:sha256-...`, enabling on-device and on-log verification of Rattle proofs for both the Guard and submitted fund/agent strategies without trusting any external build machine. |
| **Stage 2 · Rattle-Compiled `means`** | `translate.ts` interpreting Lean `means` in JavaScript inside the Guard Worker for `Rules` topics | Compile `means` and `Sentence.unread` to zero-import Wasm via Rattle, proving byte-level equivalence to the Lean specification and removing `translate.ts` completely from the command-meaning TCB. |
| **Stage 3 · Verified Wasm Linker** | Unverified glue linking multiple Wasm modules (`guard.wasm` + `means.wasm` + library helpers) | Replace ad-hoc linking with a formally verified linker proving that linking independently Rattle-proved modules preserves all per-module safety and memory-isolation invariants on the linked output bytes. |
| **Stage 4 · Aeneas-Verified Ledger `review`** | Differential parity tests (`review-parity`) binding Rust `crates/ledger` `review` to Lean `Review.lean` | Extract and prove `review` directly from its Rust source via Aeneas in Lean 4, closing the final semantic gap between ledger transaction review and `OnLedger.from_press_to_ledger`. |

---

## 6. What was planned otherwise

There were to be bundles of axioms, proposals and verdicts as records of their own (`UiAxiomBundle`, `GenerativeUiProposal`, `CheckerVerification`, `composeAxiomPolicy`). Each of their abilities is in what is there: pins and laws in a spec, the union of laws in holding an app to several, the author's claims in the export itself, a verdict in what a checker says when the device or the log runs it. A record in which somebody writes that a check passed is evidence of nothing (Spec 01), and none is left.

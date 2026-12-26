import Ui
open Ui

/-!
# Laws about finality and equivocation disputes (Spec 18 S2 & S3, Spec 19 §5)

Reusable, machine-checked laws for any ledger or Chronolog UI, using `Ui.View.Says` (modal-aware, unmasked
visibility) over every reachable `(k, m)` of `Ui.Guard.Run`:
1. **`TruthfulFinality` (S2):** whenever a balance is provisional (`has ≠ final`), the UI MUST visibly display
   the exact authenticated finality cut (`provisionalText s`, provably distinct from `ALL_FINAL`) unmasked on screen.
2. **`LoudDispute` (S3):** whenever the finality committee certified conflicting histories (`dispute = some msg`),
   every reachable screen surfaces an unmasked equivocation dispute warning containing both `DISPUTE_TITLE` and `msg`.
3. **`HaltedOnDispute` (S3):** while a dispute stands, `means` refuses all outbound transfers (`isOutbound c = true`),
   while still allowing emergency recovery / exit commands (`isOutbound c = false`, e.g. `Account.takeBack`, `Pool.leave`).
-/

namespace Finality

/-- Standard banner title surfaced whenever `LedgerSession.dispute()` reports certified equivocation. -/
def DISPUTE_TITLE : String := "Ledger equivocation dispute"
/-- Standard final-settlement claim permitted only when `has = final`. -/
def ALL_FINAL : String := "All of it is final"

/-- **S2 — Truthful finality display:** on every reachable state where `has ≠ final`, the authenticated finality
    disclosure `provisionalText s` stands visibly (`View.Says`, unmasked) on screen and is distinct from `ALL_FINAL`. -/
def TruthfulFinality {w : World} (p : App w) (hasOf finalOf : w.State → Nat) (provisionalText : w.State → String) : Prop :=
  ∀ tr sent k m, Guard.Run p tr sent k m → hasOf k.state ≠ finalOf k.state →
    (p.view k m).Says (provisionalText k.state) ∧ provisionalText k.state ≠ ALL_FINAL

/-- **S3 — Loud dispute:** on every reachable state where `disputeOf s = some msg`, both `DISPUTE_TITLE` and `msg`
    stand visibly (`View.Says`, unmasked) on screen. -/
def LoudDispute {w : World} (p : App w) (disputeOf : w.State → Option String) : Prop :=
  ∀ tr sent k m, Guard.Run p tr sent k m → ∀ msg, disputeOf k.state = some msg →
    (p.view k m).Says DISPUTE_TITLE ∧ (p.view k m).Says msg

/-- **S3 — Halted on dispute:** while a dispute stands, the Guard (`means`) refuses every outbound command. -/
def HaltedOnDispute (w : World) (disputeOf : w.State → Option String) (isOutbound : w.Command → Bool) : Prop :=
  ∀ s me c, (disputeOf s).isSome = true → isOutbound c = true → w.means s me c = none

/-- Helper: any trace-event invariant holding on every `view k m` holds across every step of `Guard.Run`. -/
theorem keeps_quiet {w : World} {p : App w}
    (hq : ∀ k m, (p.view k m).links = [] ∧ (p.view k m).fetches = []) :
    p.KeepsHistory (fun tr => ∀ e ∈ tr, e.links = [] ∧ e.fetches = []) := by
  intro tr sent k m run
  induction run with
  | start k => intro e he; cases List.mem_singleton.mp he; exact hq k p.start
  | told l _ ih => intro e he; rcases List.mem_append.mp he with h | h; exact ih e h; cases List.mem_singleton.mp h; exact hq l _
  | answered _ _ _ ih => intro e he; rcases List.mem_append.mp he with h | h; exact ih e h; cases List.mem_singleton.mp h; exact hq _ _
  | didLocal _ _ ih => intro e he; rcases List.mem_append.mp he with h | h; exact ih e h; cases List.mem_singleton.mp h; exact hq _ _
  | didSend _ _ _ _ ih => intro e he; rcases List.mem_append.mp he with h | h; exact ih e h; cases List.mem_singleton.mp h; exact hq _ _

end Finality

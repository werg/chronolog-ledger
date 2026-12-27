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
3. **`LoudChange` (Spec 12 §4):** whenever a change of the ledger's rules is decided and waits, every reachable screen
   says so without being asked, with `CHANGE_TITLE` and what changes from when. `banners` shows both; the laws about it hold for each app that has it.
4. **`HaltedOnDispute` (S3):** while a dispute stands, `means` refuses all outbound transfers (`isOutbound c = true`),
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

/-- What stands over the news that other rules are decided, or came sooner than was promised (`LedgerSession.rulesStand`, `NoticeWatch`). -/
def CHANGE_TITLE : String := "The rules of this ledger change"

/-- **Loud change:** on every reachable state where `changeOf s = some msg`, both `CHANGE_TITLE` and `msg` stand visibly on screen. -/
def LoudChange {w : World} (p : App w) (changeOf : w.State → Option String) : Prop :=
  ∀ tr sent k m, Guard.Run p tr sent k m → ∀ msg, changeOf k.state = some msg →
    (p.view k m).Says CHANGE_TITLE ∧ (p.view k m).Says msg

/-- What everybody who has something here is told whatever else is on the screen. -/
def banners {E C : Type} (dispute change : Option String) : View E C :=
  <Stack spacing={2}>
    {match dispute with
      | some msg => <Alert severity="error"><AlertTitle>{DISPUTE_TITLE}</AlertTitle>{msg}</Alert>
      | none => .nothing}
    {match change with
      | some msg => <Alert severity="warning"><AlertTitle>{CHANGE_TITLE}</AlertTitle>{msg}</Alert>
      | none => .nothing}
  </Stack>

section
variable {E C : Type} (d c : Option String)
@[ui] theorem banners_links : (banners d c : View E C).links = [] := by unfold banners; cases d <;> cases c <;> simp [ui]
@[ui] theorem banners_fetches : (banners d c : View E C).fetches = [] := by unfold banners; cases d <;> cases c <;> simp [ui]
@[ui] theorem banners_hasModal : (banners d c : View E C).hasModal = false := by unfold banners; cases d <;> cases c <;> rfl
@[ui] theorem banners_did {words : List String} {out : Outcome E C} : (banners d c).Did words out ↔ False := by unfold banners; cases d <;> cases c <;> simp [ui]
theorem banners_dispute (msg : String) : (banners (some msg) c : View E C).Says DISPUTE_TITLE ∧ (banners (some msg) c : View E C).Says msg := by
  unfold banners; cases c <;> simp [ui, View.hasModal]
theorem banners_change (msg : String) : (banners d (some msg) : View E C).Says CHANGE_TITLE ∧ (banners d (some msg) : View E C).Says msg := by
  unfold banners; cases d <;> simp [ui, View.hasModal]
end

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

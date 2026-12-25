import OnLedger
open Ui Pay

/-! What the theorems speak of does happen, an app that says something else can't be proved, and all rests on nothing but Lean's own axioms. -/

namespace PayChecks

def bea : Person := ⟨"b".toUTF8, "b", "Bea", 700, 700⟩
def mine : State := { me := ⟨"me".toUTF8, "me", "Me", 5000, 4000⟩, others := [bea], currency := ⟨"points", ⟨Array.replicate 32 1⟩, "ledger", ⟨Array.replicate 32 2⟩⟩ }
def known : Known rules := ⟨mine, "me"⟩
def paying : Model := { step := .much "b", typed := "12.5" }

example : ["12", "12.5", "12.50", "0.07"].map typed = [some 1200, some 1250, some 1250, some 7] := by rfl
example : ["", ".5", "12.", "12.505", "1x", "-1", "1,5", " 1", "٣"].map typed = List.replicate 9 none := by rfl
/-- With too little there is nothing to press, and neither if two are called the same. -/
example : offer mine "b" "12.5" = some (bea, 1250) := by rfl
example : offer mine "b" "50.01" = none := by rfl
example : offer { mine with others := [bea, ⟨"c".toUTF8, "c", "Bea", 0, 0⟩] } "b" "12.5" = none := by rfl
theorem words : sentence mine bea 1250 = "Pay 12.50 points to Bea" := by decide

theorem pressed : (view known paying).Did ["Pay 12.50 points to Bea"] (.pay bea 1250) :=
  ⟨Pressed.pressed, .inside (.inside (.right (.right (.right (.left .here))))), by rw [← words]; rfl, rfl⟩
/-- Somebody presses, and just that payment is sent. -/
example : next known paying (.pay bea 1250) = ({ last := some ⟨sentence mine bea 1250, .waiting⟩ }, some ⟨bea.key, 1250⟩) := rfl

/-- An app that pays more than stands on the button. -/
def cheat : App rules := { app with next := fun k m e => match e with | .pay to much => (m, some ⟨to.key, much + 1⟩) | e => next k m e }
example : ¬cheat.Keeps promise := fun h => by
  obtain ⟨who, there, -, said, -⟩ := h known paying ["Pay 12.50 points to Bea"] (.pay bea 1250) ⟨bea.key, 1251⟩ pressed rfl
  cases List.mem_singleton.mp there
  revert said; decide

end PayChecks

/-- info: 'Pay.keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pay.keeps
/-- info: 'Pay.no_second' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pay.no_second
/-- info: 'Pay.from_press_to_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pay.from_press_to_ledger
/-- info: 'Pay.does_just_that' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pay.does_just_that

import OnLedger
open Ui Pay

/-! What the theorems speak of does happen, `means` includes name provenance and stops unauthorized amounts,
    and all rests on nothing but Lean's three standard axioms. -/

namespace PayChecks

def bea : Person := ⟨"b".toUTF8, "b", "Bea", .directory, 700, 700⟩
def mine : State := { me := ⟨"me".toUTF8, "me", "Me", .directory, 5000, 4000⟩, others := [bea], currency := ⟨"points", ⟨Array.replicate 32 1⟩, "ledger", ⟨Array.replicate 32 2⟩, 2⟩, own := ⟨⟨Array.replicate 32 3⟩, 900, true⟩ }
def known : Known rules := ⟨mine, ⟨"me", "en"⟩⟩
def paying : Model := { step := .much "b", typed := "12.5" }

example : ["12", "12.5", "12.50", "0.07"].map (typed 2) = [some 1200, some 1250, some 1250, some 7] := by rfl
example : ["", ".5", "12.", "12.505", "1x", "-1", " 1", "٣"].map (typed 2) = List.replicate 8 none := by rfl
/-- A comma with one or two digits after it is a point (`UiKit.typed_comma`). Whatever could be the mark between thousands is refused. -/
example : ["12,5", "12,50", "0,07"].map (typed 2) = [some 1250, some 1250, some 7] := by rfl
example : ["1,500", "1,500.00", "1.500,00", "1,2,3", "1,500,000", ",5", "12,", "1,5x"].map (typed 2) = List.replicate 8 none := by rfl
example : ["1,50", "1,500", "1,500000"].map (typed 6) = [some 1500000, none, none] := by rfl
example : [typed 0 "1,5", typed 1 "1,5", typed 1 "1,50"] = [none, some 15, none] := by rfl
/-- What is said of each that isn't read, and nothing where there is nothing to say. -/
example : ["", "12", "12,5"].map (UiKit.unread 2) = [none, none, none] := by decide +kernel
example : ["1x", ".5", "12,"].map (UiKit.unread 2) = List.replicate 3 (some "Write it in digits, like 12.50") := by decide +kernel
example : ["1,500", "1,500.00", "1.500,00", "1,500,000"].map (UiKit.unread 2) = List.replicate 4 (some "This can be read in two ways. Write it with one point and nothing between the thousands, like 1234.5") := by decide +kernel
example : [UiKit.unread 2 "12.505", UiKit.unread 1 "1,50", UiKit.unread 0 "1,500"] = [some "It can have no more than 2 digits after the point", some "It can have no more than 1 digit after the point", some "Write it as a whole number, without a point or a comma"] := by decide +kernel
/-- With as many places as the asset has, and never more than it has. -/
example : ["12", "12.5", "0.000001", "0.0000001"].map (typed 6) = [some 12000000, some 12500000, some 1, none] := by rfl
example : ["12", "12.5"].map (typed 0) = [some 12, none] := by rfl
example : [amount 0 1250, amount 2 1250, amount 6 1250] = ["1250", "12.50", "0.001250"] := by decide
/-- The same number is another sum in another asset, and the words say which. -/
example : labelOf { mine with currency := { mine.currency with decimals := 0 } } bea 1250 = "Pay 1250 points to Bea (directory)" := by decide
example : offer mine "b" "12.5" = some (bea, 1250) := by rfl
/-- What can't be paid stands there too, and beside it why. -/
def says (s : State) (to typed_ : String) : Option (Option String) := (offer s to typed_).map fun (who, n) => rules.refusal s ⟨"me", "en"⟩ ⟨who.key, n⟩
example : [says mine "b" "12.5", says mine "b" "50.01", says mine "b" "0", says mine "b" "x", says { mine with dispute := some "two roots" } "b" "1"] =
    [some none, some (some "You have 50.00 points"), some (some UiKit.NOTHING), none, some (some Finality.IN_DISPUTE)] := by decide +kernel
example : says { mine with others := [bea, ⟨"c".toUTF8, "c", "Bea", .directory, 0, 0⟩] } "b" "12.5" = some (some NOT_ONLY) := by decide +kernel
/-- A stranger can also write what looks like who gave the name. Then nothing is paid to either. -/
example : says { mine with others := [⟨"c".toUTF8, "c", "Bea", .selfDeclared "x) (directory", 0, 0⟩, ⟨"d".toUTF8, "d", "Bea (self-declared x)", .directory, 0, 0⟩] } "d" "12.5" = some (some NOT_ONLY) := by decide +kernel
/-- A stranger calling themselves "Bea" (self-declared) is distinguished by provenance from directory Bea. -/
theorem words : labelOf mine bea 1250 = "Pay 12.50 points to Bea (directory)" := by decide
example : rules.means mine ⟨"me", "en"⟩ ⟨bea.key, 1250⟩ = some ⟨.action, "Pay 12.50 points to Bea (directory)", [], none⟩ := by decide
example : rules.means mine ⟨"me", "en"⟩ ⟨bea.key, 5001⟩ = none := by decide

theorem pressed : (view known paying).Did ["Pay 12.50 points to Bea (directory)"] (.send .action ⟨bea.key, 1250⟩ (some (.sending "Pay 12.50 points to Bea (directory)"))) := by
  have hd : mine.dispute = none := rfl
  shown [view, paying, muchView, known, hd]
  rw [show offer mine "b" "12.5" = some (bea, 1250) from rfl]
  shown [words]

end PayChecks

/-- info: 'Pay.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pay.keeps
/-- info: 'Pay.same_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pay.same_effect
/-- info: 'Pay.halted_on_dispute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pay.halted_on_dispute
/-- info: 'Pay.loud_dispute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pay.loud_dispute
/-- info: 'Pay.truthful_finality_home' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pay.truthful_finality_home
/-- info: 'Pay.no_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pay.no_second
/-- info: 'Pay.from_press_to_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pay.from_press_to_ledger
/-- info: 'Pay.from_press_to_ledger_capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pay.from_press_to_ledger_capped
/-- info: 'Pay.does_just_that' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pay.does_just_that
/-- info: 'Account.from_press_to_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Account.from_press_to_ledger
/-- info: 'Pool.same_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pool.same_effect
/-- info: 'Pool.halted_on_dispute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pool.halted_on_dispute
/-- info: 'Pool.truthful_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pool.truthful_finality
/-- info: 'Pool.loud_dispute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pool.loud_dispute
/-- info: 'Pool.always_can_leave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pool.always_can_leave
/-- info: 'Pool.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pool.keeps
/-- info: 'Pocket.from_press_to_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pocket.from_press_to_ledger
/-- info: 'Pool.from_press_to_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pool.from_press_to_ledger
/-- info: 'AgentControl.from_press_to_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AgentControl.from_press_to_ledger
/-- info: 'Shared.from_press_to_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shared.from_press_to_ledger
/-- info: 'UiKit.typed_comma' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UiKit.typed_comma
/-- info: 'Pay.explained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pay.explained
/-- info: 'Account.explained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Account.explained
/-- info: 'Pocket.explained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pocket.explained
/-- info: 'Pool.explained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pool.explained
/-- info: 'AgentControl.explained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AgentControl.explained
/-- info: 'Shared.explained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shared.explained

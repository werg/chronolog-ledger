import ChronologLedger.Claims
import Checks.Applies
/-! What `Claims.lean` asks for can be had: a book that counts, a claim that is true and one that isn't, under hashes that never clash. -/
namespace Checks.Claims
open ChronologLedger.Claims

/-- Hashes that say all that went into them. -/
inductive Said | at_ (n : Nat) | leaf (input after : Said) (clock : Nat) (keys : Option Said) | node (a b : Said)
def says : Hashing Said := ⟨fun l => .leaf l.input l.after l.clock l.keys, .node⟩
theorem never_clash : ¬Clash says
  | .leaf ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ apart same => by simp only [says, Said.leaf.injEq] at same; exact apart (by simp [same])
  | .node _ _ _ _ apart same => by simp only [says, Said.node.injEq] at same; exact apart same

/-- Each input counts one further. -/
inductive Counts : Said → Unit → Nat → Said → Prop | one (n ms : Nat) : Counts (.at_ n) () ms (.at_ (n + 1))
theorem counted {r r' : Said} {ms ms' : Nat} (so : Comes Counts r ms r' ms') : ∀ n, r = .at_ n → ∃ k, r' = .at_ (n + k) := by
  intro n e
  induction so with
  | here => exact ⟨0, e⟩
  | step _ _ _ takes ih => obtain ⟨k, e'⟩ := ih; cases takes with | one m _ => cases e'; exact ⟨k + 1, rfl⟩

def first : Leaf Said := ⟨.at_ 90, .at_ 6, 10, none⟩
def second : Leaf Said := ⟨.at_ 91, .at_ 7, 12, none⟩
def two : Said := .node (says.leaf first) (says.leaf second)
def true_ : Claim Said := ⟨.at_ 5, 8, .at_ 7, 20, 2, two⟩
/-- Who posts it says that the book counted back. -/
def lie : Claim Said := { true_ with to := .at_ 2 }

theorem firstThere : InTree says two 2 0 first [says.leaf second] := ⟨by decide, by decide, by decide, rfl⟩
theorem secondThere : InTree says two 2 1 second [says.leaf first] := ⟨by decide, by decide, by decide, rfl⟩
theorem allShown : ∀ i, i < true_.count → Shown (Input := Unit) says Counts true_ i
  | 0, _ => ⟨first, _, _, _, (), firstThere, .first, by decide, by decide, fun last => absurd last (by decide), .one 5 10⟩
  | 1, _ => ⟨second, _, _, _, (), secondThere, .next first _ firstThere, by decide, by decide, fun _ => rfl, .one 6 12⟩
  | n + 2, lt => absurd lt (by simp [true_])
theorem neverBack : ¬∃ ms, ms ≤ lie.throughMs ∧ Comes Counts lie.from_ lie.fromMs lie.to ms := fun ⟨_, _, so⟩ => by
  obtain ⟨k, e⟩ := counted so 5 rfl
  simp only [lie, Said.at_.injEq] at e; omega

applies true_end by true_end (h := says) (Takes := Counts) (c := true_) (fun none_ => absurd none_ (by decide)) allShown
applies false_claim by false_claim (h := says) (Takes := Counts) (c := lie) (fun none_ => absurd none_ (by decide)) neverBack
/-- And here it is for certain: nobody can show one of the two steps. -/
example : ∃ i, i < 2 ∧ ¬Shown says Counts lie i := (false_claim (fun none_ => absurd none_ (by decide)) neverBack).resolve_right never_clash

end Checks.Claims

import Checks.Applies

/-! # The laws of gives and wants, applied

Ada has ten apples and wants 15 ku for three of them; Ben has 22 ku and wants the apples. Both sign, or are asked. -/

open Lean
open Strike
namespace Checks.Deals

/-- Ada's apples, Ben's ku, and ku of thing 7's. People and things: 1 Ada, 2 Ben, 7 a thing. Assets: 0 ku, 1 apples. -/
def shop : Strike.State := [⟨1, 1, 10⟩, ⟨2, 0, 22⟩, ⟨7, 0, 30⟩]
def buys : List Give := [⟨0, 2, 3, false⟩, ⟨1, 1, 15, false⟩]
def asked : List Place := [1, 2]
def wants : List (Place × Asset × Nat) := [(1, 0, 15), (2, 1, 3)]
def sold_ : Strike.State := (moves shop buys).getD []
abbrev Fair (s : Strike.State) (said : List Place) (gs : List Give) (s' : Strike.State) : Prop := okB s said wants gs = some s'
theorem Fair.ok {s said gs s'} (h : Fair s said gs s') : ∃ w, Ok s said w gs s' := okB_is_ok h

applies nothing_is_made by fun h : moves shop buys = some sold_ => nothing_is_made h 0
applies nobody_loses by fun (h : Fair shop asked buys sold_) => h.ok.imp fun _ k => nobody_loses k 1 0
applies everybody_is_paid by fun (h : Fair shop asked buys sold_) => h.ok.imp fun _ k => everybody_is_paid k 1 0
/-- The same shop with more in Ben's purse and Ada's crate. -/
def richer : Strike.State := [⟨1, 1, 12⟩, ⟨2, 0, 40⟩, ⟨7, 0, 30⟩]
applies more_never_stops by fun (g : Grown shop richer) (h : Fair shop asked buys sold_) => h.ok.imp fun _ k => more_never_stops g k
applies only_by_its_word by fun (h : Fair shop asked buys sold_) (l : shop[2]? = some ⟨7, 0, 30⟩) (n : (7 : Place) ∉ asked) => h.ok.elim fun _ k => only_by_its_word k l n
applies counted_lies_there by fun (h : Fair shop asked buys sold_) (n : (7 : Place) ∉ asked) (l : shop[2]? = some ⟨7, 0, 30⟩) =>
  h.ok.elim fun _ k => counted_lies_there (p := 7) (.step (.none shop) n k) l rfl
applies no_order by fun h : Fair shop asked buys sold_ => h.ok.imp fun _ k => no_order buys.reverse_perm.symm k

/-! **What was somebody's already pays for nothing.** Thing 7 holds 30 that are Ben's. Given back to him as owed, they are no price of his for anything;
given as a payment, they are. -/
def ownMoney : Strike.State := [⟨2, 2, 3⟩, ⟨7, 0, 30⟩]
def takesPictures (owed : Bool) : List Give := [⟨0, 3, 3, false⟩, ⟨1, 2, 30, owed⟩]
#guard (okB ownMoney [2, 7] [(2, 0, 30)] (takesPictures true)).isNone
#guard (okB ownMoney [2, 7] [(2, 0, 30)] (takesPictures false)).isSome
-- Nothing is given that isn't there, and nothing that its owner didn't say
#guard (okB shop asked [] [⟨0, 2, 11, false⟩]).isNone
#guard (okB shop asked [] [⟨2, 1, 1, false⟩]).isNone

end Checks.Deals

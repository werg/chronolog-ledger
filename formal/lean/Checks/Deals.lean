import Checks.Applies

/-! # The laws of rows, applied

Ada sells apples at 5 a piece. Ben takes three through a thing that both let act (7), and pays. -/

open Lean
open Rows
namespace Checks.Deals

def apples : Row := { owner := 1, what := 1, n := 10, by_ := some 7, pay := 0, least := 5, per := 1, until_ := 30 }
def purse : Row := plain 2 0 22
def pledged : Row := { apples with owner := 3, until_ := 20, bound := true }
def shop : Rows.State := [apples, { purse with by_ := some 7, per := 22, until_ := 30 }, pledged]
def buys : List Take := [⟨7, 0, 3, 2, none, false⟩, ⟨7, 1, 15, 1, none, false⟩]
def asked : List Rows.Place := [2, 7]
def nobodyWants : Rows.Place → Rows.Asset → Option Cond → Nat := fun _ _ _ => 0
def sold_ : Rows.State := (moves 1 shop buys).getD []

/-- Everything that is due, looked at for the owners of the rows taken from. -/
abbrev Fair (today : Nat) (s : Rows.State) (said : List Rows.Place) (ts : List Take) (s' : Rows.State) : Prop := okB today s said [] ts = some s'
theorem Fair.ok {today s said ts s'} (h : Fair today s said ts s') : ∃ w, Ok today s said w ts s' := okB_is_ok h
instance (f : Take → Bool) (ts : List Take) : Decidable (∀ t ∈ ts, f t = true) := inferInstance

applies nothing_is_made by fun h : moves 1 shop buys = some sold_ => nothing_is_made h 0
applies nobody_loses by fun (h : Fair 1 shop asked buys sold_) => h.ok.imp fun _ k => nobody_loses k 1 1 [none, some apples.toCond] (by decide)
applies everybody_is_paid by fun (h : Fair 1 shop asked buys sold_) => h.ok.imp fun _ k => everybody_is_paid k 1 1 [none, some apples.toCond] (by decide)
/-- The same shop with more in Ben's purse and Ada's crate. -/
def richer : Rows.State := [{ apples with n := 12 }, { purse with by_ := some 7, per := 22, until_ := 30, n := 40 }, pledged]
applies more_never_stops by fun (g : Grown shop richer) (h : Fair 1 shop asked buys sold_) => h.ok.imp fun _ k => more_never_stops g k
applies each_row_is_paid by each_row_is_paid (today := 1) (ts := buys) (p := 1) (a := 0) (c := none) shop 0 0 apples
applies always_leave by always_leave (today := 1) (s := shop) (i := 0) (r := apples)
applies always_leave by always_leave (today := 25) (s := shop) (i := 2) (r := pledged)
/-- Ben gives one of his away, and nobody else was asked. -/
def gives : List Take := [⟨2, 1, 1, 9, none, false⟩]
def given_ : Rows.State := (moves 1 shop gives).getD []
applies untouched by fun (h : Fair 1 shop [2] gives given_) (r : shop[2]? = some pledged) (n : pledged.owner ∉ [2]) (o : pledged.until_ ≤ 1 ∨ (pledged.by_ ≠ none ∧ ∀ w ∈ [2], pledged.by_ ≠ some w)) =>
  h.ok.elim fun _ k => untouched k r n o
applies only_owner_binds by fun h : Fair 1 shop asked buys sold_ => h.ok.imp fun _ k => only_owner_binds k
applies no_order by fun h : Fair 1 shop asked buys sold_ => h.ok.imp fun _ k => no_order buys.reverse_perm.symm k
applies never_both by never_both (today := 25) (r := pledged) (who := 3) (t := ⟨7, 2, 1, 2, none, false⟩)
applies price_covers by price_covers (r := apples) 3
applies lanes_are_rows by lanes_are_rows apples 3 4

end Checks.Deals

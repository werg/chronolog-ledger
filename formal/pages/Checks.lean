import OnLedger
import Cheat
open Page Money

/-! What the theorems speak of does happen, and they rest on nothing but Lean's own axioms. -/

def bea : Person := ⟨"b", "b".toUTF8, "Bea", 700, 700⟩
def points : Currency := ⟨"points", ⟨Array.replicate 32 1⟩, "ledger", ⟨Array.replicate 32 2⟩⟩
def mine : Ledger := { me := ⟨"me", "me".toUTF8, "Me", 5000, 4000⟩, others := [bea], currency := points }
def sending (m : Model) (r : Pay) : page.Now := ⟨m, money.sending mine r, some (.pay "b" "12.5", r)⟩

/-- Somebody goes to the payment, types 12.5 and presses: that payment is sent, once. -/
def paying : page.Now := ⟨(⟨.much "b", "12.5"⟩ : Model), mine, none⟩
theorem pays (once : ChronologLedger.Digest32) : ∃ made, Device.Run page (page.begins mine) [(paying, ⟨bea, 1250⟩)] made (sending ⟨.much "b", "12.5"⟩ ⟨bea, 1250⟩) := by
  have one := Device.Run.start (p := page) mine
  have two := one.done (e := .goes (Happens.go .whom)) once (.pressed (tag := .button) (attrs := [.class_ "go"]) (inside := .text "Pay someone")
    (.left (.inside (.right (.right (.right (.left (.here _))))))))
  have three := two.done (e := .goes (Happens.go (.much "b"))) once (.pressed (tag := .button) (attrs := [.class_ "go"]) (inside := .text "Choose")
    (.inside (.right (.left (.left (.inside (.right (.left (.here _)))))))))
  have field : (Page.Now.doc (p := page) ⟨(⟨.much "b", ""⟩ : Model), mine, none⟩).Has (.el .input [.value ""] (.input fun s => .goes (Happens.type s)) .nothing) :=
    .inside (.right (.right (.left (.inside (.right (.here _))))))
  have four := three.done once (.typed "12.5" field)
  refine ⟨_, four.done (e := .sends (⟨.pay "b" "12.5", ⟨bea, 1250⟩⟩ : money.Sends)) once
    (.pressed (tag := .button) (attrs := [.class_ "send"]) (inside := .text (words mine ⟨bea, 1250⟩)) (.inside (.right (.right (.right (.left ?_))))))⟩
  exact .here _
/-- With too little there is no such button, and neither if two are called the same. -/
example : comesTo mine (.pay "b" "50.01") = none := by rfl
example : comesTo { mine with others := [bea, { bea with id := "c", key := "c".toUTF8 }] } (.pay "b" "12.5") = none := by rfl
example : words mine ⟨bea, 1250⟩ = "Pay 12.50 points to Bea" := by decide

example : ["12", "12.5", "12.50", "0.07"].map typed = [some 1200, some 1250, some 1250, some 7] := by rfl
example : ["", ".5", "12.", "12.505", "1x", "-1", "1,5", " 1", "٣"].map typed = List.replicate 9 none := by rfl

#print axioms Money.from_press_to_ledger
#print axioms Money.does_just_that
#print axioms Page.apart
#print axioms Page.no_second

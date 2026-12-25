import Page
open Page

/-! # Somebody's money: what a page can show of it, and what it can offer -/

namespace Money

/-- An amount in words, with two places after the point. -/
def amount (n : Nat) : String := (n / 100).repr ++ "." ++ (n / 10 % 10).repr ++ (n % 10).repr

def digit? (c : UInt8) : Option Nat := if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48) else none
/-- Reads an amount that somebody typed: `12`, `12.5` or `12.50`. Nothing else is one. 46 is the point. -/
def whole : List UInt8 → Nat → Option Nat
  | [], n => some (n * 100)
  | [46, a], n => (digit? a).map fun a => n * 100 + a * 10
  | [46, a, b], n => (digit? a).bind fun a => (digit? b).map fun b => n * 100 + a * 10 + b
  | c :: cs, n => (digit? c).bind fun d => whole cs (n * 10 + d)
/-- By its bytes, since the proofs that a text's characters need are 17 MB for whoever checks a page. -/
def typed (s : String) : Option Nat := match s.toByteArray.data.toList with
  | [] | 46 :: _ => none
  | cs => whole cs 0

structure Person where
  id : String
  /-- Who that is on the ledger. -/
  key : ByteArray
  name : String
  has : Nat
  /-- What of it is final. -/
  final : Nat

structure Ledger where
  me : Person
  others : List Person
  currency : String

structure Pay where
  to : Person
  much : Nat

def Ledger.find (l : Ledger) (id : String) : Option Person := l.others.find? (·.id = id)

inductive Fact | mine | mineFinal | nameOf (id : String) | has (id : String)
inductive Act | pay (to : String) (typed : String)

def shows (l : Ledger) : Fact → String
  | .mine => amount l.me.has ++ " " ++ l.currency
  | .mineFinal => if l.me.has = l.me.final then "All of it is final" else amount l.me.final ++ " " ++ l.currency ++ " of it is final so far"
  | .nameOf id => ((l.find id).map (·.name)).getD "Nobody"
  | .has id => amount (((l.find id).map (·.has)).getD 0) ++ " " ++ l.currency

def comesTo (l : Ledger) : Act → Option Pay
  | .pay to t => match l.find to, typed t with
    | some who, some n => if 0 < n ∧ n ≤ l.me.has then some ⟨who, n⟩ else none
    | _, _ => none

def words (l : Ledger) (p : Pay) : String := "Pay " ++ amount p.much ++ " " ++ l.currency ++ " to " ++ p.to.name

def money : World where
  State := Ledger
  Fact := Fact
  Among := Unit
  Key := String
  Act := Act
  Request := Pay
  shows := shows
  members l _ := l.others.map (·.id)
  comesTo := comesTo
  words := words

/-- Only what there is enough for can be offered, to somebody there is. -/
theorem can_be_done {l : Ledger} {a : Act} {r : Pay} (h : comesTo l a = some r) : r.to ∈ l.others ∧ 0 < r.much ∧ r.much ≤ l.me.has := by
  cases a with | pay to t =>
  simp only [comesTo] at h
  split at h
  · rename_i who _
    split at h
    · rename_i ok; cases h; exact ⟨List.mem_of_find?_eq_some who, ok⟩
    · cases h
  · cases h

/-- **No page offers a payment that there isn't enough for**, or one of nothing. -/
theorem enough (p : Page money) (m : p.Model) (l : Ledger) {x : String} {r : Pay} (h : (p.screen m l).Has (.send x r)) :
    x = words l r ∧ r.to ∈ l.others ∧ 0 < r.much ∧ r.much ≤ l.me.has := by
  obtain ⟨is, _, e⟩ := sends_what_it_says (w := money) l h
  exact ⟨is, can_be_done e⟩

-- ---- One page. Nothing of it is proved, and nothing has to be

inductive Stage | home | whom | much (to : String)
structure Model where
  step : Stage
  typed : String
inductive Happens | go (s : Stage) | type (s : String)

def bars : Art := .el "svg" [("viewBox", "0 0 60 24"), ("width", "60"), ("height", "24")]
  (.both (.el "rect" [("x", "2"), ("y", "12"), ("width", "12"), ("height", "10"), ("fill", "#6b8")] .nothing)
  (.both (.el "rect" [("x", "22"), ("y", "6"), ("width", "12"), ("height", "16"), ("fill", "#4a7")] .nothing)
    (.el "rect" [("x", "42"), ("y", "2"), ("width", "12"), ("height", "20"), ("fill", "#286")] .nothing)))

def page : Page money where
  Model := Model
  Happens := Happens
  start := ⟨.home, ""⟩
  next m
    | .go s => { m with step := s, typed := "" }
    | .type s => { m with typed := s }
  view m := match m.step with
    | .home => .all [
        .box .card (.all [.box .row (.all [.art 60 24 bars, .text .quiet "Your balance"]), .fact .title .mine, .fact .quiet .mineFinal, .go "Pay someone" (.go .whom)]),
        .box .card (.all [.text .strong "Everyone", .box .table (.each () fun k => .box .line (.all [.fact .plain (.nameOf k), .fact .plain (.has k)]))])]
    | .whom => .box .card (.all [.text .title "Whom do you want to pay?",
        .each () fun k => .box .row (.all [.fact .plain (.nameOf k), .go "Choose" (.go (.much k))]), .go "Back" (.go .home)])
    | .much to => .box .card (.all [.text .title "How much?", .fact .quiet .mine, .field "Amount" m.typed .type, .act (.pay to m.typed) "Enter an amount that you have", .go "Back" (.go .home)])

-- ---- What this page's author may prove besides, if they want to

/-- **What is paid is what stands in the field.** Whatever somebody types while they pay, the field shows just that, and if there is a button that sends, it pays
    that amount to the person chosen. -/
theorem paid_as_typed (l : Ledger) (to before s : String) :
    let m := page.next ⟨.much to, before⟩ (.type s)
    (page.screen m l).Has (.field "Amount" s .type) ∧ ∀ x r, (page.screen m l).Has (.send x r) → l.find to = some r.to ∧ typed s = some r.much := by
  refine ⟨.inside (.right (.right (.left (.here _)))), fun x r h => ?_⟩
  cases h with | inside h =>
  cases h with
  | left h => cases h
  | right h => cases h with
    | left h => cases h
    | right h => cases h with
      | left h => cases h
      | right h => cases h with
        | right h => cases h with
          | left h => cases h
          | right h => cases h
        | left h =>
          obtain ⟨-, a, e⟩ := sends_what_it_says (w := money) l (v := .act (.pay to s) "Enter an amount that you have") h
          simp only [draw, money, comesTo] at h
          split at h
          · rename_i q is
            cases h
            split at is
            · rename_i who t
              split at is
              · cases is; exact ⟨who, t⟩
              · cases is
            · cases is
          · cases h

end Money

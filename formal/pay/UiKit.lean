import Ui
open Ui

/-!
# Shared UI formatting, parsing, and proof kit for proved ledger apps (`formal/pay`)

Eliminates duplicated decimal formatting/parsing, string-injectivity proofs, `safeLines_*` proofs,
and `View.each` modal/quiet induction boilerplate across apps. An amount is always written and read with the decimals that
its asset was defined with. There is no default: an app that isn't told them can't say an amount.
-/

namespace UiKit

/-- `d` zero-padded decimal digits of `n % 10^d`. -/
def fracDigits : Nat → Nat → String
  | 0, _ => ""
  | d + 1, n => fracDigits d (n / 10) ++ (n % 10).repr

/-- Format an integer amount `n` with `decimals` places after the decimal point. -/
def amount (decimals n : Nat) : String :=
  if decimals = 0 then n.repr
  else (n / 10 ^ decimals).repr ++ "." ++ fracDigits decimals (n % 10 ^ decimals)

def digit? (c : UInt8) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48) else none

/-- Parse fractional digits after `.`, scaling to `rem` remaining places. -/
def fracParse : Nat → List UInt8 → Nat → Option Nat
  | _, [], acc => some acc
  | 0, _ :: _, _ => none
  | rem + 1, c :: cs, acc =>
      (digit? c).bind fun d => fracParse rem cs (acc + d * 10 ^ rem)

/-- Parse whole digits before an optional `.` (ASCII 46) for `decimals` fractional places. A comma (ASCII 44) is a decimal comma only with
    one or two digits after it: with three, half the world reads it as the mark between thousands. -/
def wholeParse (decimals : Nat) : List UInt8 → Nat → Option Nat
  | [], acc => some (acc * 10 ^ decimals)
  | 46 :: cs, acc =>
      if decimals = 0 || cs.isEmpty then none
      else fracParse decimals cs (acc * 10 ^ decimals)
  | 44 :: cs, acc =>
      if decimals = 0 || cs.isEmpty || cs.length > 2 then none
      else fracParse decimals cs (acc * 10 ^ decimals)
  | c :: cs, acc => (digit? c).bind fun d => wholeParse decimals cs (acc * 10 + d)

/-- Parse a user-typed non-negative decimal string with up to `decimals` fractional places. -/
def typed (decimals : Nat) (s : String) : Option Nat :=
  match s.toByteArray.data.toList with
  | [] | 46 :: _ | 44 :: _ => none
  | cs => wholeParse decimals cs 0

theorem fracParse_digits : ∀ {rem : Nat} {cs : List UInt8} {acc n : Nat}, fracParse rem cs acc = some n → cs.length ≤ rem ∧ ∀ c ∈ cs, (digit? c).isSome = true
  | _, [], _, _, _ => by simp
  | 0, _ :: _, _, _, h => by simp [fracParse] at h
  | rem + 1, c :: cs, _, _, h => by
      simp only [fracParse, Option.bind_eq_some_iff] at h
      obtain ⟨d, is, h⟩ := h
      have ⟨short, all⟩ := fracParse_digits h
      refine ⟨Nat.succ_le_succ short, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [is]
      · exact all x hx

theorem wholeParse_comma {decimals : Nat} {cs : List UInt8} : ∀ {ws : List UInt8} {acc n : Nat}, wholeParse decimals (ws ++ 44 :: cs) acc = some n →
    wholeParse decimals (ws ++ 46 :: cs) acc = some n ∧ (1 ≤ cs.length ∧ cs.length ≤ 2 ∧ cs.length ≤ decimals) ∧ ∀ c ∈ ws ++ cs, (digit? c).isSome = true
  | [], acc, n, h => by
      simp only [List.nil_append, wholeParse] at h ⊢
      split at h
      · cases h
      · rename_i ok
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff, not_or, gt_iff_lt, Nat.not_lt] at ok
        have ⟨short, all⟩ := fracParse_digits h
        refine ⟨by simpa [ok.1.1, ok.1.2] using h, ⟨List.length_pos_iff.mpr ok.1.2, ok.2, short⟩, all⟩
  | w :: ws, acc, n, h => by
      have inside : ∀ {rem acc n}, fracParse rem (ws ++ 44 :: cs) acc ≠ some n := fun h =>
        absurd ((fracParse_digits h).2 44 (by simp)) (by decide)
      by_cases dot : w = 46
      · subst dot
        rw [List.cons_append, wholeParse] at h
        split at h
        · cases h
        · exact absurd h inside
      by_cases comma : w = 44
      · subst comma
        rw [List.cons_append, wholeParse] at h
        split at h
        · cases h
        · exact absurd h inside
      have step : ∀ rest, wholeParse decimals (w :: rest) acc = (digit? w).bind fun d => wholeParse decimals rest (acc * 10 + d) := fun rest => by
        rw [wholeParse]
        · exact dot
        · exact comma
      rw [List.cons_append, step, Option.bind_eq_some_iff] at h
      obtain ⟨d, is, h⟩ := h
      have ⟨same, short, all⟩ := wholeParse_comma h
      refine ⟨by rw [List.cons_append, step, is]; exact same, short, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [is]
      · exact all x hx

/-- **A comma is never taken for what it may not be:** an amount with one in it is read only where one or two digits stand after it, no more than the
    asset has places, and nothing else but digits before it. It is then the same as with a point. -/
theorem typed_comma {decimals n : Nat} {whole rest : String} (h : typed decimals (whole ++ "," ++ rest) = some n) :
    typed decimals (whole ++ "." ++ rest) = some n ∧ (1 ≤ rest.utf8ByteSize ∧ rest.utf8ByteSize ≤ 2 ∧ rest.utf8ByteSize ≤ decimals) ∧
      ∀ c ∈ (whole ++ rest).toByteArray.data.toList, (digit? c).isSome = true := by
  have bytes : ∀ mid : String, (whole ++ mid ++ rest).toByteArray.data.toList = whole.toByteArray.data.toList ++ (mid.toByteArray.data.toList ++ rest.toByteArray.data.toList) := fun mid => by
    simp [String.toByteArray_append, ByteArray.data_append]
  have size : rest.utf8ByteSize = rest.toByteArray.data.toList.length := rfl
  have both : (whole ++ rest).toByteArray.data.toList = whole.toByteArray.data.toList ++ rest.toByteArray.data.toList := by simp [String.toByteArray_append, ByteArray.data_append]
  have comma : ",".toByteArray.data.toList = [44] := by decide
  have dot : ".".toByteArray.data.toList = [46] := by decide
  unfold typed at h ⊢
  rw [bytes, comma] at h
  rw [bytes, dot, size, both]
  generalize whole.toByteArray.data.toList = ws at h ⊢
  generalize rest.toByteArray.data.toList = cs at h ⊢
  simp only [List.singleton_append] at h ⊢
  split at h
  · cases h
  · cases h
  · cases h
  · rename_i _ noDot noComma
    have all := wholeParse_comma h
    cases ws with
    | nil => exact absurd rfl (noComma cs)
    | cons w ws =>
      refine ⟨?_, all.2⟩
      split
      · rename_i e; cases e
      · rename_i e; cases e; exact absurd rfl (noDot _)
      · rename_i e; cases e; exact absurd rfl (noComma _)
      · exact all.1

/-- What somebody is told whose typing can't be read as an amount. Nothing as long as they typed nothing. -/
def unread (decimals : Nat) (s : String) : Option String :=
  if s = "" || (typed decimals s).isSome then none
  else
    let mark := fun c : Char => c == '.' || c == ','
    let marks := s.toList.filter mark
    let after := (s.toList.reverse.takeWhile (!mark ·)).length
    let like := if decimals = 0 then "12" else if decimals = 1 then "12.5" else "12.50"
    some (if s.toList.any (fun c => !(c.isDigit || mark c)) || (marks.length = 1 && (after = 0 || after + 1 = s.length)) then "Write it in digits, like " ++ like
      else if decimals = 0 then "Write it as a whole number, without a point or a comma"
      else if 1 < marks.length || (marks = [','] && 2 < after) then "This can be read in two ways. Write it with one point and nothing between the thousands, like 1234.5"
      else "It can have no more than " ++ decimals.repr ++ (if decimals = 1 then " digit" else " digits") ++ " after the point")
/-- **Nobody is left to guess:** what was typed is read, or something is said of it. -/
theorem unread_said {decimals : Nat} {s : String} (some_ : s ≠ "") : (typed decimals s).isSome = true ∨ (unread decimals s).isSome = true := by
  unfold unread
  cases typed decimals s <;> simp [some_]

/-- A field for an amount, which says so if what stands in it can't be read. `hint`: what is said otherwise. -/
def amountField {E C : Type} (decimals : Nat) (label value : String) (tell : String → E) (hint : String := "") (focus : Bool := false) : View E C :=
  <TextField fullWidth autoFocus={focus} label={label} value={value} onChange={tell} inputMode={if decimals = 0 then "numeric" else "decimal"} error={(unread decimals value).isSome} helperText={(unread decimals value).getD hint}/>
section
variable {E C : Type} (decimals : Nat) (label value : String) (tell : String → E) (hint : String) (focus : Bool)
@[ui, simp] theorem amountField_links : (amountField decimals label value tell hint focus : View E C).links = [] := by simp [amountField, ui]
@[ui, simp] theorem amountField_fetches : (amountField decimals label value tell hint focus : View E C).fetches = [] := by simp [amountField, ui]
@[ui, simp] theorem amountField_hasModal : (amountField decimals label value tell hint focus : View E C).hasModal = false := rfl
end

-- ---- Injectivity and prefix-splitting theorems for ANY `decimals`

private theorem digit_one : ∀ d : Nat, d < 10 → d.repr.toList.length = 1 := by decide

theorem fracDigits_length : ∀ (d n : Nat), (fracDigits d n).toList.length = d
  | 0, _ => rfl
  | d + 1, n => by
      simp only [fracDigits, String.toList_append, List.length_append, fracDigits_length d,
        digit_one _ (Nat.mod_lt _ (by decide))]

theorem fracDigits_inj : ∀ (d a b : Nat), fracDigits d a = fracDigits d b → a % 10 ^ d = b % 10 ^ d
  | 0, _, _, _ => by simp [Nat.mod_one]
  | d + 1, a, b, h => by
      have hl := congrArg String.toList h
      simp only [fracDigits, String.toList_append] at hl
      obtain ⟨hpre, hlast⟩ := List.append_inj' hl (by
        rw [digit_one _ (Nat.mod_lt _ (by decide)), digit_one _ (Nat.mod_lt _ (by decide))])
      have ih := fracDigits_inj d (a / 10) (b / 10) (String.toList_injective hpre)
      have hmod := Nat.repr_injective (String.toList_injective hlast)
      have pow : 10 ^ (d + 1) = 10 ^ d * 10 := Nat.pow_succ 10 d
      have mod_step : ∀ x : Nat, x % (10 ^ d * 10) = (x / 10 % 10 ^ d) * 10 + x % 10 := fun x => by
        have h1 := Nat.div_add_mod x (10 ^ d * 10)
        have h2 := Nat.div_add_mod x 10
        have h3 := Nat.div_add_mod (x / 10) (10 ^ d)
        have h4 : x / 10 / 10 ^ d = x / (10 ^ d * 10) := by
          rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
        have h5 : (10 ^ d * 10) * (x / (10 ^ d * 10)) = 10 * (10 ^ d * (x / 10 / 10 ^ d)) := by
          rw [h4, Nat.mul_comm (10 ^ d) 10, Nat.mul_assoc]
        omega
      rw [pow, mod_step a, mod_step b, ih, hmod]

/-- Two formatted amounts with the same `decimals` are equal iff the underlying `Nat` amounts are equal. -/
theorem amount_inj {decimals a b : Nat} (h : amount decimals a = amount decimals b) : a = b := by
  unfold amount at h
  split at h
  · exact Nat.repr_injective h
  · have hl := congrArg String.toList h
    simp only [String.toList_append] at hl
    obtain ⟨hpre, hfrac⟩ := List.append_inj' hl (by rw [fracDigits_length, fracDigits_length])
    obtain ⟨hwhole, _⟩ := List.append_inj' hpre rfl
    have hw := Nat.repr_injective (String.toList_injective hwhole)
    have hf := fracDigits_inj decimals (a % 10 ^ decimals) (b % 10 ^ decimals) (String.toList_injective hfrac)
    rw [Nat.mod_mod, Nat.mod_mod] at hf
    rw [← Nat.div_add_mod a (10 ^ decimals), ← Nat.div_add_mod b (10 ^ decimals), hw, hf]

private theorem digits_no_space (n : Nat) : ' ' ∉ n.repr.toList := fun h => by
  rw [Nat.toList_repr] at h
  exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) h) (by decide)

theorem fracDigits_no_space : ∀ (d n : Nat), ' ' ∉ (fracDigits d n).toList
  | 0, _ => by simp [fracDigits]
  | d + 1, n => by
      simp only [fracDigits, String.toList_append, List.mem_append, not_or]
      exact ⟨fracDigits_no_space d _, digits_no_space _⟩

theorem amount_no_space {decimals n : Nat} : ' ' ∉ (amount decimals n).toList := by
  unfold amount
  split
  · exact digits_no_space _
  · simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨⟨digits_no_space _, by decide⟩, fracDigits_no_space _ _⟩

/-- A text up to its first space, and what comes after that. -/
theorem cut : ∀ {xs ys r t : List Char}, ' ' ∉ xs → ' ' ∉ ys → xs ++ ' ' :: r = ys ++ ' ' :: t → xs = ys ∧ r = t
  | [], [], _, _, _, _, h => by simpa using h
  | [], y :: _, _, _, _, hy, h => by simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; exact absurd (h.1 ▸ List.mem_cons_self) hy
  | x :: _, [], _, _, hx, _, h => by simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; exact absurd (h.1 ▸ List.mem_cons_self) hx
  | x :: xs, y :: ys, _, _, hx, hy, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      have ⟨e, r⟩ := cut (fun i => hx (List.mem_cons_of_mem _ i)) (fun i => hy (List.mem_cons_of_mem _ i)) h.2
      exact ⟨by rw [h.1, e], r⟩

theorem amount_then {decimals a b : Nat} {s t : String}
    (h : amount decimals a ++ " " ++ s = amount decimals b ++ " " ++ t) : a = b ∧ s = t := by
  have h := congrArg String.toList h
  simp only [String.toList_append, List.append_assoc] at h
  have ⟨e, r⟩ : (amount decimals a).toList = (amount decimals b).toList ∧ s.toList = t.toList :=
    cut amount_no_space amount_no_space (by simpa using h)
  exact ⟨amount_inj (String.toList_injective e), String.toList_injective r⟩

/-- What stands after an amount is the same even where the two are written with other decimals. -/
theorem amount_ends {d e a b : Nat} {s t : String} (h : amount d a ++ " " ++ s = amount e b ++ " " ++ t) : s = t := by
  have h := congrArg String.toList h
  simp only [String.toList_append, List.append_assoc] at h
  exact String.toList_injective (cut amount_no_space amount_no_space (by simpa using h)).2

theorem after {p s t : String} (h : p ++ s = p ++ t) : s = t := by
  have h := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at h
  exact String.toList_injective (List.append_cancel_left h)

-- ---- Reusable `safeText` / `safeLines` proof combinators

def safeOrDefault (s fallback : String) : String :=
  if safeText s then s else fallback
/-- An amount of something, called by its name, or by "units" where that can't be read. -/
def unitMoney (decimals : Nat) (unit : String) (n : Nat) : String := amount decimals n ++ " " ++ safeOrDefault unit "units"

theorem safeChar_of_digit {c : Char} (h : c.isDigit = true) : safeChar c = true := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have hlo : 48 ≤ c.toNat := h.1
  have hhi : c.toNat ≤ 57 := h.2
  simp only [safeChar, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not]
  omega

theorem safe_of_forall_safeChar {lines : Bool} {s : String}
    (h : ∀ c ∈ s.toList, safeChar c = true) : safe lines s = true := by
  unfold safe
  rw [List.all_eq_true]
  intro p hp
  have hmem : p.1 ∈ s.toList := (List.of_mem_zip hp).1
  simp [safeAfter, h p.1 hmem]

theorem safe_repr {lines : Bool} (n : Nat) : safe lines n.repr = true := by
  refine safe_of_forall_safeChar fun c hc => ?_
  rw [Nat.toList_repr] at hc
  exact safeChar_of_digit (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)

theorem safeLines_of_safeText {s : String} (h : safeText s = true) : safeLines s = true := by
  unfold safeText safe at h
  unfold safeLines safe
  rw [List.all_eq_true] at h ⊢
  intro p hp
  have hp' := h p hp
  simp only [safeAfter, Bool.false_and, Bool.or_false, Bool.or_eq_true] at hp'
  simp only [safeAfter, Bool.true_and, Bool.or_eq_true]
  rcases hp' with h1 | h2
  · exact Or.inl (Or.inl h1)
  · exact Or.inr h2

theorem safeText_safeOrDefault (s fallback : String) (hf : safeText fallback = true) :
    safeText (safeOrDefault s fallback) = true := by
  unfold safeOrDefault
  split
  · assumption
  · exact hf

private theorem zip_all (f : Char × Char → Bool) : ∀ (a b : List Char) (p : Char),
    ((a ++ b).zip (p :: (a ++ b))).all f = ((a.zip (p :: a)).all f && (b.zip ((a.getLast?.getD p) :: b)).all f)
  | [], b, p => by simp
  | c :: a, b, p => by
      have ih := zip_all f a b c
      simp only [List.cons_append, List.zip_cons_cons, List.all_cons, ih, Bool.and_assoc]
      cases a <;> simp [List.getLast?_cons]

theorem safe_append {lines : Bool} {a b : String} (ha : safe lines a = true) (hb : safe lines b = true) : safe lines (a ++ b) = true := by
  unfold safe at *
  rw [String.toList_append, zip_all, ha, Bool.true_and]
  revert hb
  cases b.toList with
  | nil => simp
  | cons c b =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
      refine fun ⟨h, r⟩ => ⟨?_, r⟩
      simp only [safeAfter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact absurd h.1.2 (by decide)

/-- What can stand in a line can stand in any text. -/
theorem safe_any {lines : Bool} {s : String} (h : safeText s = true) : safe lines s = true := by
  cases lines with
  | false => exact h
  | true => exact safeLines_of_safeText h

theorem safe_fracDigits {lines : Bool} : ∀ (d n : Nat), safe lines (fracDigits d n) = true
  | 0, _ => safe_any (by simp only [fracDigits, safeText, safeLit])
  | d + 1, n => safe_append (safe_fracDigits d _) (safe_repr _)

theorem safe_amount {lines : Bool} (decimals n : Nat) : safe lines (amount decimals n) = true := by
  unfold amount
  split
  · exact safe_repr _
  · exact safe_append (safe_append (safe_repr _) (safe_any (by simp only [safeText, safeLit]))) (safe_fracDigits _ _)

theorem safe_orDefault {lines : Bool} (s fallback : String) (hf : safeText fallback = true) : safe lines (safeOrDefault s fallback) = true :=
  safe_any (safeText_safeOrDefault s fallback hf)
theorem safe_unitMoney {lines : Bool} (decimals : Nat) (unit : String) (n : Nat) : safe lines (unitMoney decimals unit n) = true :=
  safe_append (safe_append (safe_amount _ n) (safe_any (by simp only [safeText, safeLit]))) (safe_orDefault _ _ (by simp only [safeText, safeLit]))

-- ---- Why a command can't be sent (`World.why`)

/-- It can stand beside a button just as it is. A class, so that an app's reasons are found to be so one by one (`plain_reasons`). -/
class Plain (t : String) : Prop where
  safe : safeText t = true
  some_ : t ≠ ""
/-- **Whatever is refused has a reason beside it,** in every state and for everybody. -/
def Explained (w : World) : Prop := ∀ s me c, w.means s me c = none → ∃ t, w.refusal s me c = some t
theorem explained {w : World} {f : w.State → Reader → w.Command → String} (is : w.why = fun s me c => some (f s me c)) (plain : ∀ s me c, Plain (f s me c)) : Explained w :=
  fun s me c refused => ⟨f s me c, by simp [World.refusal, refused, is, (plain s me c).safe, (plain s me c).some_]⟩
theorem Plain.then_ {a b : String} (ha : Plain a) (hb : safeText b = true) : Plain (a ++ b) :=
  ⟨safe_append ha.safe hb, fun h => ha.some_ (String.append_eq_empty_iff.mp h).1⟩
/-- Texts that are written out in an app. -/
macro "plain" : tactic => `(tactic| exact ⟨by simp only [safeText, safeLit], by decide⟩)

/-- Each of them is a reason that is known to be so, or is written out. -/
macro "plain_reasons" : tactic => `(tactic| (repeat' split) <;> first | infer_instance | plain)

/-- What somebody is told who would give more than there is. -/
def youHave (decimals : Nat) (unit : String) (has : Nat) : String := "You have " ++ unitMoney decimals unit has
instance youHave_plain (decimals : Nat) (unit : String) (has : Nat) : Plain (youHave decimals unit has) := Plain.then_ (by plain) (safe_unitMoney _ _ _)
/-- What they are told who would give nothing. -/
def NOTHING : String := "Enter more than nothing"
instance nothing_plain : Plain NOTHING := by unfold NOTHING; plain
/-- And of what something has that isn't theirs alone. -/
def itHas (decimals : Nat) (unit : String) (has : Nat) : String := "It has " ++ unitMoney decimals unit has
instance itHas_plain (decimals : Nat) (unit : String) (has : Nat) : Plain (itHas decimals unit has) := Plain.then_ (by plain) (safe_unitMoney _ _ _)
/-- What they are told who would have something to do with what is gone. -/
def GONE : String := "It is there no more"
instance gone_plain : Plain GONE := by unfold GONE; plain
/-- What they are told whose amount no program could count. -/
def TOO_MUCH : String := "That is more than anybody can have"
instance tooMuch_plain : Plain TOO_MUCH := by unfold TOO_MUCH; plain
/-- What they are told who would have it last no time. -/
def A_DAY : String := "It has to last for a day at least"
instance aDay_plain : Plain A_DAY := by unfold A_DAY; plain
/-- What they are told where the name of somebody or of a currency can't be shown. -/
def UNREADABLE : String := "There are signs in a name here that nobody can see"
instance unreadable_plain : Plain UNREADABLE := by unfold UNREADABLE; plain

-- ---- Reusable `View.each` modal/quiet lemmas (replaces per-app manual inductions)

theorem hasModal_each_false {α E C : Type} (xs : List α) (key : α → String) (f : α → View E C)
    (hf : ∀ x ∈ xs, (f x).hasModal = false) : (View.each xs key f).hasModal = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx := hf x List.mem_cons_self
      have hxs := ih fun y hy => hf y (List.mem_cons_of_mem _ hy)
      simpa [View.each, View.all, View.hasModal, hx] using hxs

theorem links_each_nil {α E C : Type} (xs : List α) (key : α → String) (f : α → View E C)
    (hf : ∀ x ∈ xs, (f x).links = []) : (View.each xs key f).links = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx := hf x List.mem_cons_self
      have hxs := ih fun y hy => hf y (List.mem_cons_of_mem _ hy)
      simpa [View.each, View.all, View.links, hx] using hxs

theorem fetches_each_nil {α E C : Type} (xs : List α) (key : α → String) (f : α → View E C)
    (hf : ∀ x ∈ xs, (f x).fetches = []) : (View.each xs key f).fetches = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx := hf x List.mem_cons_self
      have hxs := ih fun y hy => hf y (List.mem_cons_of_mem _ hy)
      simpa [View.each, View.all, View.fetches, hx] using hxs

/-- A part of the screen that covers nothing and fetches nothing. -/
def Inert {E C : Type} (v : View E C) : Prop := v.links = [] ∧ v.fetches = [] ∧ v.hasModal = false
theorem each_inert {α E C : Type} (key : α → String) (f : α → View E C) (h : ∀ x, Inert (f x)) (xs : List α) : Inert (View.each xs key f) :=
  ⟨links_each_nil xs key f fun x _ => (h x).1, fetches_each_nil xs key f fun x _ => (h x).2.1, hasModal_each_false xs key f fun x _ => (h x).2.2⟩

end UiKit

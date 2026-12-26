import ChronologLedger.Accounts
import ChronologLedger.RowSums

/-!
# Nothing is made and nothing is lost

All there is of an asset lies in accounts and in rows that were laid. A transition changes that sum by what it makes and what it
destroys, to the unit (`deal_books`). `Rows.nothing_is_made` says the same of the rows of one deal; here it is said of what the
ledger writes into its tables afterwards.
-/

namespace ChronologLedger

open Rows (takenFrom sum_add sum_zero)

/-- What all accounts hold of the assets `P`, and what lies in rows. -/
def inAccounts (a : Accounts) (P : Rows.Asset → Bool) : Nat := (a.map fun r => if P (assetOf r.1.2) then r.2 else 0).sum
def inRows (l : LaidRows) (P : Rows.Asset → Bool) : Nat := (l.map fun r => if P r.2.what then r.2.n else 0).sum

theorem sum_congr {f g : α → Nat} {l : List α} (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum :=
  congrArg List.sum (List.map_congr_left h)

theorem nodup_eraseDups [BEq α] [LawfulBEq α] : ∀ l : List α, l.eraseDups.Nodup
  | [] => by simp
  | x :: l => by
    rw [List.eraseDups_cons, List.nodup_cons, List.mem_eraseDups]
    exact ⟨by simp, nodup_eraseDups _⟩
termination_by l => l.length
decreasing_by simp only [List.length_cons]; exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-! ## Accounts -/

theorem look_filter {κ α : Type} [DecidableEq κ] (t : List (κ × α)) (k j : κ) :
    look (t.filter (·.1 ≠ k)) j = if k = j then none else look t j := by
  by_cases h : k = j
  · subst h
    simp only [look, ↓reduceIte, Option.map_eq_none_iff, List.find?_eq_none, List.mem_filter]
    rintro x ⟨_, hx⟩
    simpa using hx
  · simp only [look, ite_eq_right h]
    congr 1
    rw [List.find?_filter]
    refine find_congr fun x _ => ?_
    by_cases hx : x.1 = j
    · simp [hx, Ne.symm h]
    · simp [hx]

theorem balance_set (a : Accounts) (k j : AccountKey) (n : Nat) :
    balanceOf (setBalance a k n) j = if k = j then n else balanceOf a j := by
  unfold setBalance
  split
  · rename_i zero
    simp only [balanceOf, look_filter]
    split
    · simp [zero]
    · rfl
  · simp only [balanceOf, look_put]
    split <;> rfl

/-- One row for each account, and none that is empty. -/
def Tidy (a : Accounts) : Prop := (a.map Prod.fst).Nodup ∧ ∀ x ∈ a, 0 < x.2

theorem balance_cons (x : AccountKey × Nat) (a : Accounts) (k : AccountKey) :
    balanceOf (x :: a) k = if x.1 = k then x.2 else balanceOf a k := by
  by_cases h : x.1 = k <;> simp [balanceOf, look, h]

theorem balance_absent {a : Accounts} {k : AccountKey} (h : k ∉ a.map Prod.fst) : balanceOf a k = 0 := by
  have : look a k = none := by
    simp only [look, Option.map_eq_none_iff, List.find?_eq_none]
    intro x hx e
    exact h (List.mem_map.mpr ⟨x, hx, by simpa using e⟩)
  simp [balanceOf, this]

theorem inAccounts_cons (x : AccountKey × Nat) (a : Accounts) (P) : inAccounts (x :: a) P = (if P (assetOf x.1.2) then x.2 else 0) + inAccounts a P := rfl

private theorem without (P : Rows.Asset → Bool) (k : AccountKey) : ∀ {a : Accounts}, (a.map Prod.fst).Nodup →
    inAccounts (a.filter (·.1 ≠ k)) P + (if P (assetOf k.2) then balanceOf a k else 0) = inAccounts a P
  | [], _ => by simp [inAccounts, balanceOf, look]
  | r :: a, nodup => by
    simp only [List.map_cons, List.nodup_cons] at nodup
    have ih := without P k nodup.2
    rw [inAccounts_cons, balance_cons]
    by_cases h : r.1 = k
    · rw [List.filter_cons_of_neg (by simpa using h), ite_eq_left h]
      rw [balance_absent (h ▸ nodup.1)] at ih
      simp only [ite_self, Nat.add_zero] at ih
      rw [ih, h]; omega
    · rw [List.filter_cons_of_pos (by simpa using h), inAccounts_cons, ite_eq_right h]; omega

theorem setBalance_tidy {a : Accounts} (tidy : Tidy a) (k : AccountKey) (n : Nat) : Tidy (setBalance a k n) := by
  have rest : Tidy (a.filter (·.1 ≠ k)) :=
    ⟨(List.filter_sublist.map _).nodup tidy.1, fun x hx => tidy.2 x (List.mem_filter.mp hx).1⟩
  unfold setBalance
  split
  · exact rest
  · rename_i pos
    refine ⟨?_, ?_⟩
    · simp only [put, List.map_cons, List.nodup_cons]
      refine ⟨?_, rest.1⟩
      simp only [List.mem_map, List.mem_filter, not_exists, not_and]
      rintro x ⟨_, hx⟩ e
      simp [e] at hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.pos_of_ne_zero pos
      · exact rest.2 x hx

/-- Writing one balance moves every sum that its asset counts for by the difference, and no other sum. -/
theorem setBalance_sum {a : Accounts} (tidy : Tidy a) (k : AccountKey) (n : Nat) (P : Rows.Asset → Bool) :
    inAccounts (setBalance a k n) P + (if P (assetOf k.2) then balanceOf a k else 0) = inAccounts a P + (if P (assetOf k.2) then n else 0) := by
  have cut := without P k tidy.1
  unfold setBalance
  split
  · rename_i zero
    rw [zero]
    simp only [ite_self, Nat.add_zero]
    exact cut
  · rw [put, inAccounts_cons]
    dsimp only
    omega

/-- New balances for some accounts, each written once. -/
theorem setBalances {f : AccountKey → Nat} (P : Rows.Asset → Bool) : ∀ {ks : List AccountKey} {a : Accounts}, ks.Nodup → Tidy a →
    let z := ks.foldl (fun t k => setBalance t k (f k)) a
    Tidy z ∧ (∀ j, balanceOf z j = if j ∈ ks then f j else balanceOf a j) ∧
    inAccounts z P + (ks.map fun k => if P (assetOf k.2) then balanceOf a k else 0).sum = inAccounts a P + (ks.map fun k => if P (assetOf k.2) then f k else 0).sum
  | [], a, _, tidy => ⟨tidy, by simp, by simp⟩
  | k :: ks, a, nodup, tidy => by
    rw [List.nodup_cons] at nodup
    obtain ⟨t, all, sum⟩ := setBalances (f := f) P nodup.2 (setBalance_tidy tidy k (f k))
    refine ⟨t, fun j => ?_, ?_⟩
    · rw [List.foldl_cons, all j, balance_set]
      by_cases h : j ∈ ks
      · simp [h]
      · by_cases e : k = j
        · subst e; simp [h]
        · simp [h, e, Ne.symm e]
    · have one := setBalance_sum tidy k (f k) P
      have same : (ks.map fun j => if P (assetOf j.2) then balanceOf (setBalance a k (f k)) j else 0).sum = (ks.map fun j => if P (assetOf j.2) then balanceOf a j else 0).sum :=
        sum_congr fun j hj => by rw [balance_set, ite_eq_right fun e : k = j => nodup.1 (e ▸ hj)]
      rw [same] at sum
      simp only [List.foldl_cons, List.map_cons, List.sum_cons] at sum ⊢
      omega

/-- Payments counted by account, or one by one. -/
theorem paidInto_sum (P : Rows.Asset → Bool) : ∀ {ps : List (AccountKey × Nat)} {ks : List AccountKey}, ks.Nodup → (∀ p ∈ ps, p.1 ∈ ks) →
    (ks.map fun k => if P (assetOf k.2) then paidInto ps k else 0).sum = (ps.map fun p => if P (assetOf p.1.2) then p.2 else 0).sum
  | [], ks, _, _ => sum_zero fun k _ => by simp [paidInto]
  | p :: ps, ks, nodup, all => by
    have one : ∀ {ks : List AccountKey}, ks.Nodup → p.1 ∈ ks → (ks.map fun k => if p.1 = k then (if P (assetOf p.1.2) then p.2 else 0) else 0).sum = if P (assetOf p.1.2) then p.2 else 0 := by
      intro ks nodup h
      induction ks with
      | nil => cases h
      | cons k ks ih =>
        rw [List.nodup_cons] at nodup
        rw [List.map_cons, List.sum_cons]
        by_cases e : p.1 = k
        · rw [ite_eq_left e, sum_zero fun j hj => ite_eq_right fun h : p.1 = j => nodup.1 (e ▸ h ▸ hj), Nat.add_zero]
        · rw [ite_eq_right e, ih nodup.2 ((List.mem_cons.mp h).resolve_left e), Nat.zero_add]
    rw [List.map_cons, List.sum_cons, ← paidInto_sum P nodup fun q hq => all q (List.mem_cons_of_mem _ hq), ← one nodup (all p List.mem_cons_self), ← sum_add]
    refine sum_congr fun k _ => ?_
    simp only [paidInto, List.map_cons, List.sum_cons]
    by_cases h1 : p.1 = k
    · subst h1; split <;> simp
    · simp [h1]

/-! ## Rows that were laid -/

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α} {v : β} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; rw [eq_of_beq e, ← Option.some.inj h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- Of the rows with these ids, and of all others. -/
theorem inRows_split (P : Rows.Asset → Bool) {l : LaidRows} (nodup : (l.map Prod.fst).Nodup) : ∀ {ps : LaidRows}, (ps.map Prod.fst).Nodup → (∀ p ∈ ps, l.lookup p.1 = some p.2) →
    inRows ps P + inRows (l.filter fun r => r.1 ∉ ps.map Prod.fst) P = inRows l P := by
  have one : ∀ {l : LaidRows} {p : Digest32 × Rows.Row}, (l.map Prod.fst).Nodup → l.lookup p.1 = some p.2 →
      (if P p.2.what then p.2.n else 0) + inRows (l.filter fun r => r.1 ≠ p.1) P = inRows l P := by
    intro l p nodup h
    induction l with
    | nil => simp at h
    | cons r l ih =>
      simp only [List.map_cons, List.nodup_cons] at nodup
      by_cases e : r.1 = p.1
      · have : r.2 = p.2 := by rw [← e, List.lookup_cons, beq_self_eq_true] at h; exact Option.some.inj h
        have rest : l.filter (fun r => r.1 ≠ p.1) = l := List.filter_eq_self.mpr fun q hq => by
          simp only [decide_eq_true_eq, ← e]; exact fun h => nodup.1 (h ▸ List.mem_map_of_mem hq)
        rw [List.filter_cons_of_neg (by simpa using e), rest, ← this]; rfl
      · have h' : l.lookup p.1 = some p.2 := by
          rw [List.lookup_cons] at h; rwa [show (p.1 == r.1) = false by simpa using Ne.symm e] at h
        have := ih nodup.2 h'
        rw [List.filter_cons_of_pos (by simpa using e)]
        simp only [inRows, List.map_cons, List.sum_cons] at this ⊢; omega
  intro ps
  induction ps generalizing l with
  | nil => intro _ _; rw [List.filter_eq_self.mpr fun _ _ => by simp]; simp [inRows]
  | cons p ps ih =>
    intro np all
    simp only [List.map_cons, List.nodup_cons] at np
    have cut := one nodup (all p List.mem_cons_self)
    have rest := ih (l := l.filter fun r => r.1 ≠ p.1) ((List.filter_sublist.map _).nodup nodup) np.2 fun q hq => by
      have ne : q.1 ≠ p.1 := fun e => np.1 (e ▸ List.mem_map_of_mem hq)
      have h := all q (List.mem_cons_of_mem _ hq)
      clear cut ih all np nodup
      induction l with
      | nil => simp at h
      | cons r l ih =>
        rw [List.lookup_cons] at h
        by_cases e : q.1 = r.1
        · have t : r.1 ≠ p.1 := e ▸ ne
          rw [List.filter_cons_of_pos (by simpa using t), List.lookup_cons]
          simpa [e] using h
        · rw [show (q.1 == r.1) = false by simpa using e] at h
          have := ih h
          rw [List.filter_cons]; split
          · rw [List.lookup_cons, show (q.1 == r.1) = false by simpa using e]; exact this
          · exact this
    have same : (l.filter fun r => r.1 ∉ (p :: ps).map Prod.fst) = (l.filter fun r => r.1 ≠ p.1).filter fun r => r.1 ∉ ps.map Prod.fst := by
      rw [List.filter_filter]; refine List.filter_congr fun r _ => ?_; by_cases a : r.1 = p.1 <;> by_cases b : r.1 ∈ ps.map Prod.fst <;> simp only [List.map_cons, List.mem_cons, a, b, not_true, not_false_eq_true, true_or, or_true, or_self, decide_true, decide_false, Bool.and_self, Bool.and_false, Bool.false_and, ne_eq]
    rw [same]
    simp only [inRows, List.map_cons, List.sum_cons] at cut rest ⊢; omega

/-- An empty row counts for nothing. -/
theorem inRows_full (l : LaidRows) (P) : inRows (l.filter fun r => 0 < r.2.n) P = inRows l P := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.filter_cons]
    split <;> simp only [inRows, List.map_cons, List.sum_cons] at ih ⊢
    · rw [ih]
    · rename_i h
      have : r.2.n = 0 := by simpa using h
      rw [ih, this]; simp
theorem inRows_append (l m : LaidRows) (P) : inRows (l ++ m) P = inRows l P + inRows m P := by simp [inRows]

/-! ## The deal -/

/-- That takes rest on rows that are there: whoever they are of, the kernel has seen to this before there is a deal. -/
structure Rests (l : Ledgered) (a : Accounts) (laid : LaidRows) (sources : List RowSource) (rows : Rows.State) (ts : List Go) : Prop where
  once : sources.Nodup
  length : rows.length = sources.length
  row : ∀ {i : Nat} {s : RowSource}, sources[i]? = some s → ∃ r, rows[i]? = some r ∧ loadRow l a laid s = .ok r
  small : ∀ t ∈ ts, t.row < rows.length
  pos : ∀ t ∈ ts, 0 < t.amount.val
  mints : ∀ t ∈ ts, t.mints = mintsOf sources t.row
  /-- What goes back to a supply is just destroyed: it was there, nothing is attached to it, and it is of that supply. -/
  back : ∀ t ∈ ts, ∀ y, t.to_ = .supply y → t.laid = none ∧ t.mints = none ∧ ∀ r ∈ rows[t.row]?, r.what = assetOf y.what
theorem loadRows_ok {l sources a laid ts rows} (h : loadRows l sources a laid ts = .ok rows) :
    rows.length = sources.length ∧ (∀ {i : Nat} {s : RowSource}, sources[i]? = some s → ∃ r, rows[i]? = some r ∧ loadRow l a laid s = .ok r) ∧
    ∀ t ∈ ts, checkReturn l.definitions rows t = .ok () := by
  simp only [loadRows, bind_ok, Except.ok.injEq] at h
  obtain ⟨m, hm, _, back, rfl⟩ := h
  exact ⟨collect_length hm, collect_get hm, each_ok.mp back⟩

theorem unmade_ok {l x r} (h : unmade l x = .ok r) : ∃ n, r = Rows.plain (placeOf (assetPrincipal x.resourceId)) (assetOf x.what) n := by
  simp only [unmade, bind_ok, Except.ok.injEq] at h
  obtain ⟨_, _, rfl⟩ := h
  exact ⟨_, rfl⟩

/-- Whether a take is of one of these assets. -/
def isOf (rows : Rows.State) (P : Rows.Asset → Bool) (t : Go) : Bool := (rows[t.row]?).any (P ·.what)
/-- How much takes make of these assets, and how much they destroy. -/
def mintedOf (P : Rows.Asset → Bool) (ts : List Go) : Nat := (ts.map fun t => if t.mints.any (fun y => P (assetOf y.what)) then t.amount.val else 0).sum
def burnedOf (P : Rows.Asset → Bool) (ts : List Go) : Nat := (ts.map fun t => match t.to_ with | .supply y => if P (assetOf y.what) then t.amount.val else 0 | .one _ => 0).sum

def Dest.isOne : Dest → Bool | .one _ => true | .supply _ => false
def isBalance : RowSource → Bool | .balance _ => true | _ => false
def isRow : RowSource → Bool | .row _ => true | _ => false

theorem takenFrom_law (i : Nat) (ts : List Go) : takenFrom i (ts.map (·.law)) = (ts.map fun t => if t.row = i then t.amount.val else 0).sum := by
  simp only [takenFrom, Rows.all, List.map_map]; rfl

section deal
variable {srcs : List RowSource} {l : Ledgered} {a : Accounts} {laid : LaidRows} {ts : List Go} {rows after : Rows.State}

/-- What a deal takes out of an account is taken from the one row that is that account. -/
theorem takenOut_le (rests : Rests l a laid srcs rows ts)
    (most : ∀ (i : Nat) (r : Rows.Row), rows[i]? = some r → takenFrom i (ts.map (·.law)) ≤ r.n) (k : AccountKey) : takenOut srcs ts k ≤ balanceOf a k := by
  have each_ : ∀ t : Go, paidInto (t.drawn srcs) k = if srcs[t.row]? = some (.balance k) then t.amount.val else 0 := by
    intro t
    unfold Go.drawn
    split
    · rename_i j e
      by_cases h : j = k <;> simp [paidInto, e, h]
    · rename_i no
      rw [ite_eq_right fun e => no k e]; rfl
  have sums : ∀ ts : List Go, takenOut srcs ts k = (ts.map fun t => if srcs[t.row]? = some (.balance k) then t.amount.val else 0).sum := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.map_cons, List.sum_cons, ← ih, ← each_ t]
      simp [takenOut, paidInto]
  rw [sums]
  by_cases there : ∃ i : Nat, srcs[i]? = some (RowSource.balance k)
  · obtain ⟨i, hi⟩ := there
    obtain ⟨r, hr, e⟩ := rests.row hi
    simp only [loadRow, Except.ok.injEq] at e
    have := most i r hr
    rw [takenFrom_law, ← e] at this
    refine Nat.le_trans (Nat.le_of_eq (sum_congr fun t _ => ?_)) this
    by_cases h : t.row = i
    · rw [ite_eq_left h, h, ite_eq_left hi]
    · rw [ite_eq_right h, ite_eq_right]
      intro e
      have hj := (List.getElem?_eq_some_iff.mp e).1
      have := (rests.once.getElem?_inj hj).mp (e.trans hi.symm)
      exact h this
  · rw [sum_zero fun t _ => ite_eq_right fun e => there ⟨_, e⟩]; exact Nat.zero_le _

/-- **Accounts** lose what is taken out of them and gain what comes free. -/
theorem accounts_books (tidy : Tidy a) (rests : Rests l a laid srcs rows ts) (wide : ∀ t ∈ ts, ∀ r ∈ rows[t.row]?, r.what < 2 ^ 256)
    (most : ∀ (i : Nat) (r : Rows.Row), rows[i]? = some r → takenFrom i (ts.map (·.law)) ≤ r.n) (P : Rows.Asset → Bool) :
    Tidy (settleAccounts a srcs rows ts) ∧
    (∀ k, balanceOf (settleAccounts a srcs rows ts) k + takenOut srcs ts k = balanceOf a k + paidIn rows ts k) ∧
    inAccounts (settleAccounts a srcs rows ts) P + (ts.map fun t => if (srcs[t.row]?).any isBalance ∧ isOf rows P t then t.amount.val else 0).sum =
      inAccounts a P + (ts.map fun t => if isOf rows P t ∧ t.laid.isNone ∧ t.to_.isOne then t.amount.val else 0).sum := by
  have pays : ∀ {ps : List (AccountKey × Nat)} {k : AccountKey}, k ∉ ps.map Prod.fst → paidInto ps k = 0 := fun h =>
    sum_zero fun p hp => ite_eq_right fun e => h (by rw [← e]; exact List.mem_map_of_mem hp)
  have mem : ∀ k, k ∈ touchedAccounts srcs rows ts ↔ k ∈ (ts.flatMap (·.drawn srcs)).map Prod.fst ∨ k ∈ (ts.flatMap (·.credits rows)).map Prod.fst := by
    intro k
    simp only [touchedAccounts, List.mem_eraseDups, List.mem_flatMap, List.map_append, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨t, ht, ⟨p, hp, e⟩ | ⟨p, hp, e⟩⟩
      · exact .inl ⟨p, ⟨t, ht, hp⟩, e⟩
      · exact .inr ⟨p, ⟨t, ht, hp⟩, e⟩
    · rintro (⟨p, ⟨t, ht, hp⟩, e⟩ | ⟨p, ⟨t, ht, hp⟩, e⟩)
      · exact ⟨t, ht, .inl ⟨p, hp, e⟩⟩
      · exact ⟨t, ht, .inr ⟨p, hp, e⟩⟩
  have less := takenOut_le rests most
  have nodup : (touchedAccounts srcs rows ts).Nodup := nodup_eraseDups _
  obtain ⟨tidy', all, sum⟩ := setBalances (f := fun k => balanceOf a k - takenOut srcs ts k + paidIn rows ts k) P nodup tidy
  refine ⟨tidy', fun k => ?_, ?_⟩
  · unfold settleAccounts
    rw [all k]
    by_cases h : k ∈ touchedAccounts srcs rows ts
    · rw [ite_eq_left h]; have := less k; omega
    · rw [ite_eq_right h]
      rw [mem, not_or] at h
      rw [takenOut, paidIn, pays h.1, pays h.2]
  · have flat : ∀ (g : Go → List (AccountKey × Nat)) (n : AccountKey × Nat → Nat) (ts : List Go), ((ts.flatMap g).map n).sum = (ts.map fun t => ((g t).map n).sum).sum := by
      intro g n ts
      induction ts with
      | nil => rfl
      | cons t ts ih => simp [ih]
    have out := paidInto_sum P nodup (ps := ts.flatMap (·.drawn srcs)) fun p hp => (mem _).mpr (.inl (List.mem_map_of_mem hp))
    have into := paidInto_sum P nodup (ps := ts.flatMap (·.credits rows)) fun p hp => (mem _).mpr (.inr (List.mem_map_of_mem hp))
    rw [flat] at out into
    have split_ : ((touchedAccounts srcs rows ts).map fun k => if P (assetOf k.2) then balanceOf a k - takenOut srcs ts k + paidIn rows ts k else 0).sum +
        ((touchedAccounts srcs rows ts).map fun k => if P (assetOf k.2) then takenOut srcs ts k else 0).sum =
        ((touchedAccounts srcs rows ts).map fun k => if P (assetOf k.2) then balanceOf a k else 0).sum +
        ((touchedAccounts srcs rows ts).map fun k => if P (assetOf k.2) then paidIn rows ts k else 0).sum := by
      rw [← sum_add, ← sum_add]
      refine sum_congr fun k _ => ?_
      have := less k
      split <;> omega
    have drawn : (ts.map fun t => ((t.drawn srcs).map fun p => if P (assetOf p.1.2) then p.2 else 0).sum) =
        ts.map fun t => if (srcs[t.row]?).any isBalance ∧ isOf rows P t then t.amount.val else 0 := by
      refine List.map_congr_left fun t _ => ?_
      unfold Go.drawn
      split
      · rename_i k e
        obtain ⟨r, hr, q⟩ := rests.row e
        simp only [loadRow, Except.ok.injEq] at q
        simp [e, isBalance, isOf, hr, ← q, Rows.plain]
      · rename_i no
        rw [ite_eq_right]; · rfl
        rintro ⟨h, _⟩
        cases e : srcs[t.row]? with
        | none => simp [e] at h
        | some s => cases s with
          | balance k => exact no k e
          | _ => simp [e, isBalance] at h
    have credited : (ts.map fun t => ((t.credits rows).map fun p => if P (assetOf p.1.2) then p.2 else 0).sum) =
        ts.map fun t => if isOf rows P t ∧ t.laid.isNone ∧ t.to_.isOne then t.amount.val else 0 := by
      refine List.map_congr_left fun t ht => ?_
      unfold Go.credits
      cases hr : rows[t.row]? with
      | none => simp [isOf, hr]
      | some r =>
        have w := wide t ht r hr
        have same : assetOf (resourceOf r.what) = r.what := by
          rw [assetOf, resourceOf, fromBigEndian_bigEndian]; exact Nat.mod_eq_of_lt (by simpa using w)
        cases hl : t.laid <;> cases ht : t.to_ <;> simp [isOf, hr, Dest.isOne, same]
    rw [drawn] at out
    rw [credited] at into
    simp only [settleAccounts, takenOut, paidIn] at sum split_ ⊢
    omega

/-- The rows among those a deal takes from, with their ids. -/
def lying (ps : List (RowSource × Rows.Row)) : LaidRows := ps.filterMap fun (s, r) => match s with | .row id => some (id, r) | _ => none
theorem lying_ids (ps : List (RowSource × Rows.Row)) (f : (RowSource × Rows.Row) × Nat → Rows.Row) (k : Nat) :
    (lying ((ps.zipIdx k).map fun q => (q.1.1, f q))).map Prod.fst = (lying ps).map Prod.fst := by
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨s, r⟩ := p
    have := ih (k + 1)
    cases s <;> simpa [lying, List.zipIdx_cons] using this
theorem lying_nodup : ∀ {ps : List (RowSource × Rows.Row)}, (ps.map Prod.fst).Nodup → ((lying ps).map Prod.fst).Nodup
  | [], _ => by simp [lying]
  | (s, r) :: ps, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    have ih := lying_nodup h.2
    cases s with
    | row id =>
      show (id :: (lying ps).map Prod.fst).Nodup
      refine List.nodup_cons.mpr ⟨fun m => h.1 ?_, ih⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp m
      obtain ⟨⟨s', r'⟩, hp, e⟩ := List.mem_filterMap.mp hq
      cases s' <;> simp at e
      subst e
      exact List.mem_map_of_mem hp
    | _ => exact ih

/-- Standing-order advancement on existing rows preserves their ids and sums. -/
private def lyingAdvFrom (nowMs : Nat) (L : List Rows.Take) (k : Nat) (ps : List (RowSource × Rows.Row)) : LaidRows :=
  (ps.zipIdx k).filterMap fun ((s, r), i) => match s with
    | .row id => some (id, Rows.advanceStanding nowMs r (Rows.all (Rows.used1 (nowMs / 86400000) r i) L))
    | _ => none

private theorem lyingAdv_ids (nowMs : Nat) (L : List Rows.Take) (ps : List (RowSource × Rows.Row)) (k : Nat) :
    (lyingAdvFrom nowMs L k ps).map Prod.fst = (lying ps).map Prod.fst := by
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨s, r⟩ := p
    cases s <;> simpa [lyingAdvFrom, lying, List.zipIdx_cons] using ih (k + 1)

private theorem lyingAdv_inRows (nowMs : Nat) (L : List Rows.Take) (ps : List (RowSource × Rows.Row)) (k : Nat) (P : Rows.Asset → Bool) :
    inRows (lyingAdvFrom nowMs L k ps) P = inRows (lying ps) P := by
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨s, r⟩ := p
    cases s <;> simpa [lyingAdvFrom, lying, inRows, List.zipIdx_cons, Rows.advanceStanding_what, Rows.advanceStanding_n] using ih (k + 1)

theorem inRows_expandLaid (tx : Digest32) (t : Go) (r : Rows.Row) (P : Rows.Asset → Bool) :
    inRows (expandLaid tx t r) P = if P r.what ∧ t.laid.isSome then r.n else 0 := by
  unfold expandLaid
  cases hl : t.laid with
  | none => simp [inRows]
  | some l =>
    simp only [Option.isSome_some, and_true]
    cases hk : l.lanes with
    | none => simp [inRows]
    | some k =>
      by_cases hz : k = 0
      · simp [hz, inRows]
      · simp only [hz, ↓reduceIte, inRows, List.map_map, Function.comp_def]
        have hpos : 0 < k := Nat.pos_of_ne_zero hz
        by_cases hp : P r.what = true
        · simp only [hp, ↓reduceIte]
          exact Rows.splitLaneAmounts_sum r.n l.terms.per k hpos
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          exact sum_zero fun _ _ => rfl

theorem expandLaid_sublist (tx : Digest32) (t : Go) (r : Rows.Row) :
    ((expandLaid tx t r).map Prod.fst).Sublist (laidIds tx t) := by
  unfold expandLaid laidIds
  cases hl : t.laid with
  | none => simp
  | some l =>
    cases hk : l.lanes with
    | none => simp [hk]
    | some k =>
      by_cases hz : k = 0
      · simp [hk, hz]
      · simp only [hk, hz, ↓reduceIte, List.map_map, Function.comp_def]
        have h := (Rows.splitLaneAmounts_sublist r.n l.terms.per k).map (laneRowId tx t.place)
        simpa [List.map_map, Function.comp_def] using h

theorem expandLaid_mem {tx : Digest32} {t : Go} {r : Rows.Row} {x : Digest32 × Rows.Row} (hx : x ∈ expandLaid tx t r) :
    t.laid.isSome ∧ x.1 ∈ laidIds tx t ∧ x.2.what = r.what := by
  unfold expandLaid at hx
  cases hl : t.laid with
  | none => simp [hl] at hx
  | some l =>
    simp only [hl] at hx
    refine ⟨by simp, ?_⟩
    cases hk : l.lanes with
    | none =>
      simp only [hk, List.mem_singleton] at hx; subst hx
      exact ⟨by simp [laidIds, hl, hk], rfl⟩
    | some k =>
      simp only [hk] at hx
      by_cases hz : k = 0
      · simp only [hz, ↓reduceIte, List.mem_singleton] at hx; subst hx
        exact ⟨by simp [laidIds, hl, hk, hz], rfl⟩
      · simp only [hz, ↓reduceIte, List.mem_map] at hx
        obtain ⟨⟨lane, amt⟩, hp, rfl⟩ := hx
        refine ⟨?_, rfl⟩
        simp only [laidIds, hl, hk, hz, ↓reduceIte, List.mem_map]
        exact ⟨lane, List.mem_range.mpr (Rows.splitLaneAmounts_lt r.n l.terms.per k (lane, amt) hp), rfl⟩

/-- **Laid rows** lose what is taken out of them and gain what is laid (whether single-lane or split across lanes). -/
theorem rows_books {tx : Digest32} {ms : Nat} (nodup : (laid.map Prod.fst).Nodup) (rests : Rests l a laid srcs rows ts)
    (done_ : Rows.moves (ms / 86400000) rows (ts.map (·.law)) = some after) (P : Rows.Asset → Bool) :
    inRows (settleRows ms laid srcs ts tx after) P + (ts.map fun t => if (srcs[t.row]?).any isRow ∧ isOf rows P t then t.amount.val else 0).sum =
      inRows laid P + (ts.map fun t => if isOf rows P t ∧ t.laid.isSome then t.amount.val else 0).sum := by
  obtain ⟨is, most⟩ := Rows.moves_is (x := []) (s := rows) (ts := ts.map (·.law)) (fun t ht => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht; exact rests.small g hg) (by simpa using done_)
  simp only [List.append_nil] at is
  generalize hL : ts.map (·.law) = L at is most
  -- The rows it took from
  have zips : srcs.zip after = ((srcs.zip rows).zipIdx).map fun q => (q.1.1, Rows.left L (q.1.2, q.2)) := by
    rw [is, ← List.append_nil srcs, List.zip_append (by simp [rests.length]), List.zip_nil_left, List.append_nil, List.append_nil]
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map, List.getElem?_zipIdx, List.zip, List.getElem?_zipWith]
    cases srcs[i]? <;> cases rows[i]? <;> simp
  have ids := lying_ids (srcs.zip rows) (fun q => Rows.left L (q.1.2, q.2)) 0
  have there : ∀ p ∈ lying (srcs.zip rows), laid.lookup p.1 = some p.2 := by
    intro p hp
    obtain ⟨⟨s, r⟩, hq, e⟩ := List.mem_filterMap.mp hp
    cases s <;> simp at e
    subst e
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
    obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hi
    obtain ⟨r', h3, h4⟩ := rests.row h1
    rw [h2, Option.some.injEq] at h3
    subst h3
    simp only [loadRow] at h4
    split at h4
    · rename_i e; rw [e]; simpa using h4
    · simp at h4
  have firsts : ((srcs.zip rows).map Prod.fst).Nodup := by rw [List.map_fst_zip (by simp [rests.length])]; exact rests.once
  have kept := inRows_split P nodup (lying_nodup firsts) there
  let c : RowSource × Rows.Row → Bool := fun p => isRow p.1 && P p.2.what
  have cut : ∀ (ps : List (RowSource × Rows.Row)) (k : Nat), (∀ i s r, ps[i]? = some (s, r) → takenFrom (k + i) L ≤ r.n) →
      inRows (lying ((ps.zipIdx k).map fun q => (q.1.1, Rows.left L (q.1.2, q.2)))) P + ((ps.zipIdx k).map fun q => if c q.1 then takenFrom q.2 L else 0).sum = inRows (lying ps) P := by
    intro ps
    induction ps with
    | nil => intro k _; rfl
    | cons p ps ih =>
      intro k most
      obtain ⟨s, r⟩ := p
      have := ih (k + 1) fun i s r h => by have := most (i + 1) s r (by simpa using h); rwa [show k + (i + 1) = k + 1 + i by omega] at this
      have le := most 0 s r (by simp)
      cases s with
      | row id =>
        by_cases w : P r.what = true <;> simp [lying, inRows, c, isRow, List.zipIdx_cons, Rows.left, w] at this le ⊢ <;> omega
      | _ => simpa [lying, inRows, c, isRow, List.zipIdx_cons] using this
  have cut := cut (srcs.zip rows) 0 fun i s r h => by rw [Nat.zero_add]; exact most i r (List.getElem?_zip_eq_some.mp h).2
  have taken := Rows.by_rows c L (srcs.zip rows) 0 fun _ _ => Nat.zero_le _
  rw [taken] at cut
  have same : (L.map fun t => if ((srcs.zip rows)[t.row - 0]?).any c then t.n else 0) =
      ts.map fun t => if (srcs[t.row]?).any isRow ∧ isOf rows P t then t.amount.val else 0 := by
    rw [← hL, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    have h1 := rests.small t ht
    have h2 : t.row < srcs.length := rests.length ▸ h1
    have both : (srcs.zip rows)[t.row]? = some (srcs[t.row], rows[t.row]) := List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h1⟩
    simp [Go.law, c, isOf, h1, h2, both]
  rw [same] at cut
  -- Those it leaves
  have new : ∀ (us : List Go), inRows ((us.zip ((us.map (·.law)).map fun t => Rows.laid (ms / 86400000) t (rows[t.row]?.getD (Rows.plain 0 0 0)))).flatMap
      fun (t, r) => expandLaid tx t r) P =
      (us.map fun t => if P (rows[t.row]?.getD (Rows.plain 0 0 0)).what ∧ t.laid.isSome then t.amount.val else 0).sum := by
    intro us
    induction us with
    | nil => rfl
    | cons u us ih =>
      rw [List.map_cons, List.map_cons, List.zip_cons_cons, List.flatMap_cons, inRows_append, ih, inRows_expandLaid]
      simp only [List.map_cons, List.sum_cons, Rows.laid_what, Rows.laid_n, Go.law]
  have drops : after.drop srcs.length = L.map fun t => Rows.laid (ms / 86400000) t (rows[t.row]?.getD (Rows.plain 0 0 0)) := by
    rw [is, List.drop_left' (by simp [rests.length])]
  have new := new ts
  rw [hL, ← drops] at new
  have news : (ts.map fun t => if P (rows[t.row]?.getD (Rows.plain 0 0 0)).what ∧ t.laid.isSome then t.amount.val else 0) =
      ts.map fun t => if isOf rows P t ∧ t.laid.isSome then t.amount.val else 0 := by
    refine List.map_congr_left fun t ht => ?_
    simp [isOf, List.getElem?_eq_getElem (rests.small t ht)]
  rw [news] at new
  have whole : settleRows ms laid srcs ts tx after = (lyingAdvFrom ms L 0 (srcs.zip after) ++ (ts.zip (after.drop srcs.length)).flatMap
      fun (t, r) => expandLaid tx t r).filter (fun r => 0 < r.2.n) ++ laid.filter fun r => r.1 ∉ (lyingAdvFrom ms L 0 (srcs.zip after)).map Prod.fst := by
    rw [← hL]; rfl
  rw [whole, inRows_append, inRows_full, inRows_append, lyingAdv_inRows, lyingAdv_ids, new, zips, ids]
  omega

/-- **Nothing is made and nothing is lost.** What lies in accounts and in rows afterwards is what lay there, with what the
    takes make and without what they destroy: of any assets, to the unit. -/
theorem deal_books {tx : Digest32} {ms : Nat} {ws : List RowWant} (tidy : Tidy a) (nodup : (laid.map Prod.fst).Nodup) (wide : ∀ t ∈ ts, ∀ r ∈ rows[t.row]?, r.what < 2 ^ 256)
    (rests : Rests l a laid srcs rows ts) (dealt : deal ms rows ws ts = .ok after) (P : Rows.Asset → Bool) :
    inAccounts (settleAccounts a srcs rows ts) P + inRows (settleRows ms laid srcs ts tx after) P + burnedOf P ts = inAccounts a P + inRows laid P + mintedOf P ts := by
  obtain ⟨_, ok⟩ := deal_is_ok dealt
  have most := (Rows.moves_is (x := []) (s := rows) (ts := ts.map (·.law)) (fun t ht => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht; exact rests.small g hg) (by simpa using ok.done_)).2
  have one := (accounts_books tidy rests wide most P).2.2
  have two := rows_books (tx := tx) (ms := ms) nodup rests ok.done_ P
  -- Each take leaves one place and comes to one
  have takes : (ts.map fun t => if (srcs[t.row]?).any isBalance ∧ isOf rows P t then t.amount.val else 0).sum +
      (ts.map fun t => if (srcs[t.row]?).any isRow ∧ isOf rows P t then t.amount.val else 0).sum + mintedOf P ts =
      (ts.map fun t => if isOf rows P t ∧ t.laid.isNone ∧ t.to_.isOne then t.amount.val else 0).sum +
      (ts.map fun t => if isOf rows P t ∧ t.laid.isSome then t.amount.val else 0).sum + burnedOf P ts := by
    simp only [mintedOf, burnedOf, ← sum_add]
    refine sum_congr fun t ht => ?_
    have h2 : t.row < srcs.length := rests.length ▸ rests.small t ht
    obtain ⟨r, hr, e⟩ := rests.row (List.getElem?_eq_getElem h2)
    have made : (if (srcs[t.row]?).any isBalance ∧ isOf rows P t then t.amount.val else 0) + (if (srcs[t.row]?).any isRow ∧ isOf rows P t then t.amount.val else 0) +
        (if t.mints.any (fun y => P (assetOf y.what)) then t.amount.val else 0) = if P r.what then t.amount.val else 0 := by
      rw [rests.mints t ht, mintsOf, List.getElem?_eq_getElem h2]
      cases hs : srcs[t.row] with
      | balance k => simp [isBalance, isRow, isOf, hr, RowSource.supply?]
      | row id => simp [isBalance, isRow, isOf, hr, RowSource.supply?]
      | supply y =>
        rw [hs] at e
        obtain ⟨n, rfl⟩ := unmade_ok e
        by_cases w : P (assetOf y.what) = true <;> simp [isBalance, isRow, Rows.plain, RowSource.supply?, w]
    rw [made]
    cases to_ : t.to_ with
    | one p => cases hl : t.laid <;> simp [isOf, hr, Dest.isOne]
    | supply y =>
      obtain ⟨hl, _, w⟩ := rests.back t ht y to_
      have w := w r hr
      simp [hl, isOf, hr, Dest.isOne, w]
  omega

/-- Fee amount burned for assets matching `P`: `fee` when `f.collector = none` and `P (assetOf f.asset)`, else `0`. -/
def feeBurned (f : FeeSchedule) (fee : Nat) (P : Rows.Asset → Bool) : Nat :=
  if f.collector.isNone ∧ P (assetOf f.asset) then fee else 0

/-- **Exact balance conservation with fees:** deducting a fee from `payer` and either crediting `collector`
    or burning it (`collector = none`) preserves `Tidy` and keeps `inAccounts a' P + feeBurned f fee P = inAccounts a P`. -/
theorem applyFeeAccounts_conservation {a a' : Accounts} {f : FeeSchedule} {payer : PrincipalId} {fee : Nat}
    (tidy : Tidy a) (h : applyFeeAccounts f payer fee a = .ok a') (P : Rows.Asset → Bool) :
    Tidy a' ∧ inAccounts a' P + feeBurned f fee P = inAccounts a P := by
  unfold applyFeeAccounts at h
  by_cases hz : fee = 0
  · subst hz
    simp only [↓reduceIte, Except.ok.injEq] at h
    subst h
    refine ⟨tidy, ?_⟩
    unfold feeBurned
    split <;> omega
  · simp only [hz, ↓reduceIte] at h
    split at h
    · rename_i hle
      have tidy1 : Tidy (setBalance a (payer, f.asset) (balanceOf a (payer, f.asset) - fee)) :=
        setBalance_tidy tidy (payer, f.asset) _
      have sum1 := setBalance_sum tidy (payer, f.asset) (balanceOf a (payer, f.asset) - fee) P
      cases hc : f.collector with
      | none =>
        rw [hc] at h
        simp only [Except.ok.injEq] at h
        subst h
        refine ⟨tidy1, ?_⟩
        unfold feeBurned
        rw [hc]
        simp only [Option.isNone_none, true_and]
        by_cases hp : P (assetOf f.asset) = true
        · simp only [hp, ↓reduceIte] at sum1 ⊢; omega
        · simp only [hp, Bool.false_eq_true, ↓reduceIte] at sum1 ⊢; omega
      | some c =>
        rw [hc] at h
        simp only at h
        split at h
        · simp only [Except.ok.injEq] at h
          subst h
          have tidy2 := setBalance_tidy tidy1 (c, f.asset)
            (balanceOf (setBalance a (payer, f.asset) (balanceOf a (payer, f.asset) - fee)) (c, f.asset) + fee)
          have sum2 := setBalance_sum tidy1 (c, f.asset)
            (balanceOf (setBalance a (payer, f.asset) (balanceOf a (payer, f.asset) - fee)) (c, f.asset) + fee) P
          refine ⟨tidy2, ?_⟩
          unfold feeBurned
          rw [hc]
          simp only [Option.isNone_some, Bool.false_eq_true, false_and, ↓reduceIte, Nat.add_zero]
          by_cases hp : P (assetOf f.asset) = true
          · simp only [hp, ↓reduceIte] at sum1 sum2; omega
          · simp only [hp, Bool.false_eq_true, ↓reduceIte] at sum1 sum2; omega
        · cases h
    · cases h

/-- **Deal conservation with fees:** combining `deal_books` and `applyFeeAccounts_conservation`,
    for any accepted deal followed by fee settlement, total balances + laid rows + burned takes + burned fees
    equals prior balances + prior laid rows + minted takes. -/
theorem deal_books_with_fees {tx : Digest32} {ms : Nat} {ws : List RowWant}
    {f : FeeSchedule} {payer : PrincipalId} {fee : Nat} {accts' : Accounts}
    (tidy : Tidy a) (nodup : (laid.map Prod.fst).Nodup)
    (wide : ∀ t ∈ ts, ∀ r ∈ rows[t.row]?, r.what < 2 ^ 256)
    (rests : Rests l a laid srcs rows ts)
    (dealt : deal ms rows ws ts = .ok after)
    (hfee : applyFeeAccounts f payer fee (settleAccounts a srcs rows ts) = .ok accts')
    (P : Rows.Asset → Bool) :
    inAccounts accts' P + inRows (settleRows ms laid srcs ts tx after) P +
      burnedOf P ts + feeBurned f fee P =
      inAccounts a P + inRows laid P + mintedOf P ts := by
  obtain ⟨_, ok⟩ := deal_is_ok dealt
  have most := (Rows.moves_is (x := []) (s := rows) (ts := ts.map (·.law)) (fun t ht => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht; exact rests.small g hg) (by simpa using ok.done_)).2
  have tidy1 := (accounts_books tidy rests wide most P).1
  have h1 := deal_books (tx := tx) tidy nodup wide rests dealt P
  have h2 := (applyFeeAccounts_conservation tidy1 hfee P).2
  omega

theorem dealt_is {ms : Nat} {ws : List RowWant} (small : ∀ t ∈ ts, t.row < rows.length) (dealt : deal ms rows ws ts = .ok after) :
    after = rows.zipIdx.map (Rows.left (ts.map (·.law))) ++ ts.map (fun t => Rows.laid (ms / 86400000) t.law (rows[t.row]?.getD (Rows.plain 0 0 0))) ∧
    ∀ (i : Nat) (r : Rows.Row), rows[i]? = some r → takenFrom i (ts.map (·.law)) ≤ r.n := by
  obtain ⟨_, ok⟩ := deal_is_ok dealt
  have := Rows.moves_is (x := []) (s := rows) (ts := ts.map (·.law)) (fun t ht => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht; exact small g hg) (by simpa using ok.done_)
  simpa [Function.comp_def, Go.law] using this

theorem taken_le (t : Go) (ht : t ∈ ts) : t.amount.val ≤ takenFrom t.row (ts.map (·.law)) := by
  induction ts with
  | nil => cases ht
  | cons u ts ih =>
    rw [List.map_cons, Rows.takenFrom_cons]
    rcases List.mem_cons.mp ht with rfl | h
    · simp [Go.law]
    · have := ih h; omega

/-- **What lies there afterwards:** a row that lay there, with the same asset and no more in it (and its standing schedule advanced if drawn), or one that a take
    has just laid of what it took (single-lane or split across lanes). Something is in each, and no two have one id. -/
theorem rows_next {tx : Digest32} {ms : Nat} {ws : List RowWant} (nodup : (laid.map Prod.fst).Nodup) (full : ∀ x ∈ laid, 0 < x.2.n)
    (rests : Rests l a laid srcs rows ts) (dealt : deal ms rows ws ts = .ok after)
    (new : (ts.flatMap (laidIds tx)).Nodup) (apart : ∀ t ∈ ts, ∀ id ∈ laidIds tx t, id ∉ laid.map Prod.fst) :
    ((settleRows ms laid srcs ts tx after).map Prod.fst).Nodup ∧ ∀ x ∈ settleRows ms laid srcs ts tx after, 0 < x.2.n ∧
      ((∃ q ∈ laid, x.1 = q.1 ∧ x.2.what = q.2.what ∧ x.2.n ≤ q.2.n) ∨
       ∃ t ∈ ts, ∃ r, t.laid.isSome ∧ rows[t.row]? = some r ∧ x.2.what = r.what) := by
  obtain ⟨is, _⟩ := dealt_is rests.small dealt
  let olds := lyingAdvFrom ms (ts.map (·.law)) 0 (srcs.zip after)
  let news := (ts.zip (after.drop srcs.length)).flatMap fun (t, r) => expandLaid tx t r
  have whole : settleRows ms laid srcs ts tx after = (olds ++ news).filter (fun r => 0 < r.2.n) ++ laid.filter fun r => r.1 ∉ olds.map Prod.fst := rfl
  have long : srcs.length ≤ after.length := by rw [is]; simp [rests.length]
  have hold : ∀ x ∈ olds, ∃ q ∈ laid, x.1 = q.1 ∧ x.2.what = q.2.what ∧ x.2.n ≤ q.2.n := by
    intro x hx
    obtain ⟨⟨⟨s, r⟩, j⟩, hq, e⟩ := List.mem_filterMap.mp hx
    cases s <;> simp at e
    subst e
    have hmem := List.mk_mem_zipIdx_iff_getElem?.mp hq
    obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hmem
    obtain ⟨r', h3, h4⟩ := rests.row h1
    have hi := (List.getElem?_eq_some_iff.mp h3).1
    rw [is, List.getElem?_append_left (by simpa using hi)] at h2
    simp only [List.getElem?_map, List.getElem?_zipIdx, h3, Option.map_some, Option.some.injEq] at h2
    simp only [loadRow] at h4
    split at h4
    · rename_i q e
      simp only [Except.ok.injEq] at h4
      subst h4
      refine ⟨(_, q), lookup_mem e, rfl, ?_, ?_⟩
      · rw [Rows.advanceStanding_what, ← h2]; rfl
      · rw [Rows.advanceStanding_n, ← h2]; exact Nat.sub_le _ _
    · simp at h4
  have hnew : ∀ x ∈ news, ∃ t ∈ ts, ∃ r, t.laid.isSome ∧ rows[t.row]? = some r ∧ x.1 ∈ laidIds tx t ∧ x.2.what = r.what := by
    intro x hx
    obtain ⟨⟨t, r'⟩, hq, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
    obtain ⟨g, h2⟩ := List.getElem?_zip_eq_some.mp hj
    have ht := List.mem_of_getElem? g
    have h := rests.small _ ht
    rw [is, List.drop_left' (by simp [rests.length])] at h2
    simp only [List.getElem?_map, g, Option.map_some, Option.some.injEq, List.getElem?_eq_getElem h, Option.getD_some] at h2
    obtain ⟨hl, hid, hwhat⟩ := expandLaid_mem hx
    rw [← h2, Rows.laid_what] at hwhat
    exact ⟨t, ht, rows[t.row], hl, List.getElem?_eq_getElem h, hid, hwhat⟩
  constructor
  · rw [whole, List.map_append]
    have ids : (olds.map Prod.fst).Nodup := by
      rw [show olds.map Prod.fst = (lying (srcs.zip after)).map Prod.fst from lyingAdv_ids _ _ _ 0]
      exact lying_nodup (by rw [List.map_fst_zip long]; exact rests.once)
    have fresh : (news.map Prod.fst).Nodup := by
      have sub : ∀ (us : List Go) (rs : Rows.State), (((us.zip rs).flatMap fun (t, r) => expandLaid tx t r).map Prod.fst).Sublist
          (us.flatMap (laidIds tx)) := by
        intro us
        induction us with
        | nil => intro rs; simp
        | cons u us ih =>
          intro rs
          cases rs with
          | nil => simp
          | cons r rs =>
            rw [List.zip_cons_cons, List.flatMap_cons, List.map_append, List.flatMap_cons]
            exact List.Sublist.append (expandLaid_sublist tx u r) (ih rs)
      exact (sub ts _).nodup new
    refine List.nodup_append.mpr ⟨(List.filter_sublist.map _).nodup ?_, (List.filter_sublist.map _).nodup nodup, ?_⟩
    · rw [List.map_append]
      refine List.nodup_append.mpr ⟨ids, fresh, ?_⟩
      intro x hx y hy e
      subst e
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨p', hp', e⟩ := List.mem_map.mp hy
      obtain ⟨q, hq, e1, _⟩ := hold p hp
      obtain ⟨t, ht, _, _, _, hid, _⟩ := hnew p' hp'
      exact apart t ht p'.1 hid (by rw [e, e1]; exact List.mem_map_of_mem hq)
    · intro x hx y hy e
      subst e
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨p', hp', e⟩ := List.mem_map.mp hy
      obtain ⟨there, not⟩ := List.mem_filter.mp hp'
      rcases List.mem_append.mp (List.mem_filter.mp hp).1 with h | h
      · exact of_decide_eq_true not (e ▸ List.mem_map_of_mem h)
      · obtain ⟨t, ht, _, _, _, hid, _⟩ := hnew p h
        exact apart t ht p.1 hid (by rw [← e]; exact List.mem_map_of_mem there)
  · intro x hx
    rw [whole] at hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨h, pos⟩ := List.mem_filter.mp h
      refine ⟨by simpa using pos, ?_⟩
      rcases List.mem_append.mp h with h | h
      · exact .inl (hold x h)
      · obtain ⟨t, ht, r, hl, hr, _, hw⟩ := hnew x h
        exact .inr ⟨t, ht, r, hl, hr, hw⟩
    · have h := (List.mem_filter.mp h).1
      exact ⟨full x h, .inl ⟨x, h, rfl, rfl, Nat.le_refl _⟩⟩

end deal

end ChronologLedger

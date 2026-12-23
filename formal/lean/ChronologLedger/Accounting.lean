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

/-- What all accounts hold of an asset, and what lies in rows. -/
def inAccounts (a : Accounts) (x : Rows.Asset) : Nat := (a.map fun r => if assetOf r.1.2 = x then r.2 else 0).sum
def inRows (l : LaidRows) (x : Rows.Asset) : Nat := (l.map fun r => if r.2.what = x then r.2.n else 0).sum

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

theorem inAccounts_cons (x : AccountKey × Nat) (a : Accounts) (y) : inAccounts (x :: a) y = (if assetOf x.1.2 = y then x.2 else 0) + inAccounts a y := rfl

private theorem without (x : Rows.Asset) (k : AccountKey) : ∀ {a : Accounts}, (a.map Prod.fst).Nodup →
    inAccounts (a.filter (·.1 ≠ k)) x + (if assetOf k.2 = x then balanceOf a k else 0) = inAccounts a x
  | [], _ => by simp [inAccounts, balanceOf, look]
  | r :: a, nodup => by
    simp only [List.map_cons, List.nodup_cons] at nodup
    have ih := without x k nodup.2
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

/-- Writing one balance moves the sum of its asset by the difference, and no other sum. -/
theorem setBalance_sum {a : Accounts} (tidy : Tidy a) (k : AccountKey) (n : Nat) (x : Rows.Asset) :
    inAccounts (setBalance a k n) x + (if assetOf k.2 = x then balanceOf a k else 0) = inAccounts a x + (if assetOf k.2 = x then n else 0) := by
  have cut := without x k tidy.1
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
theorem setBalances {f : AccountKey → Nat} (x : Rows.Asset) : ∀ {ks : List AccountKey} {a : Accounts}, ks.Nodup → Tidy a →
    let z := ks.foldl (fun t k => setBalance t k (f k)) a
    Tidy z ∧ (∀ j, balanceOf z j = if j ∈ ks then f j else balanceOf a j) ∧
    inAccounts z x + (ks.map fun k => if assetOf k.2 = x then balanceOf a k else 0).sum = inAccounts a x + (ks.map fun k => if assetOf k.2 = x then f k else 0).sum
  | [], a, _, tidy => ⟨tidy, by simp, by simp⟩
  | k :: ks, a, nodup, tidy => by
    rw [List.nodup_cons] at nodup
    obtain ⟨t, all, sum⟩ := setBalances (f := f) x nodup.2 (setBalance_tidy tidy k (f k))
    refine ⟨t, fun j => ?_, ?_⟩
    · rw [List.foldl_cons, all j, balance_set]
      by_cases h : j ∈ ks
      · simp [h]
      · by_cases e : k = j
        · subst e; simp [h]
        · simp [h, e, Ne.symm e]
    · have one := setBalance_sum tidy k (f k) x
      have same : (ks.map fun j => if assetOf j.2 = x then balanceOf (setBalance a k (f k)) j else 0).sum = (ks.map fun j => if assetOf j.2 = x then balanceOf a j else 0).sum :=
        sum_congr fun j hj => by rw [balance_set, ite_eq_right fun e : k = j => nodup.1 (e ▸ hj)]
      rw [same] at sum
      simp only [List.foldl_cons, List.map_cons, List.sum_cons] at sum ⊢
      omega

/-- Payments counted by account, or one by one. -/
theorem paidInto_sum (x : Rows.Asset) : ∀ {ps : List (AccountKey × Nat)} {ks : List AccountKey}, ks.Nodup → (∀ p ∈ ps, p.1 ∈ ks) →
    (ks.map fun k => if assetOf k.2 = x then paidInto ps k else 0).sum = (ps.map fun p => if assetOf p.1.2 = x then p.2 else 0).sum
  | [], ks, _, _ => sum_zero fun k _ => by simp [paidInto]
  | p :: ps, ks, nodup, all => by
    have one : ∀ {ks : List AccountKey}, ks.Nodup → p.1 ∈ ks → (ks.map fun k => if p.1 = k then (if assetOf p.1.2 = x then p.2 else 0) else 0).sum = if assetOf p.1.2 = x then p.2 else 0 := by
      intro ks nodup h
      induction ks with
      | nil => cases h
      | cons k ks ih =>
        rw [List.nodup_cons] at nodup
        rw [List.map_cons, List.sum_cons]
        by_cases e : p.1 = k
        · rw [ite_eq_left e, sum_zero fun j hj => ite_eq_right fun h : p.1 = j => nodup.1 (e ▸ h ▸ hj), Nat.add_zero]
        · rw [ite_eq_right e, ih nodup.2 ((List.mem_cons.mp h).resolve_left e), Nat.zero_add]
    rw [List.map_cons, List.sum_cons, ← paidInto_sum x nodup fun q hq => all q (List.mem_cons_of_mem _ hq), ← one nodup (all p List.mem_cons_self), ← sum_add]
    refine sum_congr fun k _ => ?_
    simp only [paidInto, List.map_cons, List.sum_cons]
    by_cases h1 : p.1 = k
    · subst h1; split <;> simp
    · simp [h1]

/-! ## Rows that were laid -/

/-- Of the rows with these ids, and of all others. -/
theorem inRows_split (x : Rows.Asset) {l : LaidRows} (nodup : (l.map Prod.fst).Nodup) : ∀ {ps : LaidRows}, (ps.map Prod.fst).Nodup → (∀ p ∈ ps, l.lookup p.1 = some p.2) →
    inRows ps x + inRows (l.filter fun r => r.1 ∉ ps.map Prod.fst) x = inRows l x := by
  have one : ∀ {l : LaidRows} {p : Digest32 × Rows.Row}, (l.map Prod.fst).Nodup → l.lookup p.1 = some p.2 →
      (if p.2.what = x then p.2.n else 0) + inRows (l.filter fun r => r.1 ≠ p.1) x = inRows l x := by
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
theorem inRows_full (l : LaidRows) (x) : inRows (l.filter fun r => 0 < r.2.n) x = inRows l x := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.filter_cons]
    split <;> simp only [inRows, List.map_cons, List.sum_cons] at ih ⊢
    · rw [ih]
    · rename_i h
      have : r.2.n = 0 := by simpa using h
      rw [ih, this]; simp
theorem inRows_append (l m : LaidRows) (x) : inRows (l ++ m) x = inRows l x + inRows m x := by simp [inRows]

/-! ## The deal -/

/-- That the takes rest on rows that are there. -/
structure Loads (l : Ledgered) (b : IntentBody) (a : Accounts) (laid : LaidRows) (ts : List Go) (rows : Rows.State) : Prop where
  length : rows.length = b.sources.length
  row : ∀ {i : Nat} {s : RowSource}, b.sources[i]? = some s → ∃ r, rows[i]? = some r ∧ loadRow l b a laid s = .ok r
  back : ∀ t ∈ ts, checkReturn l.definitions rows t = .ok ()
theorem loadRows_ok {l b a laid ts rows} (h : loadRows l b a laid ts = .ok rows) : Loads l b a laid ts rows := by
  simp only [loadRows, bind_ok, Except.ok.injEq] at h
  obtain ⟨m, hm, _, back, rfl⟩ := h
  exact ⟨collect_length hm, collect_get hm, each_ok.mp back⟩

theorem unmade_ok {l b x r} (h : unmade l b x = .ok r) : ∃ n, r = Rows.plain (placeOf (assetPrincipal x.resourceId)) (assetOf x.what) n := by
  simp only [unmade, bind_ok, Except.ok.injEq] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact ⟨_, rfl⟩

/-- Whether a take is of this asset. -/
def isOf (rows : Rows.State) (x : Rows.Asset) (t : Go) : Bool := (rows[t.row]?).any (·.what = x)
/-- How much takes make of an asset, and how much they destroy. -/
def mintedOf (x : Rows.Asset) (ts : List Go) : Nat := (ts.map fun t => if t.mints.any (assetOf ·.what = x) then t.amount.val else 0).sum
def burnedOf (x : Rows.Asset) (ts : List Go) : Nat := (ts.map fun t => match t.to_ with | .supply y => if assetOf y.what = x then t.amount.val else 0 | .one _ => 0).sum

def Dest.isOne : Dest → Bool | .one _ => true | .supply _ => false
def isBalance : RowSource → Bool | .balance _ => true | _ => false
def isRow : RowSource → Bool | .row _ => true | _ => false

theorem takenFrom_law (i : Nat) (ts : List Go) : takenFrom i (ts.map (·.law)) = (ts.map fun t => if t.row = i then t.amount.val else 0).sum := by
  simp only [takenFrom, Rows.all, List.map_map]; rfl

section deal
variable {b : IntentBody} {l : Ledgered} {a : Accounts} {laid : LaidRows} {ts : List Go} {rows after : Rows.State}

/-- What a deal takes out of an account is taken from the one row that is that account. -/
theorem takenOut_le (loads : Loads l b a laid ts rows) (once : b.sources.Nodup)
    (most : ∀ (i : Nat) (r : Rows.Row), rows[i]? = some r → takenFrom i (ts.map (·.law)) ≤ r.n) (k : AccountKey) : takenOut b ts k ≤ balanceOf a k := by
  have each_ : ∀ t : Go, paidInto (t.drawn b) k = if b.sources[t.row]? = some (.balance k) then t.amount.val else 0 := by
    intro t
    unfold Go.drawn
    split
    · rename_i j e
      by_cases h : j = k <;> simp [paidInto, e, h]
    · rename_i no
      rw [ite_eq_right fun e => no k e]; rfl
  have sums : ∀ ts : List Go, takenOut b ts k = (ts.map fun t => if b.sources[t.row]? = some (.balance k) then t.amount.val else 0).sum := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.map_cons, List.sum_cons, ← ih, ← each_ t]
      simp [takenOut, paidInto]
  rw [sums]
  by_cases there : ∃ i : Nat, b.sources[i]? = some (RowSource.balance k)
  · obtain ⟨i, hi⟩ := there
    obtain ⟨r, hr, e⟩ := loads.row hi
    simp only [loadRow, Except.ok.injEq] at e
    have := most i r hr
    rw [takenFrom_law, ← e] at this
    refine Nat.le_trans (Nat.le_of_eq (sum_congr fun t _ => ?_)) this
    by_cases h : t.row = i
    · rw [ite_eq_left h, h, ite_eq_left hi]
    · rw [ite_eq_right h, ite_eq_right]
      intro e
      have hj := (List.getElem?_eq_some_iff.mp e).1
      have := (once.getElem?_inj hj).mp (e.trans hi.symm)
      exact h this
  · rw [sum_zero fun t _ => ite_eq_right fun e => there ⟨_, e⟩]; exact Nat.zero_le _

/-- **Accounts** lose what is taken out of them and gain what comes free. -/
theorem accounts_books (tidy : Tidy a) (loads : Loads l b a laid ts rows) (once : b.sources.Nodup) (wide : ∀ r ∈ rows, r.what < 2 ^ 256)
    (most : ∀ (i : Nat) (r : Rows.Row), rows[i]? = some r → takenFrom i (ts.map (·.law)) ≤ r.n) (x : Rows.Asset) :
    Tidy (settleAccounts a b rows ts) ∧
    (∀ k, balanceOf (settleAccounts a b rows ts) k + takenOut b ts k = balanceOf a k + paidIn rows ts k) ∧
    inAccounts (settleAccounts a b rows ts) x + (ts.map fun t => if (b.sources[t.row]?).any isBalance ∧ isOf rows x t then t.amount.val else 0).sum =
      inAccounts a x + (ts.map fun t => if isOf rows x t ∧ t.laid.isNone ∧ t.to_.isOne then t.amount.val else 0).sum := by
  have pays : ∀ {ps : List (AccountKey × Nat)} {k : AccountKey}, k ∉ ps.map Prod.fst → paidInto ps k = 0 := fun h =>
    sum_zero fun p hp => ite_eq_right fun e => h (by rw [← e]; exact List.mem_map_of_mem hp)
  have mem : ∀ k, k ∈ touchedAccounts b rows ts ↔ k ∈ (ts.flatMap (·.drawn b)).map Prod.fst ∨ k ∈ (ts.flatMap (·.credits rows)).map Prod.fst := by
    intro k
    simp only [touchedAccounts, List.mem_eraseDups, List.mem_flatMap, List.map_append, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨t, ht, ⟨p, hp, e⟩ | ⟨p, hp, e⟩⟩
      · exact .inl ⟨p, ⟨t, ht, hp⟩, e⟩
      · exact .inr ⟨p, ⟨t, ht, hp⟩, e⟩
    · rintro (⟨p, ⟨t, ht, hp⟩, e⟩ | ⟨p, ⟨t, ht, hp⟩, e⟩)
      · exact ⟨t, ht, .inl ⟨p, hp, e⟩⟩
      · exact ⟨t, ht, .inr ⟨p, hp, e⟩⟩
  have less := takenOut_le loads once most
  have nodup : (touchedAccounts b rows ts).Nodup := nodup_eraseDups _
  obtain ⟨tidy', all, sum⟩ := setBalances (f := fun k => balanceOf a k - takenOut b ts k + paidIn rows ts k) x nodup tidy
  refine ⟨tidy', fun k => ?_, ?_⟩
  · unfold settleAccounts
    rw [all k]
    by_cases h : k ∈ touchedAccounts b rows ts
    · rw [ite_eq_left h]; have := less k; omega
    · rw [ite_eq_right h]
      rw [mem, not_or] at h
      rw [takenOut, paidIn, pays h.1, pays h.2]
  · have flat : ∀ (g : Go → List (AccountKey × Nat)) (n : AccountKey × Nat → Nat) (ts : List Go), ((ts.flatMap g).map n).sum = (ts.map fun t => ((g t).map n).sum).sum := by
      intro g n ts
      induction ts with
      | nil => rfl
      | cons t ts ih => simp [ih]
    have out := paidInto_sum x nodup (ps := ts.flatMap (·.drawn b)) fun p hp => (mem _).mpr (.inl (List.mem_map_of_mem hp))
    have into := paidInto_sum x nodup (ps := ts.flatMap (·.credits rows)) fun p hp => (mem _).mpr (.inr (List.mem_map_of_mem hp))
    rw [flat] at out into
    have split_ : ((touchedAccounts b rows ts).map fun k => if assetOf k.2 = x then balanceOf a k - takenOut b ts k + paidIn rows ts k else 0).sum +
        ((touchedAccounts b rows ts).map fun k => if assetOf k.2 = x then takenOut b ts k else 0).sum =
        ((touchedAccounts b rows ts).map fun k => if assetOf k.2 = x then balanceOf a k else 0).sum +
        ((touchedAccounts b rows ts).map fun k => if assetOf k.2 = x then paidIn rows ts k else 0).sum := by
      rw [← sum_add, ← sum_add]
      refine sum_congr fun k _ => ?_
      have := less k
      split <;> omega
    have drawn : (ts.map fun t => ((t.drawn b).map fun p => if assetOf p.1.2 = x then p.2 else 0).sum) =
        ts.map fun t => if (b.sources[t.row]?).any isBalance ∧ isOf rows x t then t.amount.val else 0 := by
      refine List.map_congr_left fun t _ => ?_
      unfold Go.drawn
      split
      · rename_i k e
        obtain ⟨r, hr, q⟩ := loads.row e
        simp only [loadRow, Except.ok.injEq] at q
        simp [e, isBalance, isOf, hr, ← q, Rows.plain]
      · rename_i no
        rw [ite_eq_right]; · rfl
        rintro ⟨h, _⟩
        cases e : b.sources[t.row]? with
        | none => simp [e] at h
        | some s => cases s with
          | balance k => exact no k e
          | _ => simp [e, isBalance] at h
    have credited : (ts.map fun t => ((t.credits rows).map fun p => if assetOf p.1.2 = x then p.2 else 0).sum) =
        ts.map fun t => if isOf rows x t ∧ t.laid.isNone ∧ t.to_.isOne then t.amount.val else 0 := by
      refine List.map_congr_left fun t _ => ?_
      unfold Go.credits
      cases hr : rows[t.row]? with
      | none => simp [isOf, hr]
      | some r =>
        have w := wide r (List.mem_of_getElem? hr)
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

/-- **Laid rows** lose what is taken out of them and gain what is laid. -/
theorem rows_books {outs : List VersionedObject} {tx : Digest32} {today : Nat} (nodup : (laid.map Prod.fst).Nodup) (loads : Loads l b a laid (b.gos outs) rows) (once : b.sources.Nodup)
    (small : ∀ t ∈ b.gos outs, t.row < rows.length) (done_ : Rows.moves today rows ((b.gos outs).map (·.law)) = some after) (x : Rows.Asset) :
    inRows (settleRows laid b tx after) x + ((b.gos outs).map fun t => if (b.sources[t.row]?).any isRow ∧ isOf rows x t then t.amount.val else 0).sum =
      inRows laid x + ((b.gos outs).map fun t => if isOf rows x t ∧ t.laid.isSome then t.amount.val else 0).sum := by
  obtain ⟨is, most⟩ := Rows.moves_is (x := []) (s := rows) (ts := (b.gos outs).map (·.law)) (fun t ht => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht; exact small g hg) (by simpa using done_)
  simp only [List.append_nil] at is
  generalize hL : (b.gos outs).map (·.law) = L at is most
  -- The rows it took from
  have zips : b.sources.zip after = ((b.sources.zip rows).zipIdx).map fun q => (q.1.1, Rows.left L (q.1.2, q.2)) := by
    rw [is, ← List.append_nil b.sources, List.zip_append (by simp [loads.length]), List.zip_nil_left, List.append_nil, List.append_nil]
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map, List.getElem?_zipIdx, List.zip, List.getElem?_zipWith]
    cases b.sources[i]? <;> cases rows[i]? <;> simp
  have ids := lying_ids (b.sources.zip rows) (fun q => Rows.left L (q.1.2, q.2)) 0
  have there : ∀ p ∈ lying (b.sources.zip rows), laid.lookup p.1 = some p.2 := by
    intro p hp
    obtain ⟨⟨s, r⟩, hq, e⟩ := List.mem_filterMap.mp hp
    cases s <;> simp at e
    subst e
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
    obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hi
    obtain ⟨r', h3, h4⟩ := loads.row h1
    rw [h2, Option.some.injEq] at h3
    subst h3
    simp only [loadRow] at h4
    split at h4
    · rename_i e; rw [e]; simpa using h4
    · simp at h4
  have firsts : ((b.sources.zip rows).map Prod.fst).Nodup := by rw [List.map_fst_zip (by simp [loads.length])]; exact once
  have kept := inRows_split x nodup (lying_nodup firsts) there
  let c : RowSource × Rows.Row → Bool := fun p => isRow p.1 && p.2.what = x
  have cut : ∀ (ps : List (RowSource × Rows.Row)) (k : Nat), (∀ i s r, ps[i]? = some (s, r) → takenFrom (k + i) L ≤ r.n) →
      inRows (lying ((ps.zipIdx k).map fun q => (q.1.1, Rows.left L (q.1.2, q.2)))) x + ((ps.zipIdx k).map fun q => if c q.1 then takenFrom q.2 L else 0).sum = inRows (lying ps) x := by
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
        by_cases w : r.what = x <;> simp [lying, inRows, c, isRow, List.zipIdx_cons, Rows.left, w] at this le ⊢ <;> omega
      | _ => simpa [lying, inRows, c, isRow, List.zipIdx_cons] using this
  have cut := cut (b.sources.zip rows) 0 fun i s r h => by rw [Nat.zero_add]; exact most i r (List.getElem?_zip_eq_some.mp h).2
  have taken := Rows.by_rows c L (b.sources.zip rows) 0 fun _ _ => Nat.zero_le _
  rw [taken] at cut
  have same : (L.map fun t => if ((b.sources.zip rows)[t.row - 0]?).any c then t.n else 0) =
      (b.gos outs).map fun t => if (b.sources[t.row]?).any isRow ∧ isOf rows x t then t.amount.val else 0 := by
    rw [← hL, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    have h1 := small t ht
    have h2 : t.row < b.sources.length := loads.length ▸ h1
    have both : (b.sources.zip rows)[t.row]? = some (b.sources[t.row], rows[t.row]) := List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h1⟩
    simp [Go.law, c, isOf, h1, h2, both]
  rw [same] at cut
  -- Those it leaves
  have new : ∀ (us : List RowTake) (k : Nat), inRows (((us.zipIdx k).zip ((us.map fun t => (t.go b outs).law).map fun t => Rows.laid today t (rows[t.row]?.getD (Rows.plain 0 0 0)))).filterMap
      fun ((t, i), r) => if t.laid.isSome then some (rowId tx i, r) else none) x =
      ((us.map (·.go b outs)).map fun t => if (rows[t.row]?.getD (Rows.plain 0 0 0)).what = x ∧ t.laid.isSome then t.amount.val else 0).sum := by
    intro us
    induction us with
    | nil => intro k; rfl
    | cons u us ih =>
      intro k
      have := ih (k + 1)
      cases hl : u.laid <;> simp [inRows, List.zipIdx_cons, RowTake.go, Go.law, hl] at this ⊢ <;> omega
  have drops : after.drop b.sources.length = L.map fun t => Rows.laid today t (rows[t.row]?.getD (Rows.plain 0 0 0)) := by
    rw [is, List.drop_left' (by simp [loads.length])]
  have new := new b.takes 0
  have as_ : (b.takes.map fun t => (t.go b outs).law) = L := by rw [← hL]; simp [IntentBody.gos]
  rw [as_, ← drops] at new
  have news : (((b.takes.map (·.go b outs)).map fun t => if (rows[t.row]?.getD (Rows.plain 0 0 0)).what = x ∧ t.laid.isSome then t.amount.val else 0)) =
      (b.gos outs).map fun t => if isOf rows x t ∧ t.laid.isSome then t.amount.val else 0 := by
    refine List.map_congr_left fun t ht => ?_
    simp [isOf, List.getElem?_eq_getElem (small t ht)]
  rw [news] at new
  have whole : settleRows laid b tx after = (lying (b.sources.zip after) ++ (b.takes.zipIdx.zip (after.drop b.sources.length)).filterMap
      fun ((t, i), r) => if t.laid.isSome then some (rowId tx i, r) else none).filter (fun r => 0 < r.2.n) ++ laid.filter fun r => r.1 ∉ (lying (b.sources.zip after)).map Prod.fst := rfl
  rw [whole, inRows_append, inRows_full, inRows_append, new, zips, ids]
  omega

/-- **Nothing is made and nothing is lost.** What lies in accounts and in rows afterwards is what lay there, with what the
    takes make and without what they destroy: of every asset, to the unit. -/
theorem deal_books {outs : List VersionedObject} {tx : Digest32} {ms : Nat} (tidy : Tidy a) (nodup : (laid.map Prod.fst).Nodup) (wide : ∀ r ∈ rows, r.what < 2 ^ 256)
    (shapes : checkRowShapes b = .ok ()) (load : loadRows l b a laid (b.gos outs) = .ok rows) (dealt : deal ms b rows (b.gos outs) = .ok after) (x : Rows.Asset) :
    inAccounts (settleAccounts a b rows (b.gos outs)) x + inRows (settleRows laid b tx after) x + burnedOf x (b.gos outs) =
      inAccounts a x + inRows laid x + mintedOf x (b.gos outs) := by
  have loads := loadRows_ok load
  simp only [checkRowShapes, require_ok] at shapes
  obtain ⟨once, shape, _⟩ := shapes
  have shape : ∀ t ∈ b.gos outs, t.row < rows.length ∧ (∀ y, t.to_ = .supply y → t.laid = none ∧ t.mints = none) := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    obtain ⟨_, _, small, to_, _⟩ := shape u hu
    refine ⟨loads.length ▸ small, fun y e => ?_⟩
    cases h : u.to_ with
    | supply z =>
      rw [h] at to_
      refine ⟨by simp [RowTake.go, to_.1], ?_⟩
      simp only [RowTake.go]
      split
      · rename_i y e; exact absurd ⟨y, e⟩ to_.2
      · rfl
    | _ => simp [RowTake.go, h] at e
  obtain ⟨_, ok⟩ := deal_is_ok dealt
  have most := (Rows.moves_is (x := []) (s := rows) (ts := (b.gos outs).map (·.law)) (fun t ht => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht; exact (shape g hg).1) (by simpa using ok.done_)).2
  have one := (accounts_books tidy loads once wide most x).2.2
  have two := rows_books (tx := tx) nodup loads once (fun t ht => (shape t ht).1) ok.done_ x
  -- Each take leaves one place and comes to one
  have takes : ((b.gos outs).map fun t => if (b.sources[t.row]?).any isBalance ∧ isOf rows x t then t.amount.val else 0).sum +
      ((b.gos outs).map fun t => if (b.sources[t.row]?).any isRow ∧ isOf rows x t then t.amount.val else 0).sum + mintedOf x (b.gos outs) =
      ((b.gos outs).map fun t => if isOf rows x t ∧ t.laid.isNone ∧ t.to_.isOne then t.amount.val else 0).sum +
      ((b.gos outs).map fun t => if isOf rows x t ∧ t.laid.isSome then t.amount.val else 0).sum + burnedOf x (b.gos outs) := by
    simp only [mintedOf, burnedOf, ← sum_add]
    refine sum_congr fun t ht => ?_
    obtain ⟨small, back⟩ := shape t ht
    have h2 : t.row < b.sources.length := loads.length ▸ small
    obtain ⟨r, hr, e⟩ := loads.row (List.getElem?_eq_getElem h2)
    have mints : t.mints = match b.sources[t.row]? with | some (.supply y) => some y | _ => none := by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht; rfl
    have returned := loads.back t ht
    rw [List.getElem?_eq_getElem h2] at mints
    have made : (if (b.sources[t.row]?).any isBalance ∧ isOf rows x t then t.amount.val else 0) + (if (b.sources[t.row]?).any isRow ∧ isOf rows x t then t.amount.val else 0) +
        (if t.mints.any (assetOf ·.what = x) then t.amount.val else 0) = if r.what = x then t.amount.val else 0 := by
      rw [List.getElem?_eq_getElem h2, mints]
      cases hs : b.sources[t.row] with
      | balance k => simp [isBalance, isRow, isOf, hr]
      | row id => simp [isBalance, isRow, isOf, hr]
      | supply y =>
        rw [hs] at e
        obtain ⟨n, rfl⟩ := unmade_ok e
        by_cases w : assetOf y.what = x <;> simp [isBalance, isRow, Rows.plain, w]
    rw [made]
    cases ht : t.to_ with
    | one p => cases hl : t.laid <;> simp [isOf, hr, Dest.isOne]
    | supply y =>
      obtain ⟨hl, _⟩ := back y ht
      simp only [checkReturn, ht, bind_ok, require_ok, hr] at returned
      obtain ⟨_, _, w⟩ := returned
      have w := w r rfl
      simp [hl, isOf, hr, Dest.isOne, w]
  omega

end deal

end ChronologLedger

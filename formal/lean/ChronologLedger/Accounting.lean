import ChronologLedger.Accounts

/-!
# Nothing is made and nothing is lost

All there is of an asset lies in accounts. A transition changes that sum by what it makes and what it destroys, to the unit
(`deal_books`). `Strike.nothing_is_made` says the same of the lots of one deal; here it is said of what the ledger writes into its
tables afterwards.
-/

namespace ChronologLedger

/-- What all accounts hold of the assets `P`. -/
def inAccounts (a : Accounts) (P : Strike.Asset → Bool) : Nat := (a.map fun r => if P (assetOf r.1.2) then r.2 else 0).sum

theorem sum_add (f g : α → Nat) (l : List α) : (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega
theorem sum_zero {f : α → Nat} {l : List α} (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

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

private theorem without (P : Strike.Asset → Bool) (k : AccountKey) : ∀ {a : Accounts}, (a.map Prod.fst).Nodup →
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
theorem setBalance_sum {a : Accounts} (tidy : Tidy a) (k : AccountKey) (n : Nat) (P : Strike.Asset → Bool) :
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
theorem setBalances {f : AccountKey → Nat} (P : Strike.Asset → Bool) : ∀ {ks : List AccountKey} {a : Accounts}, ks.Nodup → Tidy a →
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
theorem paidInto_sum (P : Strike.Asset → Bool) : ∀ {ps : List (AccountKey × Nat)} {ks : List AccountKey}, ks.Nodup → (∀ p ∈ ps, p.1 ∈ ks) →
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

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α} {v : β} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; rw [eq_of_beq e, ← Option.some.inj h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-! ## The deal -/

/-- That gives rest on lots that are there: whoever they are of, the kernel has seen to this before there is a deal. -/
structure Rests (l : Ledgered) (a : Accounts) (sources : List Source) (lots : Strike.State) (gs : List Give) : Prop where
  once : sources.Nodup
  length : lots.length = sources.length
  lot : ∀ {i : Nat} {x : Source}, sources[i]? = some x → ∃ q, lots[i]? = some q ∧ loadSource l a x = .ok q
  small : ∀ g ∈ gs, g.from_ < lots.length
  pos : ∀ g ∈ gs, 0 < g.amount.val
  /-- What goes back to a supply is just destroyed: it was there, and it is of that supply. -/
  back : ∀ g ∈ gs, ∀ y, g.to_ = .supply y → mintsOf sources g.from_ = none ∧ ∀ q ∈ lots[g.from_]?, q.what = assetOf y.what
theorem loadSources_ok {l sources a gs lots} (h : loadSources l sources a gs = .ok lots) :
    lots.length = sources.length ∧ (∀ {i : Nat} {x : Source}, sources[i]? = some x → ∃ q, lots[i]? = some q ∧ loadSource l a x = .ok q) ∧
    ∀ g ∈ gs, checkGone l.definitions lots g = .ok () := by
  simp only [loadSources, bind_ok, Except.ok.injEq] at h
  obtain ⟨m, hm, _, back, rfl⟩ := h
  exact ⟨collect_length hm, collect_get hm, each_ok.mp back⟩

theorem unmade_ok {l x q} (h : unmade l x = .ok q) : ∃ n, q = ⟨placeOf (assetPrincipal x.resourceId), assetOf x.what, n⟩ := by
  simp only [unmade, bind_ok, Except.ok.injEq] at h
  obtain ⟨_, _, rfl⟩ := h
  exact ⟨_, rfl⟩

/-- Whether a give is of one of these assets. -/
def isOf (lots : Strike.State) (P : Strike.Asset → Bool) (g : Give) : Bool := (lots[g.from_]?).any (P ·.what)
/-- How much gives make of these assets, and how much they destroy. -/
def mintedOf (P : Strike.Asset → Bool) (sources : List Source) (gs : List Give) : Nat :=
  (gs.map fun g => if (mintsOf sources g.from_).any (fun y => P (assetOf y.what)) then g.amount.val else 0).sum
def burnedOf (P : Strike.Asset → Bool) (gs : List Give) : Nat :=
  (gs.map fun g => match g.to_ with | .supply y => if P (assetOf y.what) then g.amount.val else 0 | .account _ => 0).sum

def To.isAccount : To → Bool | .account _ => true | .supply _ => false
def Source.isAccount : Source → Bool | .account _ => true | .supply _ => false

/-- What is taken out of the `i`th. -/
def takenFrom (i : Nat) (gs : List Give) : Nat := Strike.taken i (gs.map (·.law))
theorem takenFrom_sum (i : Nat) (gs : List Give) : takenFrom i gs = (gs.map fun g => if g.from_ = i then g.amount.val else 0).sum := by
  simp only [takenFrom, Strike.taken, Strike.all, List.map_map]; rfl

theorem taken_le {gs : List Give} (g : Give) (hg : g ∈ gs) : g.amount.val ≤ takenFrom g.from_ gs := by
  rw [takenFrom_sum]
  induction gs with
  | nil => cases hg
  | cons u gs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hg with rfl | h
    · simp
    · have := ih h; omega

/-- In a deal that goes through, nothing is given that isn't there. -/
theorem dealt_most {lots after : Strike.State} {ws : List Want} {gs : List Give} (small : ∀ g ∈ gs, g.from_ < lots.length) (dealt : deal lots ws gs = .ok after) :
    ∀ (i : Nat) (q : Strike.Lot), lots[i]? = some q → takenFrom i gs ≤ q.n := by
  obtain ⟨_, ok⟩ := deal_is_ok dealt
  refine (Strike.can fun u hu => ?_).mp ⟨_, ok.done_⟩
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hu
  show (lots[g.from_]?).isSome = true
  rw [List.getElem?_eq_getElem (small g hg)]; rfl

section deal
variable {srcs : List Source} {l : Ledgered} {a : Accounts} {gs : List Give} {lots : Strike.State}

/-- What a deal takes out of an account is taken from the one lot that is that account. -/
theorem takenOut_le (rests : Rests l a srcs lots gs)
    (most : ∀ (i : Nat) (q : Strike.Lot), lots[i]? = some q → takenFrom i gs ≤ q.n) (k : AccountKey) : takenOut srcs gs k ≤ balanceOf a k := by
  have each_ : ∀ g : Give, paidInto (g.drawn srcs) k = if srcs[g.from_]? = some (.account k) then g.amount.val else 0 := by
    intro g
    unfold Give.drawn
    split
    · rename_i j e
      by_cases h : j = k <;> simp [paidInto, e, h]
    · rename_i no
      rw [ite_eq_right fun e => no k e]; rfl
  have sums : ∀ gs : List Give, takenOut srcs gs k = (gs.map fun g => if srcs[g.from_]? = some (.account k) then g.amount.val else 0).sum := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      rw [List.map_cons, List.sum_cons, ← ih, ← each_ g]
      simp [takenOut, paidInto]
  rw [sums]
  by_cases there : ∃ i : Nat, srcs[i]? = some (Source.account k)
  · obtain ⟨i, hi⟩ := there
    obtain ⟨q, hq, e⟩ := rests.lot hi
    simp only [loadSource, Except.ok.injEq] at e
    have := most i q hq
    rw [takenFrom_sum, ← e] at this
    refine Nat.le_trans (Nat.le_of_eq (sum_congr fun g _ => ?_)) this
    by_cases h : g.from_ = i
    · rw [ite_eq_left h, h, ite_eq_left hi]
    · rw [ite_eq_right h, ite_eq_right]
      intro e
      have hj := (List.getElem?_eq_some_iff.mp e).1
      have := (rests.once.getElem?_inj hj).mp (e.trans hi.symm)
      exact h this
  · rw [sum_zero fun g _ => ite_eq_right fun e => there ⟨_, e⟩]; exact Nat.zero_le _

/-- **Accounts** lose what is taken out of them and gain what comes to them. -/
theorem accounts_books (tidy : Tidy a) (rests : Rests l a srcs lots gs) (wide : ∀ g ∈ gs, ∀ q ∈ lots[g.from_]?, q.what < 2 ^ 256)
    (most : ∀ (i : Nat) (q : Strike.Lot), lots[i]? = some q → takenFrom i gs ≤ q.n) (P : Strike.Asset → Bool) :
    Tidy (settleAccounts a srcs lots gs) ∧
    (∀ k, balanceOf (settleAccounts a srcs lots gs) k + takenOut srcs gs k = balanceOf a k + paidIn lots gs k) ∧
    inAccounts (settleAccounts a srcs lots gs) P + (gs.map fun g => if (srcs[g.from_]?).any Source.isAccount ∧ isOf lots P g then g.amount.val else 0).sum =
      inAccounts a P + (gs.map fun g => if isOf lots P g ∧ g.to_.isAccount then g.amount.val else 0).sum := by
  have pays : ∀ {ps : List (AccountKey × Nat)} {k : AccountKey}, k ∉ ps.map Prod.fst → paidInto ps k = 0 := fun h =>
    sum_zero fun p hp => ite_eq_right fun e => h (by rw [← e]; exact List.mem_map_of_mem hp)
  have mem : ∀ k, k ∈ touchedAccounts srcs lots gs ↔ k ∈ (gs.flatMap (·.drawn srcs)).map Prod.fst ∨ k ∈ (gs.flatMap (·.credits lots)).map Prod.fst := by
    intro k
    simp only [touchedAccounts, List.mem_eraseDups, List.mem_flatMap, List.map_append, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨g, hg, ⟨p, hp, e⟩ | ⟨p, hp, e⟩⟩
      · exact .inl ⟨p, ⟨g, hg, hp⟩, e⟩
      · exact .inr ⟨p, ⟨g, hg, hp⟩, e⟩
    · rintro (⟨p, ⟨g, hg, hp⟩, e⟩ | ⟨p, ⟨g, hg, hp⟩, e⟩)
      · exact ⟨g, hg, .inl ⟨p, hp, e⟩⟩
      · exact ⟨g, hg, .inr ⟨p, hp, e⟩⟩
  have less := takenOut_le rests most
  have nodup : (touchedAccounts srcs lots gs).Nodup := nodup_eraseDups _
  obtain ⟨tidy', all, sum⟩ := setBalances (f := fun k => balanceOf a k - takenOut srcs gs k + paidIn lots gs k) P nodup tidy
  refine ⟨tidy', fun k => ?_, ?_⟩
  · unfold settleAccounts
    rw [all k]
    by_cases h : k ∈ touchedAccounts srcs lots gs
    · rw [ite_eq_left h]; have := less k; omega
    · rw [ite_eq_right h]
      rw [mem, not_or] at h
      rw [takenOut, paidIn, pays h.1, pays h.2]
  · have flat : ∀ (f : Give → List (AccountKey × Nat)) (n : AccountKey × Nat → Nat) (gs : List Give), ((gs.flatMap f).map n).sum = (gs.map fun g => ((f g).map n).sum).sum := by
      intro f n gs
      induction gs with
      | nil => rfl
      | cons g gs ih => simp [ih]
    have out := paidInto_sum P nodup (ps := gs.flatMap (·.drawn srcs)) fun p hp => (mem _).mpr (.inl (List.mem_map_of_mem hp))
    have into := paidInto_sum P nodup (ps := gs.flatMap (·.credits lots)) fun p hp => (mem _).mpr (.inr (List.mem_map_of_mem hp))
    rw [flat] at out into
    have split_ : ((touchedAccounts srcs lots gs).map fun k => if P (assetOf k.2) then balanceOf a k - takenOut srcs gs k + paidIn lots gs k else 0).sum +
        ((touchedAccounts srcs lots gs).map fun k => if P (assetOf k.2) then takenOut srcs gs k else 0).sum =
        ((touchedAccounts srcs lots gs).map fun k => if P (assetOf k.2) then balanceOf a k else 0).sum +
        ((touchedAccounts srcs lots gs).map fun k => if P (assetOf k.2) then paidIn lots gs k else 0).sum := by
      rw [← sum_add, ← sum_add]
      refine sum_congr fun k _ => ?_
      have := less k
      split <;> omega
    have drawn : (gs.map fun g => ((g.drawn srcs).map fun p => if P (assetOf p.1.2) then p.2 else 0).sum) =
        gs.map fun g => if (srcs[g.from_]?).any Source.isAccount ∧ isOf lots P g then g.amount.val else 0 := by
      refine List.map_congr_left fun g _ => ?_
      unfold Give.drawn
      split
      · rename_i k e
        obtain ⟨q, hq, h⟩ := rests.lot e
        simp only [loadSource, Except.ok.injEq] at h
        simp [e, Source.isAccount, isOf, hq, ← h]
      · rename_i no
        rw [ite_eq_right]; · rfl
        rintro ⟨h, _⟩
        cases e : srcs[g.from_]? with
        | none => simp [e] at h
        | some x => cases x with
          | account k => exact no k e
          | supply y => simp [e, Source.isAccount] at h
    have credited : (gs.map fun g => ((g.credits lots).map fun p => if P (assetOf p.1.2) then p.2 else 0).sum) =
        gs.map fun g => if isOf lots P g ∧ g.to_.isAccount then g.amount.val else 0 := by
      refine List.map_congr_left fun g hg => ?_
      unfold Give.credits
      cases hq : lots[g.from_]? with
      | none => simp [isOf, hq]
      | some q =>
        have w := wide g hg q hq
        have same : assetOf (resourceOf q.what) = q.what := by
          rw [assetOf, resourceOf, fromBigEndian_bigEndian]; exact Nat.mod_eq_of_lt (by simpa using w)
        cases h : g.to_ <;> simp [isOf, hq, To.isAccount, same]
    rw [drawn] at out
    rw [credited] at into
    simp only [settleAccounts, takenOut, paidIn] at sum split_ ⊢
    omega

/-- **Nothing is made and nothing is lost.** What lies in accounts afterwards is what lay there, with what the gives make and
    without what they destroy: of any assets, to the unit. -/
theorem deal_books {after : Strike.State} {ws : List Want} (tidy : Tidy a) (wide : ∀ g ∈ gs, ∀ q ∈ lots[g.from_]?, q.what < 2 ^ 256)
    (rests : Rests l a srcs lots gs) (dealt : deal lots ws gs = .ok after) (P : Strike.Asset → Bool) :
    inAccounts (settleAccounts a srcs lots gs) P + burnedOf P gs = inAccounts a P + mintedOf P srcs gs := by
  have one := (accounts_books tidy rests wide (dealt_most rests.small dealt) P).2.2
  -- Each give leaves one place and comes to one
  have gives : (gs.map fun g => if (srcs[g.from_]?).any Source.isAccount ∧ isOf lots P g then g.amount.val else 0).sum + mintedOf P srcs gs =
      (gs.map fun g => if isOf lots P g ∧ g.to_.isAccount then g.amount.val else 0).sum + burnedOf P gs := by
    simp only [mintedOf, burnedOf, ← sum_add]
    refine sum_congr fun g hg => ?_
    have h2 : g.from_ < srcs.length := rests.length ▸ rests.small g hg
    obtain ⟨q, hq, e⟩ := rests.lot (List.getElem?_eq_getElem h2)
    have made : (if (srcs[g.from_]?).any Source.isAccount ∧ isOf lots P g then g.amount.val else 0) +
        (if (mintsOf srcs g.from_).any (fun y => P (assetOf y.what)) then g.amount.val else 0) = if P q.what then g.amount.val else 0 := by
      rw [mintsOf, List.getElem?_eq_getElem h2]
      cases hs : srcs[g.from_] with
      | account k => simp [Source.isAccount, isOf, hq, Source.supply?]
      | supply y =>
        rw [hs] at e
        obtain ⟨n, rfl⟩ := unmade_ok e
        by_cases w : P (assetOf y.what) = true <;> simp [Source.isAccount, Source.supply?, w]
    rw [made]
    cases to_ : g.to_ with
    | account p => simp [isOf, hq, To.isAccount]
    | supply y =>
      have w := (rests.back g hg y to_).2 q hq
      simp [isOf, hq, To.isAccount, w]
  omega

end deal

end ChronologLedger

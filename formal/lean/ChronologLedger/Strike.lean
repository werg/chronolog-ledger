/-! # Gives and wants: an account says by its own word what leaves it (`crates/book/src/gives.rs`)

A **lot**: so much of something lies where a deal gives from, and is somebody's. A **deal**: gives out of lots, said by those who sign and by the accounts that
are asked, and what somebody has to get. All together are carried out, or none. Programs see the gives and answer. -/
namespace Strike
abbrev Place := Nat
abbrev Asset := Nat
structure Lot where
  owner : Place
  what : Asset
  n : Nat
deriving DecidableEq, Repr
structure Give where
  from_ : Nat
  to : Place
  n : Nat
  /-- Whether it is theirs already, by the word of who gives it: then it pays for nothing that is asked for them. -/
  owed : Bool := false
deriving DecidableEq, Repr
abbrev State := List Lot

/-- Whether a give pays for what is asked for whoever gets it: not what comes out of their own account, nor what is theirs already. Else somebody could pay
with what they take back, or with what was theirs. -/
def counts (l : Lot) (g : Give) : Bool := decide (g.to ≠ l.owner) && !g.owed
def all (f : Give → Nat) (gs : List Give) : Nat := (gs.map f).sum

/-- What one give pays `p`. -/
def pay1 (s : State) (p : Place) (a : Asset) (g : Give) : Nat :=
  match s[g.from_]? with | some l => if g.to = p ∧ l.what = a ∧ counts l g = true then g.n else 0 | none => 0
/-- What one give brings `p` that was theirs already. -/
def owed1 (s : State) (p : Place) (a : Asset) (g : Give) : Nat :=
  match s[g.from_]? with | some l => if g.to = p ∧ l.owner ≠ p ∧ l.what = a ∧ g.owed = true then g.n else 0 | none => 0
/-- What one give brings `p` from others, and what it takes from them to others. -/
def in1 (s : State) (p : Place) (a : Asset) (g : Give) : Nat :=
  match s[g.from_]? with | some l => if g.to = p ∧ l.owner ≠ p ∧ l.what = a then g.n else 0 | none => 0
def out1 (s : State) (p : Place) (a : Asset) (g : Give) : Nat :=
  match s[g.from_]? with | some l => if g.to ≠ p ∧ l.owner = p ∧ l.what = a then g.n else 0 | none => 0
def earned (s p a gs) := all (in1 s p a) gs
def paid (s p a gs) := all (pay1 s p a) gs
def gone (s p a gs) := all (out1 s p a) gs
def owedTo (s p a gs) := all (owed1 s p a) gs

/-- One give. What is given belongs to whom it goes. -/
def move (s : State) (g : Give) : Option State :=
  match s[g.from_]? with
  | some l => if g.n ≤ l.n then some (s.set g.from_ { l with n := l.n - g.n } ++ [⟨g.to, l.what, g.n⟩]) else none
  | none => none
def moves : State → List Give → Option State
  | s, [] => some s
  | s, g :: gs => match move s g with | some s' => moves s' gs | none => none

/-- **The kernel's whole check.** `said`: who signed and which accounts were asked. `wants`: what somebody must get. -/
structure Ok (s : State) (said : List Place) (wants : Place → Asset → Nat) (gs : List Give) (s' : State) : Prop where
  allowed : ∀ g ∈ gs, ∃ l, s[g.from_]? = some l ∧ l.owner ∈ said
  /-- One line for everybody: all that is wanted for them, from others. -/
  paid : ∀ p a, wants p a ≤ paid s p a gs
  done_ : moves s gs = some s'

def have_ (s : State) (p : Place) (a : Asset) : Nat := (s.map fun l => if l.owner = p ∧ l.what = a then l.n else 0).sum
def total (s : State) (a : Asset) : Nat := (s.map fun l => if l.what = a then l.n else 0).sum

/-! ## Laws for every program that will ever be submitted: they speak of any gives, whoever says them and why -/
theorem sum_set (f : Lot → Nat) (x l : Lot) : ∀ (ls : List Lot) (i : Nat), ls[i]? = some l →
    ((ls.set i x).map f).sum + f l = (ls.map f).sum + f x
  | [], _, h => by simp at h
  | y :: ls, 0, h => by simp at h; subst h; simp; omega
  | y :: ls, i + 1, h => by
    have := sum_set f x l ls i (by simpa using h)
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons] at this ⊢; omega

theorem move_total {s s' g} (h : move s g = some s') (a) : total s' a = total s a := by
  unfold move at h
  split at h
  · rename_i l hl
    split at h
    · rename_i le
      simp only [Option.some.injEq] at h; subst h
      have := sum_set (fun l => if l.what = a then l.n else 0) { l with n := l.n - g.n } l s g.from_ hl
      simp only [total, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this ⊢
      split at this <;> simp_all <;> omega
    · simp at h
  · simp at h
/-- **Nothing is made and nothing is lost.** -/
theorem nothing_is_made {s s' gs} (h : moves s gs = some s') (a) : total s' a = total s a := by
  induction gs generalizing s with
  | nil => simp only [moves, Option.some.injEq] at h; rw [h]
  | cons g gs ih =>
    simp only [moves] at h
    split at h
    · rename_i m; rw [ih h, move_total m]
    · simp at h

/-- Everything but the amount of a lot stays as it was. -/
def Alike (l l' : Lot) : Prop := l' = { l with n := l'.n }
instance (l l' : Lot) : Decidable (Alike l l') := inferInstanceAs (Decidable (_ = _))
theorem move_have {s s' g} (h : move s g = some s') (p a) : have_ s' p a + out1 s p a g = have_ s p a + in1 s p a g := by
  unfold move at h
  split at h
  · rename_i l hl
    split at h
    · rename_i le
      simp only [Option.some.injEq] at h; subst h
      have := sum_set (fun l => if l.owner = p ∧ l.what = a then l.n else 0) { l with n := l.n - g.n } l s g.from_ hl
      simp only [have_, out1, in1, hl, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this ⊢
      by_cases h1 : l.owner = p <;> by_cases h2 : g.to = p <;> by_cases h3 : l.what = a <;> simp_all <;> omega
    · simp at h
  · simp at h
theorem move_lots {s s' g} (h : move s g = some s') : ∀ i l, s[i]? = some l → ∃ l', s'[i]? = some l' ∧ Alike l l' ∧ l'.n ≤ l.n ∧ (i ≠ g.from_ → l' = l) := by
  unfold move at h
  split at h
  · rename_i q hq
    split at h
    · simp only [Option.some.injEq] at h; subst h
      intro i l hl
      have hi : i < s.length := (List.getElem?_eq_some_iff.mp hl).1
      rw [List.getElem?_append_left (by simpa using hi)]
      by_cases e : i = g.from_
      · subst e
        rw [hq] at hl
        simp only [Option.some.injEq] at hl; subst hl
        exact ⟨_, List.getElem?_set_self hi, rfl, Nat.sub_le _ _, fun x => absurd rfl x⟩
      · exact ⟨l, by rw [List.getElem?_set_ne (Ne.symm e)]; exact hl, rfl, Nat.le_refl _, fun _ => rfl⟩
    · simp at h
  · simp at h
theorem moves_lots {s s' : State} {gs : List Give} (h : moves s gs = some s') : ∀ (i : Nat) (l : Lot), s[i]? = some l → ∃ l', s'[i]? = some l' ∧ Alike l l' ∧ l'.n ≤ l.n := by
  induction gs generalizing s with
  | nil => simp only [moves, Option.some.injEq] at h; subst h; exact fun i l hl => ⟨l, hl, rfl, Nat.le_refl _⟩
  | cons g gs ih =>
    simp only [moves] at h
    split at h
    · rename_i m
      intro i l hl
      obtain ⟨l1, h1, a1, le1, _⟩ := move_lots m i l hl
      obtain ⟨l2, h2, a2, le2⟩ := ih h i l1 h1
      exact ⟨l2, h2, by rw [Alike, a2, a1], Nat.le_trans le2 le1⟩
    · simp at h

/-- What is read of a lot by a give stays, whatever other gives have gone through before. -/
theorem alike_same {s t : State} {g : Give} (same : ∀ l, s[g.from_]? = some l → ∃ l', t[g.from_]? = some l' ∧ Alike l l') (there : (s[g.from_]?).isSome) (p a) :
    pay1 t p a g = pay1 s p a g ∧ owed1 t p a g = owed1 s p a g ∧ in1 t p a g = in1 s p a g ∧ out1 t p a g = out1 s p a g := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp there
  obtain ⟨l', h1, h2⟩ := same l hl
  have o : l'.owner = l.owner := by rw [h2]
  have w : l'.what = l.what := by rw [h2]
  simp [pay1, owed1, in1, out1, counts, hl, h1, o, w]
theorem same_after {s s' g} (h : move s g = some s') (u : Give) : ∀ l, s[u.from_]? = some l → ∃ l', s'[u.from_]? = some l' ∧ Alike l l' := fun l hl => by
  obtain ⟨l', h1, h2, _⟩ := move_lots h _ l hl; exact ⟨l', h1, h2⟩

/-- What everybody has afterwards, to the unit. -/
theorem all_have {s s' gs} (h : moves s gs = some s') (there : ∀ g ∈ gs, (s[g.from_]?).isSome) (p a) :
    have_ s' p a + gone s p a gs = have_ s p a + earned s p a gs := by
  induction gs generalizing s with
  | nil => simp only [moves, Option.some.injEq] at h; subst h; simp [gone, earned, all]
  | cons g gs ih =>
    simp only [moves] at h
    split at h
    · rename_i s1 m
      have there' : ∀ u ∈ gs, (s1[u.from_]?).isSome := fun u hu => by
        obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (there u (List.mem_cons_of_mem _ hu))
        obtain ⟨l', h1, _⟩ := same_after m u l hl; simp [h1]
      have e := ih h there'
      have m1 := move_have m p a
      have go : gone s1 p a gs = gone s p a gs := congrArg List.sum (List.map_congr_left fun u hu =>
        (alike_same (same_after m u) (there u (List.mem_cons_of_mem _ hu)) p a).2.2.2)
      have ea : earned s1 p a gs = earned s p a gs := congrArg List.sum (List.map_congr_left fun u hu =>
        (alike_same (same_after m u) (there u (List.mem_cons_of_mem _ hu)) p a).2.2.1)
      rw [go, ea] at e
      simp only [gone, earned, all, List.map_cons, List.sum_cons] at e ⊢; omega
    · simp at h

/-- What pays `p` and what was theirs already are together at most what comes to them: one payment serves once. -/
theorem paid_le (s p a) (gs : List Give) : paid s p a gs + owedTo s p a gs ≤ earned s p a gs := by
  have one : ∀ g, pay1 s p a g + owed1 s p a g ≤ in1 s p a g := by
    intro g
    unfold pay1 owed1 in1 counts
    cases s[g.from_]? with
    | none => simp
    | some l =>
      by_cases to : g.to = p
      · subst to
        by_cases own : l.owner = g.to
        · simp [own]
        · have : g.to ≠ l.owner := Ne.symm own
          cases g.owed <;> simp [own, this]
      · simp [to]
  induction gs with
  | nil => simp [paid, owedTo, earned, all]
  | cons g gs ih =>
    simp only [paid, owedTo, earned, all, List.map_cons, List.sum_cons] at ih ⊢
    have := one g; omega

/-- **Everybody is paid:** for all that leaves me I get at least what was wanted for me, from others, and on top of that all that was mine already. So a payout
of mine can't be counted as the price of something else. -/
theorem everybody_is_paid {s said wants gs s'} (k : Ok s said wants gs s') (p a) : have_ s p a + wants p a + owedTo s p a gs ≤ have_ s' p a + gone s p a gs := by
  have e := all_have k.done_ (fun g hg => by obtain ⟨l, hl, _⟩ := k.allowed g hg; simp [hl]) p a
  have le := paid_le s p a gs
  have := k.paid p a
  omega
/-- **Whatever accounts answer and whoever signs: for all that leaves me I get at least what was wanted for me.** -/
theorem nobody_loses {s said wants gs s'} (k : Ok s said wants gs s') (p a) : have_ s p a + wants p a ≤ have_ s' p a + gone s p a gs :=
  Nat.le_trans (Nat.le_add_right _ _) (everybody_is_paid k p a)

/-- **Only by its owner's word:** what is somebody's who said nothing stays exactly as it was. -/
theorem only_by_its_word {s s' : State} {said wants gs} {i : Nat} {l : Lot} (k : Ok s said wants gs s') (hl : s[i]? = some l) (no : l.owner ∉ said) :
    s'[i]? = some l := by
  have ne : ∀ g ∈ gs, g.from_ ≠ i := by
    intro g hg e
    obtain ⟨q, hq, hw⟩ := k.allowed g hg
    rw [e, hl] at hq; cases hq
    exact no hw
  have main : ∀ gs (s s' : State), moves s gs = some s' → (∀ g ∈ gs, g.from_ ≠ i) → s[i]? = some l → s'[i]? = some l := by
    intro gs
    induction gs with
    | nil => intro s s' h _ hl; simp only [moves, Option.some.injEq] at h; rw [← h]; exact hl
    | cons g gs ih =>
      intro s s' h ne hl
      simp only [moves] at h
      split at h
      · rename_i m
        obtain ⟨l', h1, _, _, h4⟩ := move_lots m i l hl
        rw [h4 (Ne.symm (ne g List.mem_cons_self))] at h1
        exact ih _ _ h (fun u hu => ne u (List.mem_cons_of_mem _ hu)) h1
      · simp at h
  exact main gs s s' k.done_ ne hl

/-- Deals to which `p` said nothing, by whomever and with whatever accounts. -/
inductive Others (p : Place) : State → State → Prop
  | none (s) : Others p s s
  | step {s s1 s2 said wants gs} : Others p s s1 → p ∉ said → Ok s1 said wants gs s2 → Others p s s2
/-- **What a program has counted, lies there.** What is mine stays as it is through all the deals of others, and they can only add to it. So a pool that counts
in its own steps never counts more than there is, and what somebody sends it beside them is a gift. -/
theorem counted_lies_there {p : Place} {s s' : State} (o : Others p s s') {i : Nat} {l : Lot} (hl : s[i]? = some l) (mine : l.owner = p) : s'[i]? = some l := by
  induction o with
  | none => exact hl
  | step _ no k ih => exact only_by_its_word k ih (by rw [mine]; exact no)

/-! ## The order doesn't matter: all are asked at once and see the same lots, and only sums count -/
def taken (i : Nat) (gs : List Give) : Nat := all (fun g => if g.from_ = i then g.n else 0) gs
theorem zeros {f : Give → Nat} : ∀ {gs : List Give}, (∀ g ∈ gs, f g = 0) → all f gs = 0 := by
  intro gs
  induction gs with
  | nil => intro _; rfl
  | cons g gs ih =>
    intro h
    simp only [all, List.map_cons, List.sum_cons, h g List.mem_cons_self, Nat.zero_add]
    exact ih fun u hu => h u (List.mem_cons_of_mem _ hu)
/-- Gives go through just when nothing is given that isn't there. -/
theorem can {gs : List Give} : ∀ {s : State}, (∀ g ∈ gs, (s[g.from_]?).isSome) →
    ((∃ s', moves s gs = some s') ↔ ∀ i l, s[i]? = some l → taken i gs ≤ l.n) := by
  induction gs with
  | nil => intro s _; simp [moves, taken, all]
  | cons g gs ih =>
    intro s there
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (there g List.mem_cons_self)
    have cons_ : ∀ i, taken i (g :: gs) = (if g.from_ = i then g.n else 0) + taken i gs := fun i => by simp [taken, all]
    by_cases le : g.n ≤ l.n
    · have m : move s g = some (s.set g.from_ { l with n := l.n - g.n } ++ [⟨g.to, l.what, g.n⟩]) := by simp [move, hl, le]
      simp only [moves, m]
      have th : ∀ u ∈ gs, u.from_ < s.length := fun u hu => by
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (there u (List.mem_cons_of_mem _ hu))
        exact (List.getElem?_eq_some_iff.mp hq).1
      rw [ih (fun u hu => by have := th u hu; simp; omega)]
      have hi0 := (List.getElem?_eq_some_iff.mp hl).1
      constructor
      · intro h i q hq
        have hi := (List.getElem?_eq_some_iff.mp hq).1
        rw [cons_]
        by_cases e : g.from_ = i
        · subst e; rw [hl] at hq; cases hq
          have := h g.from_ { l with n := l.n - g.n } (by rw [List.getElem?_append_left (by simpa using hi0), List.getElem?_set_self hi0])
          simp only at this; simp only [ite_true]; omega
        · have := h i q (by rw [List.getElem?_append_left (by simpa using hi), List.getElem?_set_ne e]; exact hq)
          simp only [e, ite_false]; omega
      · intro h i q hq
        by_cases hi : i < s.length
        · rw [List.getElem?_append_left (by simpa using hi)] at hq
          by_cases e : g.from_ = i
          · subst e; rw [List.getElem?_set_self hi0] at hq
            simp only [Option.some.injEq] at hq; subst hq
            have := h g.from_ l hl; rw [cons_] at this; simp only [ite_true] at this; simp only; omega
          · rw [List.getElem?_set_ne e] at hq
            have := h i q hq; rw [cons_] at this; omega
        · have : taken i gs = 0 := zeros fun u hu => by have := th u hu; rw [ite_eq_right]; omega
          omega
    · constructor
      · rintro ⟨s', h⟩; simp [moves, move, hl, le] at h
      · intro h; have := h g.from_ l hl; rw [cons_] at this; simp only [ite_true] at this; omega
theorem all_perm (f : Give → Nat) {x y : List Give} (h : x.Perm y) : all f x = all f y := (h.map f).sum_nat
/-- **In whatever order they are asked and their answers are put together: all orders are carried out or none, and everybody has the same.** -/
theorem no_order {s said wants x y s'} (h : x.Perm y) (k : Ok s said wants x s') : ∃ s'', Ok s said wants y s'' ∧ ∀ p a, have_ s'' p a = have_ s' p a := by
  have tx : ∀ g ∈ x, (s[g.from_]?).isSome := fun g hg => by obtain ⟨l, hl, _⟩ := k.allowed g hg; simp [hl]
  have ty : ∀ g ∈ y, (s[g.from_]?).isSome := fun g hg => tx g (h.mem_iff.mpr hg)
  obtain ⟨s'', m⟩ := (can ty).mpr fun i l hl => by rw [taken, ← all_perm _ h]; exact (can tx).mp ⟨_, k.done_⟩ i l hl
  refine ⟨s'', ⟨fun g hg => k.allowed g (h.mem_iff.mpr hg), fun p a => ?_, m⟩, fun p a => ?_⟩
  · have := k.paid p a
    simp only [paid, all_perm _ h] at this ⊢; exact this
  · have e1 := all_have k.done_ tx p a
    have e2 := all_have m ty p a
    simp only [gone, earned, all_perm _ h] at e1 e2; omega

/-! ## More money never stops a deal -/
/-- The same lots with at least as much in each. -/
def Grown (s t : State) : Prop := s.length = t.length ∧ ∀ x ∈ s.zip t, Alike x.1 x.2 ∧ x.1.n ≤ x.2.n
instance (s t : State) : Decidable (Grown s t) := by unfold Grown; infer_instance
theorem Grown.at {s t : State} (g : Grown s t) (i : Nat) (l : Lot) (hl : s[i]? = some l) : ∃ q, t[i]? = some q ∧ Alike l q ∧ l.n ≤ q.n := by
  have ht : i < t.length := g.1 ▸ (List.getElem?_eq_some_iff.mp hl).1
  exact ⟨t[i], List.getElem?_eq_getElem ht, g.2 (l, t[i]) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hl, List.getElem?_eq_getElem ht⟩))⟩
/-- **Whatever goes through still does after somebody has paid in more,** with the same words, and everybody then has just so much more. So a payment to somebody
needs no order with what they do. -/
theorem more_never_stops {s t said wants gs s'} (gr : Grown s t) (k : Ok s said wants gs s') :
    ∃ t', Ok t said wants gs t' ∧ ∀ p a, have_ t' p a + have_ s p a = have_ s' p a + have_ t p a := by
  have tx : ∀ u ∈ gs, (s[u.from_]?).isSome := fun u hu => by obtain ⟨l, hl, _⟩ := k.allowed u hu; simp [hl]
  have same : ∀ u : Give, ∀ l, s[u.from_]? = some l → ∃ l', t[u.from_]? = some l' ∧ Alike l l' := fun u l hl => by
    obtain ⟨q, hq, al, _⟩ := gr.at _ l hl; exact ⟨q, hq, al⟩
  have ty : ∀ u ∈ gs, (t[u.from_]?).isSome := fun u hu => by
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (tx u hu)
    obtain ⟨q, hq, _⟩ := same u l hl; simp [hq]
  have earns : ∀ p a, earned t p a gs = earned s p a gs := fun p a => congrArg List.sum (List.map_congr_left fun u hu => (alike_same (same u) (tx u hu) p a).2.2.1)
  have goes : ∀ p a, gone t p a gs = gone s p a gs := fun p a => congrArg List.sum (List.map_congr_left fun u hu => (alike_same (same u) (tx u hu) p a).2.2.2)
  have pays : ∀ p a, paid t p a gs = paid s p a gs := fun p a => congrArg List.sum (List.map_congr_left fun u hu => (alike_same (same u) (tx u hu) p a).1)
  obtain ⟨t', m⟩ := (can ty).mpr fun i q hq => by
    have : i < s.length := gr.1 ▸ (List.getElem?_eq_some_iff.mp hq).1
    have hl : s[i]? = some s[i] := List.getElem?_eq_getElem this
    obtain ⟨q', hq', _, le⟩ := gr.at i _ hl
    rw [hq] at hq'; cases hq'
    exact Nat.le_trans ((can tx).mp ⟨_, k.done_⟩ i _ hl) le
  refine ⟨t', ⟨fun u hu => ?_, fun p a => by rw [pays]; exact k.paid p a, m⟩, fun p a => ?_⟩
  · obtain ⟨l, hl, who⟩ := k.allowed u hu
    obtain ⟨q, hq, al⟩ := same u l hl
    exact ⟨q, hq, by rw [al]; exact who⟩
  · have e1 := all_have k.done_ tx p a
    have e2 := all_have m ty p a
    rw [earns, goes] at e2; omega

/-! ## The kernel's own line, as a calculation -/
/-- The check as a calculation. Only what is wanted can be due. -/
def okB (s : State) (said : List Place) (wants : List (Place × Asset × Nat)) (gs : List Give) : Option State :=
  let want p a := ((wants.filter fun w => w.1 = p ∧ w.2.1 = a).map (·.2.2)).sum
  if (gs.all fun g => match s[g.from_]? with | some l => said.contains l.owner | none => false) && (wants.all fun w => want w.1 w.2.1 ≤ paid s w.1 w.2.1 gs)
  then moves s gs else none
/-- What the calculation lets through is what the laws above speak of. -/
theorem okB_is_ok {s said wants gs s'} (h : okB s said wants gs = some s') : ∃ w, Ok s said w gs s' := by
  unfold okB at h
  simp only at h
  split at h
  case isFalse => simp at h
  rename_i c
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at c
  obtain ⟨c1, c2⟩ := c
  refine ⟨fun p a => ((wants.filter fun w => w.1 = p ∧ w.2.1 = a).map (·.2.2)).sum, ⟨fun g hg => ?_, fun p a => ?_, h⟩⟩
  · have := c1 g hg
    split at this
    · rename_i l hl; exact ⟨l, hl, by simpa using this⟩
    · simp at this
  · by_cases q : ∃ w ∈ wants, w.1 = p ∧ w.2.1 = a
    · obtain ⟨w, hw, rfl, rfl⟩ := q
      simpa using c2 w hw
    · have : (wants.filter fun w => w.1 = p ∧ w.2.1 = a) = [] := by
        rw [List.filter_eq_nil_iff]; intro w hw hh
        exact q ⟨w, hw, by simpa using hh⟩
      rw [this]; exact Nat.zero_le _

end Strike

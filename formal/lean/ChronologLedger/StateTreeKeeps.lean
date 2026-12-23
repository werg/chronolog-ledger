import ChronologLedger.StateTreeProofs

/-!
# Building and editing keep the shape of a state

What `treeOf` builds of a value has the shape of a state and nothing missing, and so has what an edit makes of
such a state. So the theorems about one step hold for any number of them.
-/

namespace ChronologLedger.StateTree

variable {hash : Hash}

/-! ## Maps -/

/-- Whether a place is reached by these turns. -/
def agrees (p : Digest32) (turns : List Bool) : Prop := (List.range turns.length).map (turn p) = turns

theorem agrees_nil (p : Digest32) : agrees p [] := rfl
theorem agrees_snoc {p : Digest32} {turns : List Bool} {b : Bool} : agrees p (turns ++ [b]) ↔ agrees p turns ∧ turn p turns.length = b := by
  unfold agrees
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
  constructor
  · intro h
    have := List.append_inj h (by simp)
    exact ⟨this.1, by simpa using this.2⟩
  · rintro ⟨h, rfl⟩
    rw [h]; rfl

/-- A part of a map, empty or of the right shape, with nothing missing. -/
def Part (t : Tree) (turns : List Bool) : Prop := (t.isEmpty = false → t.fits (.map turns) = true) ∧ t.whole = true

/-- The places a map's part has entries at. -/
def Tree.places : Tree → List Digest32
  | .leaf p _ => [p]
  | .inner l r => l.places ++ r.places
  | _ => []

theorem Part.empty (turns : List Bool) : Part .empty turns := ⟨fun h => by simp [Tree.isEmpty] at h, rfl⟩
theorem Part.leaf {p : Digest32} {v : Tree} {turns : List Bool} (size : p.size = 32) (few : turns.length ≤ 256) (on : agrees p turns)
    (good : v.good = true) (whole : v.whole = true) : Part (.leaf p v) turns := by
  refine ⟨fun _ => ?_, whole⟩
  simp only [Tree.fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨⟨size, few⟩, on⟩, good⟩

theorem Part.of_leaf {p : Digest32} {v : Tree} {turns : List Bool} (h : Part (.leaf p v) turns) :
    p.size = 32 ∧ turns.length ≤ 256 ∧ agrees p turns ∧ v.good = true ∧ v.whole = true := by
  have := h.1 rfl
  simp only [Tree.fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2, h.2⟩

theorem Part.of_inner {l r : Tree} {turns : List Bool} (h : Part (.inner l r) turns) :
    turns.length < 256 ∧ Part l (turns ++ [false]) ∧ Part r (turns ++ [true]) := by
  obtain ⟨_, e, few, fl, fr, _⟩ := inner_fits (h.1 rfl)
  cases e
  have whole := h.2
  simp only [Tree.whole, Bool.and_eq_true] at whole
  exact ⟨few, ⟨fl, whole.1⟩, ⟨fr, whole.2⟩⟩

theorem all_kept (ps : List Digest32) : ps.filter (fun _ => true) = ps := List.filter_eq_self.mpr fun _ _ => rfl

/-- What a map's part can be, if nothing is missing. -/
theorem Part.cases {t : Tree} {turns : List Bool} (h : Part t turns) : t = .empty ∨ (∃ p v, t = .leaf p v) ∨ ∃ l r, t = .inner l r := by
  cases t with
  | empty => exact .inl rfl
  | leaf p v => exact .inr (.inl ⟨p, v, rfl⟩)
  | inner l r => exact .inr (.inr ⟨l, r, rfl⟩)
  | stub => cases h.2
  | _ => have := h.1 rfl; simp [Tree.fits, Place.isNode] at this

theorem Part.places {t : Tree} : ∀ {turns : List Bool}, Part t turns → (∀ p ∈ t.places, agrees p turns) ∧ t.places.Nodup ∧ t.entries = (t.places.length, false) := by
  induction t with
  | leaf p v => intro turns h; exact ⟨by simpa [Tree.places] using h.of_leaf.2.2.1, by simp [Tree.places], rfl⟩
  | inner l r hl hr =>
    intro turns h
    obtain ⟨_, pl, pr⟩ := h.of_inner
    obtain ⟨al, nl, el⟩ := hl pl
    obtain ⟨ar, nr, er⟩ := hr pr
    refine ⟨fun p hp => ?_, ?_, by simp [Tree.entries, el, er, Tree.places]⟩
    · exact (List.mem_append.mp hp).elim (fun h => (agrees_snoc.mp (al p h)).1) (fun h => (agrees_snoc.mp (ar p h)).1)
    · refine List.nodup_append.mpr ⟨nl, nr, fun a ha b hb e => ?_⟩
      subst e
      have := (agrees_snoc.mp (al a ha)).2.symm.trans (agrees_snoc.mp (ar a hb)).2
      cases this
  | stub => intro _ h; cases h.2
  | empty => intro _ _; exact ⟨by simp [Tree.places], by simp [Tree.places], rfl⟩
  | _ => intro _ h; have := h.1 rfl; simp [Tree.fits, Place.isNode] at this

theorem join_keeps {l r t : Tree} {turns : List Bool} (hl : Part l (turns ++ [false])) (hr : Part r (turns ++ [true])) (few : turns.length < 256)
    (h : join l r = .ok t) : Part t turns ∧ t.places = l.places ++ r.places := by
  have up : ∀ {p v b}, Part (.leaf p v) (turns ++ [b]) → Part (.leaf p v) turns := fun h => by
    obtain ⟨a, _, c, d, e⟩ := h.of_leaf
    exact .leaf a (by omega) (agrees_snoc.mp c).1 d e
  have both : (l.isEmpty = true → r.isInner = true) → (r.isEmpty = true → l.isInner = true) → Part (.inner l r) turns := by
    intro a b
    refine ⟨fun _ => ?_, by simp [Tree.whole, hl.2, hr.2]⟩
    simp only [Tree.fits, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨few, ?_⟩, ?_⟩
    · cases e : l.isEmpty with
      | true => simpa using a e
      | false => simpa using hl.1 e
    · cases e : r.isEmpty with
      | true => simpa using b e
      | false => simpa using hr.1 e
  rcases hl.cases with rfl | ⟨p, v, rfl⟩ | ⟨a, b, rfl⟩ <;> rcases hr.cases with rfl | ⟨q, w, rfl⟩ | ⟨c, d, rfl⟩ <;> cases h
  · exact ⟨.empty _, rfl⟩
  · exact ⟨up hr, rfl⟩
  · exact ⟨both (fun _ => rfl) (fun h => by cases h), rfl⟩
  · exact ⟨up hl, rfl⟩
  · exact ⟨both (fun h => by cases h) (fun h => by cases h), rfl⟩
  · exact ⟨both (fun h => by cases h) (fun h => by cases h), rfl⟩
  · exact ⟨both (fun h => by cases h) (fun _ => rfl), by simp [Tree.places]⟩
  · exact ⟨both (fun h => by cases h) (fun h => by cases h), rfl⟩
  · exact ⟨both (fun h => by cases h) (fun h => by cases h), rfl⟩

theorem bind_eq {α β : Type} {x : Read α} {f : α → Read β} {b : β} (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | error => cases h

/-- An entry of a map's part. -/
def Entry (turns : List Bool) (e : Digest32 × Tree) : Prop := e.1.size = 32 ∧ agrees e.1 turns ∧ e.2.good = true ∧ e.2.whole = true

theorem split_perm {α : Type} (p : α → Bool) (xs : List α) : (xs.filter (fun x => !p x) ++ xs.filter p).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases h : p x <;> simp only [List.filter_cons, h, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    · exact .cons x ih
    · exact List.perm_middle.trans (.cons x ih)

theorem mapOf_keeps (room : Nat) : ∀ {turns : List Bool} {xs : List (Digest32 × Tree)} {t : Tree}, turns.length + room = 256 → (∀ e ∈ xs, Entry turns e) →
    mapOf room turns.length xs = .ok t → Part t turns ∧ t.places.Perm (xs.map Prod.fst) := by
  induction room with
  | zero =>
    intro turns xs t few all h
    match xs, h with
    | [], h => cases h; exact ⟨.empty _, .nil⟩
    | [(p, v)], h =>
      cases h
      obtain ⟨a, b, c, d⟩ := all _ List.mem_cons_self
      exact ⟨.leaf a (by omega) b c d, .refl _⟩
  | succ room ih =>
    intro turns xs t few all h
    match xs, h with
    | [], h => cases h; exact ⟨.empty _, .nil⟩
    | [(p, v)], h =>
      cases h
      obtain ⟨a, b, c, d⟩ := all _ List.mem_cons_self
      exact ⟨.leaf a (by omega) b c d, .refl _⟩
    | x :: y :: rest, h =>
      simp only [mapOf] at h
      generalize x :: y :: rest = xs at h all
      obtain ⟨l, el, h⟩ := bind_eq h
      obtain ⟨r, er, h⟩ := bind_eq h
      have side : ∀ (b : Bool), (turns ++ [b]).length = turns.length + 1 := by simp
      have el' : mapOf room (turns ++ [false]).length (xs.filter fun e => !turn e.1 turns.length) = .ok l := by rw [side]; exact el
      have er' : mapOf room (turns ++ [true]).length (xs.filter fun e => turn e.1 turns.length) = .ok r := by rw [side]; exact er
      obtain ⟨pl, sl⟩ := ih (turns := turns ++ [false]) (by simp; omega) (fun e he => by
        obtain ⟨he, ht⟩ := List.mem_filter.mp he
        obtain ⟨a, b, c⟩ := all e he
        exact ⟨a, agrees_snoc.mpr ⟨b, by simpa using ht⟩, c⟩) el'
      obtain ⟨pr, sr⟩ := ih (turns := turns ++ [true]) (by simp; omega) (fun e he => by
        obtain ⟨he, ht⟩ := List.mem_filter.mp he
        obtain ⟨a, b, c⟩ := all e he
        exact ⟨a, agrees_snoc.mpr ⟨b, by simpa using ht⟩, c⟩) er'
      obtain ⟨p, s⟩ := join_keeps pl pr (by omega) h
      refine ⟨p, s ▸ (sl.append sr).trans ?_⟩
      rw [← List.map_append]
      exact (split_perm (fun e : Digest32 × Tree => turn e.1 turns.length) xs).map _

/-- A change of a map's part. -/
def ChangeOk (turns : List Bool) (c : Change) : Prop := c.1.size = 32 ∧ agrees c.1 turns ∧ ∀ v, c.2 = some v → v.good = true ∧ v.whole = true

theorem setOnes_ok {turns : List Bool} {cs : List Change} (all : ∀ c ∈ cs, ChangeOk turns c) : ∀ e ∈ setOnes cs, Entry turns e := by
  intro e he
  simp only [setOnes, List.mem_filterMap] at he
  obtain ⟨⟨p, x⟩, hc, he⟩ := he
  cases x with
  | none => cases he
  | some v => cases he; obtain ⟨a, b, c⟩ := all _ hc; exact ⟨a, b, c v rfl⟩

theorem setOnes_filter (p : Digest32 → Bool) (cs : List Change) : setOnes (cs.filter fun c => p c.1) = (setOnes cs).filter fun e => p e.1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨q, x⟩ := c
    unfold setOnes at *
    cases h : p q <;> cases x <;> simp [h, ih]

/-- The places after changes: the old ones that were not changed, and those that were set. -/
def placesAfter (old : List Digest32) (cs : List Change) : List Digest32 := old.filter (fun p => decide (p ∉ cs.map Prod.fst)) ++ (setOnes cs).map Prod.fst

theorem mapWith_keeps {t : Tree} : ∀ {turns : List Bool} {cs : List Change} {t' : Tree}, Part t turns → turns.length ≤ 256 → (∀ c ∈ cs, ChangeOk turns c) →
    mapWith turns.length t cs = .ok t' → Part t' turns ∧ t'.places.Perm (placesAfter t.places cs) := by
  have none_ : ∀ {t : Tree} {turns : List Bool} {t' : Tree}, Part t turns → mapWith turns.length t [] = .ok t' →
      Part t' turns ∧ t'.places.Perm (placesAfter t.places []) := by
    intro t turns t' part h
    have : mapWith turns.length t [] = .ok t := by cases t <;> rfl
    cases this.symm.trans h
    exact ⟨part, by simp [placesAfter, setOnes, all_kept]⟩
  induction t with
  | empty =>
    intro turns cs t' part few all h
    cases cs with
    | nil => exact none_ part h
    | cons c cs =>
      simp only [mapWith] at h
      obtain ⟨p, s⟩ := mapOf_keeps _ (by omega) (setOnes_ok all) h
      exact ⟨p, by simpa [placesAfter, Tree.places] using s⟩
  | leaf p v =>
    intro turns cs t' part few all h
    cases cs with
    | nil => exact none_ part h
    | cons c cs =>
      simp only [mapWith] at h
      generalize c :: cs = cs at h all
      split at h
      · obtain ⟨q, s⟩ := mapOf_keeps _ (by omega) (setOnes_ok all) h
        refine ⟨q, ?_⟩
        have gone : List.filter (fun q => decide (q ∉ cs.map Prod.fst)) [p] = [] := by simp [*]
        simp only [placesAfter, Tree.places, gone]
        exact s
      · rename_i no
        obtain ⟨a, _, b, c⟩ := part.of_leaf
        obtain ⟨q, s⟩ := mapOf_keeps _ (by omega) (fun e he => by
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨a, b, c⟩
          · exact setOnes_ok all e he) h
        refine ⟨q, ?_⟩
        have keep : List.filter (fun q => decide (q ∉ cs.map Prod.fst)) [p] = [p] := List.filter_eq_self.mpr fun q hq => by
          rw [List.mem_singleton.mp hq]; exact decide_eq_true no
        simp only [placesAfter, Tree.places, keep]
        exact s
  | inner l r hl hr =>
    intro turns cs t' part few all h
    cases cs with
    | nil => exact none_ part h
    | cons c cs =>
      simp only [mapWith] at h
      generalize c :: cs = cs at h all
      obtain ⟨few', pl, pr⟩ := part.of_inner
      obtain ⟨l', el, h⟩ := bind_eq h
      obtain ⟨r', er, h⟩ := bind_eq h
      have side : ∀ (b : Bool), (turns ++ [b]).length = turns.length + 1 := by simp
      have el' : mapWith (turns ++ [false]).length l (cs.filter fun c => !turn c.1 turns.length) = .ok l' := by rw [side]; exact el
      have er' : mapWith (turns ++ [true]).length r (cs.filter fun c => turn c.1 turns.length) = .ok r' := by rw [side]; exact er
      obtain ⟨pl', sl⟩ := hl (turns := turns ++ [false]) pl (by simp; omega) (fun e he => by
        obtain ⟨he, ht⟩ := List.mem_filter.mp he
        obtain ⟨a, b, c⟩ := all e he
        exact ⟨a, agrees_snoc.mpr ⟨b, by simpa using ht⟩, c⟩) el'
      obtain ⟨pr', sr⟩ := hr (turns := turns ++ [true]) pr (by simp; omega) (fun e he => by
        obtain ⟨he, ht⟩ := List.mem_filter.mp he
        obtain ⟨a, b, c⟩ := all e he
        exact ⟨a, agrees_snoc.mpr ⟨b, by simpa using ht⟩, c⟩) er'
      obtain ⟨p, s⟩ := join_keeps pl' pr' few' h
      refine ⟨p, s ▸ (sl.append sr).trans ?_⟩
      -- An old entry is looked for on its own side
      have old : ∀ (b : Bool) (ps : List Digest32), (∀ q ∈ ps, turn q turns.length = b) → ∀ (f : Change → Bool), (∀ c, f c = (turn c.1 turns.length == b)) →
          ps.filter (fun q => decide (q ∉ (cs.filter f).map Prod.fst)) = ps.filter (fun q => decide (q ∉ cs.map Prod.fst)) := by
        intro b ps on f hf
        refine List.filter_congr fun q hq => ?_
        rw [decide_eq_decide, Decidable.not_iff_not]
        simp only [List.mem_map, List.mem_filter]
        constructor
        · rintro ⟨c, ⟨m, _⟩, e⟩; exact ⟨c, m, e⟩
        · rintro ⟨c, m, e⟩; exact ⟨c, ⟨m, by rw [hf, e, on q hq]; simp⟩, e⟩
      unfold placesAfter
      rw [old false _ (fun q hq => (agrees_snoc.mp (pl.places.1 q hq)).2) _ (by simp), old true _ (fun q hq => (agrees_snoc.mp (pr.places.1 q hq)).2) _ (by simp),
        setOnes_filter (fun q => !turn q turns.length), setOnes_filter (fun q => turn q turns.length)]
      simp only [Tree.places, List.filter_append, List.append_assoc]
      refine .append_left _ ?_
      refine (List.perm_append_comm_assoc _ _ _).trans (.append_left _ ?_)
      rw [← List.map_append]
      exact (split_perm (fun e : Digest32 × Tree => turn e.1 turns.length) (setOnes cs)).map _
  | stub => intro _ _ _ part; cases part.2
  | _ => intro _ _ _ part; have := part.1 rfl; simp [Tree.fits, Place.isNode] at this

theorem mapGet_has {t : Tree} (p : Digest32) : ∀ {turns : List Bool} {x : Option Tree}, Part t turns → agrees p turns → mapGet p turns.length t = .ok x →
    x.isSome = decide (p ∈ t.places) := by
  induction t with
  | leaf q v =>
    intro turns x _ _ h
    simp only [mapGet, Except.ok.injEq] at h
    subst h
    simp only [Tree.places, List.mem_singleton, @eq_comm _ p q]
    split <;> simp_all
  | empty => intro _ _ _ _ h; cases h; simp [Tree.places]
  | inner l r hl hr =>
    intro turns x part on h
    obtain ⟨_, pl, pr⟩ := part.of_inner
    simp only [mapGet] at h
    have side : ∀ (b : Bool), (turns ++ [b]).length = turns.length + 1 := by simp
    simp only [Tree.places, List.mem_append]
    split at h
    · rename_i way
      rw [hr pr (agrees_snoc.mpr ⟨on, way⟩) (by rw [side]; exact h)]
      have : p ∉ l.places := fun m => by have := (agrees_snoc.mp (pl.places.1 p m)).2; simp [way] at this
      simp [this]
    · rename_i way
      rw [hl pl (agrees_snoc.mpr ⟨on, by simpa using way⟩) (by rw [side]; exact h)]
      have : p ∉ r.places := fun m => by have := (agrees_snoc.mp (pr.places.1 p m)).2; exact way this
      simp [this]
  | stub => intro _ _ part; cases part.2
  | _ => intro _ _ part; have := part.1 rfl; simp [Tree.fits, Place.isNode] at this

/-- Taking one place out of a list without repetitions. -/
theorem filter_without {old : List Digest32} (once : old.Nodup) (p : Digest32) {done : List Digest32} (new : p ∉ done) :
    (old.filter (fun q => decide (q ∉ done))).length = (old.filter (fun q => decide (q ∉ p :: done))).length + if p ∈ old then 1 else 0 := by
  induction old with
  | nil => rfl
  | cons q old ih =>
    obtain ⟨no, once⟩ := List.nodup_cons.mp once
    have ih := ih once
    by_cases e : q = p
    · subst e
      simp only [List.filter_cons, List.mem_cons, new, no, or_false, not_false_eq_true, decide_true, ↓reduceIte, not_true_eq_false, decide_false,
        Bool.false_eq_true, List.length_cons] at ih ⊢
      omega
    · have e' : p ≠ q := fun h => e h.symm
      by_cases d : q ∈ done <;> simp [d, e, e'] at ih ⊢ <;> split at ih <;> simp_all <;> omega

theorem countWith_keeps {t : Tree} (part : Part t []) : ∀ {cs : List Change} {done : List Digest32} {n s m : Nat}, (cs.map Prod.fst).Nodup →
    (∀ p ∈ done, p ∉ cs.map Prod.fst) → n = (t.places.filter (fun q => decide (q ∉ done))).length + s → countWith t n cs = .ok m →
    m = (t.places.filter (fun q => decide (q ∉ done ++ cs.map Prod.fst))).length + s + (setOnes cs).length := by
  intro cs
  induction cs with
  | nil => intro done n s m _ _ hn h; cases h; simpa [setOnes] using hn
  | cons c cs ih =>
    intro done n s m once apart hn h
    obtain ⟨p, x⟩ := c
    simp only [countWith] at h
    obtain ⟨was, hw, h⟩ := bind_eq h
    have has := mapGet_has p (turns := []) part (agrees_nil p) hw
    obtain ⟨no, once⟩ := List.nodup_cons.mp once
    have new : p ∉ done := fun m => apart p m List.mem_cons_self
    have less := filter_without part.places.2.1 p new
    have next := ih (done := p :: done) (s := s + if x.isSome then 1 else 0) once (fun q hq m => by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact no m
      · exact apart q hq (List.mem_cons_of_mem _ m)) ?_ h
    · rw [next]
      have : (t.places.filter (fun q => decide (q ∉ p :: done ++ cs.map Prod.fst))) = t.places.filter (fun q => decide (q ∉ done ++ ((p, x) :: cs).map Prod.fst)) := by
        refine List.filter_congr fun q _ => ?_
        rw [decide_eq_decide, Decidable.not_iff_not]
        simp only [List.mem_append, List.mem_cons, List.map_cons]
        exact or_assoc.trans or_left_comm
      rw [this]
      cases x with
      | none => rfl
      | some v =>
        have : (setOnes ((p, some v) :: cs)).length = (setOnes cs).length + 1 := rfl
        rw [this]
        simp only [Option.isSome_some, ↓reduceIte]
        omega
    · rw [hn, less]
      generalize (t.places.filter (fun q => decide (q ∉ p :: done))).length = k
      by_cases here : p ∈ t.places
      · simp only [here, decide_true] at has
        cases x <;> simp only [has, here, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] <;> omega
      · simp only [here, decide_false] at has
        cases x <;> simp only [has, here, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- **A map keeps its shape** under changes, and its count stays right. -/
theorem map_keeps {root root' : Tree} {n m : Nat} {cs : List Change} (fits : root.fits (.map []) = true ∨ root = .empty) (whole : root.whole = true) (count : countFits root n = true)
    (once : (cs.map Prod.fst).Nodup) (all : ∀ c ∈ cs, ChangeOk [] c) (counted : countWith root n cs = .ok m) (made : mapWith 0 root cs = .ok root') :
    root'.fits (.map []) = true ∧ root'.whole = true ∧ countFits root' m = true := by
  have part : Part root [] := ⟨fun h => fits.elim id fun e => by subst e; simp [Tree.isEmpty] at h, whole⟩
  obtain ⟨part', perm⟩ := mapWith_keeps (turns := []) part (by simp) all made
  have hn : n = root.places.length := by simpa [countFits, part.places.2.2] using count
  have hm := countWith_keeps part (done := []) (s := 0) once (by simp) (by simpa [all_kept] using hn) counted
  refine ⟨?_, part'.2, ?_⟩
  · cases e : root'.isEmpty with
    | false => exact part'.1 e
    | true => rw [isEmpty_true e]; rfl
  · simp only [countFits, part'.places.2.2, perm.length_eq, placesAfter, List.length_append, List.length_map]
    simp only [List.nil_append, Nat.add_zero] at hm
    simpa using hm

/-! ## Lists -/

/-- What may stand as an item: a node, or in a long text a piece. -/
def Item (pieces : Bool) (t : Tree) : Prop := t.fits (.list pieces 0 1) = true ∧ t.whole = true

theorem good_item {t : Tree} (good : t.good = true) (whole : t.whole = true) : Item false t := by
  refine ⟨?_, whole⟩
  cases t <;> simp_all [Tree.good, Tree.fits, Place.isNode]
theorem item_node {t : Tree} (h : Item false t) : t.good = true ∧ t.whole = true := ⟨item_good h.1, h.2⟩

theorem listOf_nil (level : Nat) : listOf level [] = .blank level := by cases level <;> rfl
theorem listOf_succ (level : Nat) {xs : List Tree} (some : xs ≠ []) :
    listOf (level + 1) xs = .pair (listOf level (xs.take (2 ^ level))) (listOf level (xs.drop (2 ^ level))) := by
  cases xs with
  | nil => exact absurd rfl some
  | cons => rfl

theorem two_pow (level : Nat) : 2 ^ (level + 1) = 2 ^ level + 2 ^ level := by omega

/-- The tree of items has the shape of a list. -/
theorem listOf_fits (p : Bool) (level : Nat) : ∀ {xs : List Tree}, xs.length ≤ 2 ^ level → (∀ x ∈ xs, Item p x) →
    (listOf level xs).fits (.list p level xs.length) = true ∧ (listOf level xs).whole = true := by
  induction level with
  | zero =>
    intro xs most all
    match xs, most with
    | [], _ => exact ⟨by cases p <;> rfl, rfl⟩
    | [x], _ => exact all x List.mem_cons_self
    | _ :: _ :: _, h => simp at h
  | succ level ih =>
    intro xs most all
    cases e : xs with
    | nil => exact ⟨by simp [listOf, Tree.fits], rfl⟩
    | cons x rest =>
      rw [← e, listOf_succ level (by simp [e])]
      have pos : 0 < xs.length := by simp [e]
      have two := two_pow level
      obtain ⟨fl, wl⟩ := ih (xs := xs.take (2 ^ level)) (by rw [List.length_take]; omega) fun x hx => all x (List.mem_of_mem_take hx)
      obtain ⟨fr, wr⟩ := ih (xs := xs.drop (2 ^ level)) (by rw [List.length_drop]; omega) fun x hx => all x (List.mem_of_mem_drop hx)
      rw [List.length_take, Nat.min_comm] at fl
      rw [List.length_drop] at fr
      simp only [Tree.fits, Tree.whole, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨pos, fl⟩, fr⟩, wl, wr⟩

/-- And a whole list is the tree of its items. -/
theorem fits_listOf {p : Bool} (level : Nat) : ∀ {t : Tree} {count : Nat}, t.fits (.list p level count) = true → t.whole = true → count ≤ 2 ^ level →
    ∃ xs, xs.length = count ∧ t = listOf level xs ∧ ∀ x ∈ xs, Item p x := by
  induction level with
  | zero =>
    intro t count fits whole most
    match count, most with
    | 0, _ =>
      cases t with
      | blank n =>
        simp only [Tree.fits, Bool.and_eq_true, beq_iff_eq] at fits
        exact ⟨[], rfl, by rw [fits.2]; rfl, by simp⟩
      | stub => cases whole
      | piece => cases p <;> simp [Tree.fits] at fits
      | _ => cases p <;> simp [Tree.fits, Place.isNode] at fits
    | 1, _ => exact ⟨[t], rfl, rfl, fun x hx => by rw [List.mem_singleton.mp hx]; exact ⟨fits, whole⟩⟩
    | n + 2, h => simp at h
  | succ level ih =>
    intro t count fits whole most
    have two := two_pow level
    cases t with
    | blank n =>
      simp only [Tree.fits, Bool.and_eq_true, beq_iff_eq] at fits
      exact ⟨[], fits.1.symm, by rw [fits.2, listOf_nil], by simp⟩
    | pair l r =>
      obtain ⟨_, _, _, e, pos, fl, fr⟩ := pair_fits fits
      cases e
      simp only [Tree.whole, Bool.and_eq_true] at whole
      obtain ⟨xs, lx, rfl, ax⟩ := ih fl whole.1 (by omega)
      obtain ⟨ys, ly, rfl, ay⟩ := ih fr whole.2 (by omega)
      refine ⟨xs ++ ys, by rw [List.length_append]; omega, ?_, fun x hx => (List.mem_append.mp hx).elim (ax x) (ay x)⟩
      rw [listOf_succ level (fun h => by have := congrArg List.length h; have := Nat.two_pow_pos level; simp only [List.length_append, List.length_nil] at *; omega)]
      by_cases full : 2 ^ level ≤ count
      · have : xs.length = 2 ^ level := by omega
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), ← this, List.drop_left]
      · have : ys = [] := List.length_eq_zero_iff.mp (by omega)
        subst this
        rw [List.append_nil, List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
    | stub => cases whole
    | piece => cases p <;> simp [Tree.fits] at fits
    | _ => cases p <;> simp [Tree.fits, Place.isNode] at fits

theorem listLower_keeps (level n : Nat) : ∀ {xs : List Tree} {t : Tree}, listLower n (listOf (level + n) xs) = .ok t → t = listOf level (xs.take (2 ^ level)) ∨ n = 0 := by
  induction n with
  | zero => intro _ _ _; exact .inr rfl
  | succ n ih =>
    intro xs t h
    refine .inl ?_
    cases e : xs with
    | nil => subst e; rw [listOf_nil] at h; cases h
    | cons x rest =>
      rw [← e]
      rw [← Nat.add_assoc, listOf_succ _ (by simp [e])] at h
      simp only [listLower] at h
      rcases ih h with r | rfl
      · rw [r, List.take_take, Nat.min_eq_left (Nat.pow_le_pow_right (by decide) (by omega))]
      · cases h; rfl

theorem listCut_keeps (level : Nat) : ∀ {xs : List Tree} {t : Tree} {count : Nat}, xs.length ≤ 2 ^ level → 0 < count → listCut level (listOf level xs) count = .ok t →
    t = listOf level (xs.take count) := by
  induction level with
  | zero =>
    intro xs t count most pos h
    cases h
    rw [List.take_of_length_le (by simp at most; omega)]
  | succ level ih =>
    intro xs t count most pos h
    have two := two_pow level
    unfold listCut at h
    split at h
    · cases h; rw [List.take_of_length_le (by omega)]
    · cases e : xs with
      | nil => subst e; rw [listOf_nil] at h; cases h
      | cons x rest =>
        rw [← e]
        rw [listOf_succ _ (by simp [e])] at h
        have some : xs.take count ≠ [] := by
          rw [e]
          cases count with
          | zero => omega
          | succ => simp
        rw [listOf_succ _ some]
        simp only at h
        split at h
        · obtain ⟨l, el, h⟩ := bind_eq h
          cases h
          have := ih (by rw [List.length_take]; omega) pos el
          rw [this, List.take_take, List.take_take, Nat.min_comm, List.drop_of_length_le (by rw [List.length_take]; omega), listOf_nil]
        · obtain ⟨r, er, h⟩ := bind_eq h
          cases h
          have := ih (by rw [List.length_drop]; omega) (by omega) er
          rw [this, List.take_take, List.drop_take, Nat.min_eq_left (by omega)]

/-- What an empty list becomes when levels are put above it. Every place in it is then filled. -/
def Hollow : Nat → Tree → Prop
  | 0, _ => True
  | level + 1, t => ∃ l, t = .pair l (.blank level) ∧ Hollow level l

theorem listHigher_hollow (n : Nat) : Hollow n (listHigher 0 n (.blank 0)) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨_, by simp [listHigher], ih⟩

theorem listHigher_keeps (level n : Nat) {xs : List Tree} (some : xs ≠ []) (most : xs.length ≤ 2 ^ level) :
    listHigher level n (listOf level xs) = listOf (level + n) xs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : 2 ^ level ≤ 2 ^ (level + n) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← Nat.add_assoc, listOf_succ _ some, List.take_of_length_le (by omega), List.drop_of_length_le (by omega), listOf_nil]
    simp only [listHigher, ih]

/-- `ys` are the items `xs` after changes. -/
structure Changed (xs : List Tree) (cs : List (Nat × Tree)) (ys : List Tree) : Prop where
  set : ∀ c ∈ cs, ys[c.1]? = some c.2
  old : ∀ i, (∀ c ∈ cs, c.1 ≠ i) → ys[i]? = xs[i]?

theorem listSet_pair (level : Nat) {l r : Tree} {cs : List (Nat × Tree)} (some : cs ≠ []) : listSet (level + 1) (.pair l r) cs =
    (do return Tree.pair (← listSet level l (cs.filter (·.1 < 2 ^ level))) (← listSet level r ((cs.filter (2 ^ level ≤ ·.1)).map fun c => (c.1 - 2 ^ level, c.2)))) := by
  cases cs with
  | nil => exact absurd rfl some
  | cons => rfl
theorem listSet_blank (level n : Nat) {cs : List (Nat × Tree)} (some : cs ≠ []) : listSet (level + 1) (.blank n) cs =
    (do return Tree.pair (← listSet level (.blank level) (cs.filter (·.1 < 2 ^ level))) (← listSet level (.blank level) ((cs.filter (2 ^ level ≤ ·.1)).map fun c => (c.1 - 2 ^ level, c.2)))) := by
  cases cs with
  | nil => exact absurd rfl some
  | cons => rfl

theorem listSet_keeps (level : Nat) : ∀ {t : Tree} {xs ys : List Tree} {cs : List (Nat × Tree)}, (t = listOf level xs ∨ Hollow level t ∧ xs = [] ∧ cs ≠ []) →
    ys.length ≤ 2 ^ level → Changed xs cs ys → listSet level t cs = .ok (listOf level ys) := by
  have same : ∀ {level : Nat} {t : Tree} {xs ys : List Tree}, (t = listOf level xs ∨ Hollow level t ∧ xs = [] ∧ ([] : List (Nat × Tree)) ≠ []) → Changed xs [] ys →
      (.ok t : Read Tree) = .ok (listOf level ys) := by
    intro level t xs ys start ch
    have : ys = xs := List.ext_getElem? fun i => ch.old i (by simp)
    rcases start with rfl | ⟨_, _, h⟩
    · rw [this]
    · exact absurd rfl h
  induction level with
  | zero =>
    intro t xs ys cs start most ch
    cases cs with
    | nil => simp only [listSet]; exact same start ch
    | cons c cs =>
      simp only [listSet]
      have at_ := ch.set c List.mem_cons_self
      match ys, most, at_ with
      | [], _, h => simp at h
      | [y], _, h =>
        have : c.1 = 0 := by
          cases e : c.1 with
          | zero => rfl
          | succ => simp [e] at h
        rw [this] at h
        cases h; rfl
      | _ :: _ :: _, h, _ => simp at h
  | succ level ih =>
    intro t xs ys cs start most ch
    cases cs with
    | nil => simp only [listSet]; exact same start ch
    | cons c cs =>
      replace start : t = listOf (level + 1) xs ∨ Hollow (level + 1) t ∧ xs = [] := start.imp id fun h => ⟨h.1, h.2.1⟩
      have ne : (c :: cs) ≠ [] := by simp
      have full : ys ≠ [] := by
        rintro rfl
        have := ch.set c List.mem_cons_self
        simp at this
      generalize c :: cs = cs at ch ne
      have two := two_pow level
      -- The two sides of the items and of the changes
      have left : Changed (xs.take (2 ^ level)) (cs.filter (·.1 < 2 ^ level)) (ys.take (2 ^ level)) := by
        constructor
        · intro d hd
          obtain ⟨m, lt⟩ := List.mem_filter.mp hd
          rw [List.getElem?_take_of_lt (by simpa using lt)]
          exact ch.set d m
        · intro i no
          by_cases lt : i < 2 ^ level
          · rw [List.getElem?_take_of_lt lt, List.getElem?_take_of_lt lt]
            exact ch.old i fun d m e => no d (List.mem_filter.mpr ⟨m, by simpa [e] using lt⟩) e
          · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by rw [List.length_take]; omega)]
      have right : Changed (xs.drop (2 ^ level)) ((cs.filter (2 ^ level ≤ ·.1)).map fun c => (c.1 - 2 ^ level, c.2)) (ys.drop (2 ^ level)) := by
        constructor
        · intro d hd
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
          obtain ⟨m, le⟩ := List.mem_filter.mp he
          have le : 2 ^ level ≤ e.1 := by simpa using le
          rw [List.getElem?_drop, Nat.add_sub_cancel' le]
          exact ch.set e m
        · intro i no
          rw [List.getElem?_drop, List.getElem?_drop]
          refine ch.old _ fun d m e => no (d.1 - 2 ^ level, d.2) (List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨m, by simp [e]⟩, rfl⟩) (by simp [e])
      have ll : (ys.take (2 ^ level)).length ≤ 2 ^ level := by rw [List.length_take]; omega
      have lr : (ys.drop (2 ^ level)).length ≤ 2 ^ level := by rw [List.length_drop]; omega
      rw [listOf_succ _ full]
      have done : ∀ {l r : Tree}, (l = listOf level (xs.take (2 ^ level)) ∨ Hollow level l ∧ xs.take (2 ^ level) = [] ∧ cs.filter (·.1 < 2 ^ level) ≠ []) →
          r = listOf level (xs.drop (2 ^ level)) →
          (do return Tree.pair (← listSet level l (cs.filter (·.1 < 2 ^ level))) (← listSet level r ((cs.filter (2 ^ level ≤ ·.1)).map fun c => (c.1 - 2 ^ level, c.2))) : Read Tree)
            = .ok (.pair (listOf level (ys.take (2 ^ level))) (listOf level (ys.drop (2 ^ level)))) := by
        intro l r hl hr
        rw [ih hl ll left, ih (.inl hr) lr right]
        rfl
      rcases start with rfl | ⟨h, rfl⟩
      · cases e : xs with
        | nil => 
          subst e
          rw [listOf_nil, listSet_blank _ _ ne]
          exact done (.inl (by simp [listOf_nil])) (by simp [listOf_nil])
        | cons x rest =>
          rw [← e, listOf_succ _ (by simp [e]), listSet_pair _ ne]
          exact done (.inl rfl) rfl
      · obtain ⟨l, rfl, h⟩ := h
        rw [listSet_pair _ ne]
        refine done (.inr ⟨h, by simp, ?_⟩) (by simp [listOf_nil])
        -- The first item is new, so there is a change for it
        intro none_
        cases ys with
        | nil => exact full rfl
        | cons y ys =>
          have := ch.old 0 fun d m e => by
            have : d ∈ cs.filter (·.1 < 2 ^ level) := List.mem_filter.mpr ⟨m, by simp [e]; exact Nat.two_pow_pos level⟩
            rw [none_] at this
            cases this
          simp at this

theorem depth_mono {m n : Nat} (h : m ≤ n) : depth m ≤ depth n := by
  unfold depth
  split
  · omega
  · split
    · omega
    · have : (m - 1).log2 ≤ (n - 1).log2 := (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))
      omega

/-- As many different numbers as there is room for are all of them. -/
theorem all_there {from_ to_ : Nat} {is : List Nat} (once : is.Nodup) (inside : ∀ i ∈ is, from_ ≤ i ∧ i < to_) (many : is.length = to_ - from_)
    {i : Nat} (low : from_ ≤ i) (high : i < to_) : i ∈ is := by
  refine Decidable.byContradiction fun no => ?_
  have := (List.nodup_cons.mpr ⟨no, once⟩).length_le_of_subset (l₂ := List.range' from_ (to_ - from_)) fun j hj => by
    have : from_ ≤ j ∧ j < to_ := (List.mem_cons.mp hj).elim (fun e => e ▸ ⟨low, high⟩) (inside j)
    exact List.mem_range'_1.mpr (by omega)
  simp only [List.length_cons, List.length_range'] at this
  omega

theorem need_ok {α : Type} {c : Prop} [Decidable c] {e : Err} {f : PUnit → Read α} {a : α} (h : (if c then f ⟨⟩ else throw e >>= f) = .ok a) : c ∧ f ⟨⟩ = .ok a := by
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

/-- **A list keeps its shape** when it is cut, grows, or has items changed. -/
theorem list_keeps {root root' : Tree} {before count : Nat} {cs : List (Nat × Tree)} (fits : root.fits (.list false (depth before) before) = true) (whole : root.whole = true)
    (all : ∀ c ∈ cs, Item false c.2) (made : listWith root before count cs = .ok root') :
    root'.fits (.list false (depth count) count) = true ∧ root'.whole = true := by
  obtain ⟨xs, len, rfl, ax⟩ := fits_listOf _ fits whole (depth_enough before)
  unfold listWith at made
  obtain ⟨inside, made⟩ := need_ok made
  obtain ⟨once, made⟩ := need_ok made
  obtain ⟨grown, made⟩ := need_ok made
  simp only [List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at inside once grown
  split at made
  · cases made
    subst count
    exact ⟨rfl, rfl⟩
  rename_i filled
  -- The new items
  have find : ∀ i, i < count → ∃ y, Item false y ∧ (∀ c ∈ cs, c.1 = i → c.2 = y) ∧ ((∀ c ∈ cs, c.1 ≠ i) → xs[i]? = some y) := by
    intro i lt
    by_cases ch : ∃ c ∈ cs, c.1 = i
    · obtain ⟨c, m, e⟩ := ch
      refine ⟨c.2, all c m, fun d md ed => ?_, fun no => absurd e (no c m)⟩
      obtain ⟨a, ha⟩ := List.getElem?_of_mem m
      obtain ⟨b, hb⟩ := List.getElem?_of_mem md
      have la : a < cs.length := (List.getElem?_eq_some_iff.mp ha).1
      have := once.eq_of_getElem?_eq (i := a) (j := b) (by simpa using la) (by rw [List.getElem?_map, List.getElem?_map, ha, hb]; simp [e, ed])
      subst this
      rw [ha] at hb
      cases hb; rfl
    · have old : i < before := by
        refine Decidable.byContradiction fun h => ch ?_
        have := all_there (from_ := before) (to_ := count) (is := (cs.filter (before ≤ ·.1)).map Prod.fst)
          ((List.filter_sublist.map Prod.fst).nodup once) (fun j hj => by
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hj
            obtain ⟨m, le⟩ := List.mem_filter.mp hc
            exact ⟨by simpa using le, inside c m⟩) (by simpa using grown) (i := i) (by omega) lt
        obtain ⟨c, hc, e⟩ := List.mem_map.mp this
        exact ⟨c, (List.mem_filter.mp hc).1, e⟩
      have lx : i < xs.length := by omega
      exact ⟨xs[i], ax _ (List.getElem_mem lx), fun c m e => absurd ⟨c, m, e⟩ ch, fun _ => List.getElem?_eq_getElem lx⟩
  let ys := (List.range count).pmap (fun i h => (find i h).choose) fun i h => List.mem_range.mp h
  have ly : ys.length = count := by simp [ys]
  have at_ : ∀ i (h : i < count), ys[i]? = some (find i h).choose := by
    intro i h
    simp [ys, h]
  have iy : ∀ y ∈ ys, Item false y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_pmap.mp hy
    exact (find i (List.mem_range.mp hi)).choose_spec.1
  have changed : Changed (xs.take count) cs ys := by
    constructor
    · intro c m
      rw [at_ _ (inside c m)]
      exact congrArg some ((find _ (inside c m)).choose_spec.2.1 c m rfl).symm
    · intro i no
      by_cases lt : i < count
      · rw [at_ i lt, List.getElem?_take_of_lt lt]
        exact ((find i lt).choose_spec.2.2 no).symm
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_take]; omega)]
  have done : ∀ {t : Tree}, (t = listOf (depth count) (xs.take count) ∨ Hollow (depth count) t ∧ xs.take count = [] ∧ cs ≠ []) → listSet (depth count) t cs = .ok root' →
      root'.fits (.list false (depth count) count) = true ∧ root'.whole = true := by
    intro t start h
    rw [listSet_keeps _ start (by rw [ly]; exact depth_enough count) changed] at h
    cases h
    have := listOf_fits false (depth count) (by rw [ly]; exact depth_enough count) iy
    rwa [ly] at this
  split at made
  · rename_i shorter
    obtain ⟨low, el, made⟩ := bind_eq made
    obtain ⟨kept, ek, made⟩ := bind_eq made
    refine done (.inl ?_) made
    have mono := depth_mono (Nat.le_of_lt shorter)
    have enough := depth_enough count
    obtain ⟨n, hn⟩ : ∃ n, depth before = depth count + n := ⟨depth before - depth count, by omega⟩
    rw [hn, Nat.add_sub_cancel_left] at el
    rcases listLower_keeps _ _ el with rfl | rfl
    · rw [listCut_keeps _ (by rw [List.length_take]; omega) (by omega) ek, List.take_take, Nat.min_eq_left enough]
    · cases el
      have := depth_enough before
      rw [hn] at this
      exact listCut_keeps _ (by simpa [len] using this) (by omega) ek
  · rename_i longer
    obtain ⟨kept, ek, made⟩ := bind_eq made
    cases ek
    refine done ?_ made
    have mono := depth_mono (m := before) (n := count) (by omega)
    obtain ⟨n, hn⟩ : ∃ n, depth count = depth before + n := ⟨depth count - depth before, by omega⟩
    rw [hn, Nat.add_sub_cancel_left]
    cases e : xs with
    | nil =>
      have zero : before = 0 := by rw [← len, e]; rfl
      subst zero
      refine .inr ⟨?_, by simp, ?_⟩
      · rw [show depth 0 = 0 from rfl, Nat.zero_add]
        exact listHigher_hollow n
      · rintro rfl
        simp at grown
        omega
    | cons x rest =>
      rw [← e]
      refine .inl ?_
      rw [listHigher_keeps _ _ (by simp [e]) (by rw [len]; exact depth_enough before), List.take_of_length_le (by omega)]

/-! ## Values and edits -/

/-- A state with nothing missing. -/
def Whole (t : Tree) : Prop := t.good = true ∧ t.whole = true

/-- Salts of 16 bytes, if there are any. -/
def SaltOk (salted : Option Salted) : Prop := ∀ s, salted = some s → s.salt.size = 16

theorem saltOf_size {salted : Option Salted} (h : SaltOk salted) : (saltOf salted).size = 16 := by
  cases salted with
  | none => simp only [saltOf, noSalt, zeros, ByteArray.size, Option.map_none, Option.getD_none, Array.size_replicate]
  | some s => exact h s rfl
theorem first16 {d : ByteArray} (h : d.size = 32) : (d.extract 0 16).size = 16 := by
  rw [ByteArray.size_extract, h]; rfl
theorem member_salt (wide : ∀ b, (hash b).size = 32) (s : Salted) (place : Digest32) : (s.member hash place).salt.size = 16 := first16 (wide _)
theorem member_saltOk (wide : ∀ b, (hash b).size = 32) (salted : Option Salted) (place : Digest32) : SaltOk (salted.map (·.member hash place)) := by
  intro s h
  cases salted with
  | none => cases h
  | some t => cases h; exact member_salt wide _ _
theorem item_saltOk (wide : ∀ b, (hash b).size = 32) (salted : Option Salted) (i : Nat) : SaltOk (salted.map (·.item hash i)) := by
  intro s h
  cases salted with
  | none => cases h
  | some t => cases h; exact member_salt wide _ _
theorem saltFits_ok {salted : Option Salted} (h : SaltOk salted) : saltFits (salted.map (·.salt)) = true := by
  cases salted with
  | none => rfl
  | some s => simp [saltFits, h s rfl]

theorem closeTop_map {n : Nat} {salted : Option Salted} {root t : Tree} (salt : SaltOk salted) (fits : root.fits (.map []) = true) (whole : root.whole = true)
    (count : countFits root n = true) (h : closeTop .map n (saltOf salted) root = .ok t) : Whole t := by
  unfold closeTop at h
  split at h <;> cases h
  refine ⟨?_, whole⟩
  simp only [Tree.good, Tree.fits, Place.isNode, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨⟨saltOf_size salt, ‹_›⟩, trivial⟩, fits, count⟩
theorem closeTop_list {n : Nat} {salted : Option Salted} {root t : Tree} (salt : SaltOk salted) (fits : root.fits (.list false (depth n) n) = true) (whole : root.whole = true)
    (h : closeTop .list n (saltOf salted) root = .ok t) : Whole t := by
  unfold closeTop at h
  split at h <;> cases h
  refine ⟨?_, whole⟩
  simp only [Tree.good, Tree.fits, Place.isNode, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨⟨saltOf_size salt, ‹_›⟩, trivial⟩, fits⟩

theorem cutPieces_length (n : Nat) (b : ByteArray) : (cutPieces n b).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [cutPieces, ih]

theorem longTree_keeps (wide : ∀ b, (hash b).size = 32) {kind : Kind} {b : ByteArray} {salted : Option Salted} {t : Tree} (salt : SaltOk salted)
    (h : longTree hash kind b salted = .ok t) : Whole t := by
  unfold longTree at h
  split at h
  · cases h
  rename_i long
  have kinds : kind = .text ∨ kind = .bytes := Decidable.byContradiction fun h => long (.inl h)
  have large : pieceBytes < b.size := Nat.lt_of_not_le fun h => long (.inr h)
  simp only at h
  generalize hp : ((cutPieces (piecesOf b.size) b).zipIdx.map fun (b, i) => Tree.piece (salted.map fun (s : Salted) => (s.item hash i).salt) b) = pieces at h
  have len : pieces.length = piecesOf b.size := by rw [← hp, List.length_map, List.length_zipIdx, cutPieces_length]
  have fits := listOf_fits true (depth pieces.length) (depth_enough pieces.length) fun x hx => by
    rw [← hp] at hx
    obtain ⟨⟨c, i⟩, _, rfl⟩ := List.mem_map.mp hx
    refine ⟨?_, rfl⟩
    simp only [Tree.fits]
    have := saltFits_ok (item_saltOk wide salted i)
    rwa [Option.map_map] at this
  rw [len] at fits h
  unfold closeTop at h
  split at h <;> cases h
  refine ⟨?_, fits.2⟩
  simp only [Tree.good, Tree.fits, Place.isNode, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨⟨saltOf_size salt, ‹_›⟩, trivial⟩, ?_⟩
  rcases kinds with rfl | rfl <;> simp only [Bool.and_eq_true, decide_eq_true_eq] <;> exact ⟨large, fits.1⟩

mutual
/-- **What is built of a value is a state**, with nothing missing. -/
theorem treeOf_keeps (wide : ∀ b, (hash b).size = 32) : ∀ (v : Val) {salted : Option Salted} {t : Tree}, SaltOk salted → treeOf hash v salted = .ok t → Whole t
  | .plain b, salted, t, salt, h => by
    simp only [treeOf] at h
    cases h
    refine ⟨?_, rfl⟩
    simp only [Tree.good, Tree.fits, Place.isNode, Bool.and_true]
    exact saltFits_ok salt
  | .long kind b, salted, t, salt, h => by simp only [treeOf] at h; exact longTree_keeps wide salt h
  | .list xs, salted, t, salt, h => by
    simp only [treeOf] at h
    obtain ⟨items, hi, h⟩ := bind_eq h
    have fits := listOf_fits false (depth items.length) (depth_enough items.length) (itemsOf_keeps wide xs hi)
    exact closeTop_list salt fits.1 fits.2 h
  | .map kvs, salted, t, salt, h => by
    simp only [treeOf] at h
    obtain ⟨entries, he, h⟩ := bind_eq h
    obtain ⟨root, hr, h⟩ := bind_eq h
    obtain ⟨part, perm⟩ := mapOf_keeps 256 (turns := []) rfl (entriesOf_keeps wide kvs he) hr
    refine closeTop_map salt ?_ part.2 ?_ h
    · cases e : root.isEmpty with
      | false => exact part.1 e
      | true => rw [isEmpty_true e]; rfl
    · simp [countFits, part.places.2.2, perm.length_eq]
theorem itemsOf_keeps (wide : ∀ b, (hash b).size = 32) : ∀ (xs : List Val) {i : Nat} {salted : Option Salted} {ts : List Tree}, itemsOf hash xs i salted = .ok ts → ∀ t ∈ ts, Item false t
  | [], i, salted, ts, h => by simp only [itemsOf] at h; cases h; simp
  | x :: xs, i, salted, ts, h => by
    simp only [itemsOf] at h
    obtain ⟨t, ht, h⟩ := bind_eq h
    obtain ⟨rest, hr, h⟩ := bind_eq h
    cases h
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · have := treeOf_keeps wide x (item_saltOk wide salted i) ht
      exact good_item this.1 this.2
    · exact itemsOf_keeps wide xs hr u hu
theorem entriesOf_keeps (wide : ∀ b, (hash b).size = 32) : ∀ (kvs : List (ByteArray × Val)) {salted : Option Salted} {es : List (Digest32 × Tree)}, entriesOf hash kvs salted = .ok es → ∀ e ∈ es, Entry [] e
  | [], salted, es, h => by simp only [entriesOf] at h; cases h; simp
  | (k, v) :: kvs, salted, es, h => by
    simp only [entriesOf] at h
    obtain ⟨t, ht, h⟩ := bind_eq h
    obtain ⟨rest, hr, h⟩ := bind_eq h
    cases h
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨wide _, agrees_nil _, treeOf_keeps wide v (member_saltOk wide salted _) ht⟩
    · exact entriesOf_keeps wide kvs hr u hu
end

theorem map_eq {α β : Type} {x : Read α} {f : α → β} {b : β} (h : x.map f = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | ok a => cases h; exact ⟨a, rfl, rfl⟩
  | error => cases h

/-- An edit at a place leaves a state there. -/
def Keeps (hash : Hash) (e : Edits) : Prop :=
  ∀ {old : Option Tree} {salted : Option Salted} {t : Tree}, (∀ o, old = some o → Whole o) → SaltOk salted → edited hash old e salted = .ok t → Whole t

theorem membersEdited_keeps (wide : ∀ b, (hash b).size = 32) {steps : List (ByteArray × Edits)} (ih : ∀ p ∈ steps, Keeps hash p.2) {root : Tree}
    (fits : root.fits (.map []) = true) (whole : root.whole = true) {salted : Option Salted} : ∀ {cs : List Change}, membersEdited hash root steps salted = .ok cs → ∀ c ∈ cs, ChangeOk [] c := by
  induction steps with
  | nil => intro cs h; simp only [membersEdited] at h; cases h; simp
  | cons p rest tail =>
    intro cs h
    obtain ⟨step, e⟩ := p
    have old : ∀ {was : Option Tree}, mapGet (hash (.key step)) 0 root = .ok was → ∀ o, was = some o → Whole o := by
      intro was h o e
      subst e
      have clear := mapGet_clear (hash (.key step)) 0 (t := root) (turns := []) fun _ => fits
      rw [h] at clear
      exact ⟨clear o rfl, (whole_mapGet _ whole 0).2 o h⟩
    have main : ∃ new more, cs = (hash (.key step), new) :: more ∧ membersEdited hash root rest salted = .ok more ∧ ∀ v, new = some v → Whole v := by
      cases e with
      | gone =>
        simp only [membersEdited] at h
        obtain ⟨new, hn, h⟩ := bind_eq h
        obtain ⟨more, hm, h⟩ := bind_eq h
        cases h; cases hn
        exact ⟨_, _, rfl, hm, by simp⟩
      | set v =>
        simp only [membersEdited] at h
        obtain ⟨new, hn, h⟩ := bind_eq h
        obtain ⟨more, hm, h⟩ := bind_eq h
        obtain ⟨t, ht, rfl⟩ := map_eq hn
        cases h
        exact ⟨_, _, rfl, hm, fun v e => by cases e; exact treeOf_keeps wide _ (member_saltOk wide salted _) ht⟩
      | _ =>
        simp only [membersEdited] at h
        obtain ⟨new, hn, h⟩ := bind_eq h
        obtain ⟨more, hm, h⟩ := bind_eq h
        obtain ⟨was, hw, hn⟩ := bind_eq hn
        obtain ⟨t, ht, rfl⟩ := map_eq hn
        cases h
        exact ⟨_, _, rfl, hm, fun v e => by cases e; exact ih _ List.mem_cons_self (old hw) (member_saltOk wide salted _) ht⟩
    obtain ⟨new, more, rfl, hm, ok⟩ := main
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨wide _, agrees_nil _, ok⟩
    · exact tail (fun p m => ih p (List.mem_cons_of_mem _ m)) hm c hc

theorem itemsEdited_keeps (wide : ∀ b, (hash b).size = 32) {steps : List (ByteArray × Edits)} (ih : ∀ p ∈ steps, Keeps hash p.2) {root : Tree} {n : Nat}
    (fits : root.fits (.list false (depth n) n) = true) (whole : root.whole = true) {salted : Option Salted} : ∀ {cs : List (Nat × Option Tree)}, itemsEdited hash root n steps salted = .ok cs →
    ∀ c ∈ cs, ∀ v, c.2 = some v → Whole v := by
  induction steps with
  | nil => intro cs h; simp only [itemsEdited] at h; cases h; simp
  | cons p rest tail =>
    intro cs h
    obtain ⟨step, e⟩ := p
    have old : ∀ {i : Nat} {was : Option Tree}, (if i < n then (listGet (depth n) root i).map some else .ok none : Read (Option Tree)) = .ok was → ∀ o, was = some o → Whole o := by
      intro i was h o e
      subst e
      split at h
      · obtain ⟨t, ht, e⟩ := map_eq h
        cases e
        have clear := listGet_clear _ fits ‹_› (depth_enough n)
        rw [ht] at clear
        exact ⟨item_good clear, (whole_listGet _ whole _).2 _ ht⟩
      · cases h
    have main : ∃ i new more, cs = (i, new) :: more ∧ itemsEdited hash root n rest salted = .ok more ∧ ∀ v, new = some v → Whole v := by
      cases e with
      | gone =>
        simp only [itemsEdited] at h
        split at h
        · obtain ⟨new, hn, h⟩ := bind_eq h
          obtain ⟨more, hm, h⟩ := bind_eq h
          cases h; cases hn
          exact ⟨_, _, _, rfl, hm, by simp⟩
        · cases h
      | set v =>
        simp only [itemsEdited] at h
        split at h
        · obtain ⟨new, hn, h⟩ := bind_eq h
          obtain ⟨more, hm, h⟩ := bind_eq h
          obtain ⟨t, ht, rfl⟩ := map_eq hn
          cases h
          exact ⟨_, _, _, rfl, hm, fun v e => by cases e; exact treeOf_keeps wide _ (item_saltOk wide salted _) ht⟩
        · cases h
      | _ =>
        simp only [itemsEdited] at h
        split at h
        · obtain ⟨new, hn, h⟩ := bind_eq h
          obtain ⟨more, hm, h⟩ := bind_eq h
          cases h
          refine ⟨_, _, _, rfl, hm, ?_⟩
          have last : ∀ {i : Nat} {x : Read (Option Tree)} {e : Edits}, Keeps hash e → (∀ {was}, x = .ok was → ∀ o, was = some o → Whole o) →
              (do (edited hash (← x) e (salted.map (·.item hash i))).map some : Read (Option Tree)) = .ok new → ∀ v, new = some v → Whole v := by
            intro i x e k old h v ev
            obtain ⟨was, hw, h⟩ := bind_eq h
            obtain ⟨t, ht, rfl⟩ := map_eq h
            cases ev
            exact k (old hw) (item_saltOk wide salted _) ht
          split at hn
          · rename_i lt
            exact last (ih _ List.mem_cons_self) (fun hw => old (by rw [ite_eq_left lt]; exact hw)) hn
          · exact last (ih _ List.mem_cons_self) (fun hw => by cases hw; simp) hn
        · cases h
    obtain ⟨i, new, more, rfl, hm, ok⟩ := main
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ok
    · exact tail (fun p m => ih p (List.mem_cons_of_mem _ m)) hm c hc

theorem edited_keeps (wide : ∀ b, (hash b).size = 32) : ∀ (e : Edits), Keeps hash e
  | .gone, old, salted, t, _, _, h => by simp only [edited] at h; cases h
  | .set v, old, salted, t, _, salt, h => by simp only [edited] at h; exact treeOf_keeps wide v salt h
  | .record b, old, salted, t, _, _, h => by
    simp only [edited] at h
    split at h <;> cases h
    exact ⟨by simp [Tree.good, Tree.fits, Place.isNode, *], rfl⟩
  | .inside steps, none, salted, t, _, _, h => by simp only [edited] at h; cases h
  | .inside steps, some old, salted, t, was, salt, h => by
    have below : ∀ p ∈ steps, Keeps hash p.2 := fun p m => edited_keeps wide p.2
    obtain ⟨good, whole⟩ := was old rfl
    cases old with
    | top k n s root => cases k with
      | map =>
        simp only [Tree.good, Tree.fits, Bool.and_eq_true] at good
        simp only [edited] at h
        obtain ⟨_, _, h⟩ := bind_eq h
        obtain ⟨cs, hc, h⟩ := bind_eq h
        obtain ⟨once, h⟩ := need_ok h
        obtain ⟨m, hm, h⟩ := bind_eq h
        obtain ⟨root', hr, h⟩ := bind_eq h
        obtain ⟨fits, whole', count⟩ := map_keeps (.inl good.2.1) whole good.2.2 (by simpa using once) (membersEdited_keeps wide below good.2.1 whole hc) hm hr
        exact closeTop_map salt fits whole' count h
      | list =>
        simp only [Tree.good, Tree.fits, Bool.and_eq_true] at good
        simp only [edited] at h
        obtain ⟨_, _, h⟩ := bind_eq h
        obtain ⟨cs, hc, h⟩ := bind_eq h
        obtain ⟨_, h⟩ := need_ok h
        obtain ⟨root', hr, h⟩ := bind_eq h
        have ok := itemsEdited_keeps wide below good.2 whole hc
        obtain ⟨fits, whole'⟩ := list_keeps good.2 whole (fun c m => by
          obtain ⟨⟨i, x⟩, hx, e⟩ := List.mem_filterMap.mp m
          cases x with
          | none => cases e
          | some v => cases e; have := ok _ hx v rfl; exact good_item this.1 this.2) hr
        exact closeTop_list salt fits whole' h
      | _ => simp only [edited] at h; cases h
    | _ => simp only [edited] at h; cases h
termination_by e => sizeOf e
decreasing_by
  have := List.sizeOf_lt_of_mem m
  obtain ⟨_, _⟩ := p
  simp only [Prod.mk.sizeOf_spec, Edits.inside.sizeOf_spec] at *
  omega

/-- **An edit of a state leaves a state**, with nothing missing. So any number of edits do. -/
theorem treeEdited_keeps (wide : ∀ b, (hash b).size = 32) {t t' : Tree} {edits : List (List ByteArray × Edits)} {salted : Option Salted} (state : Whole t) (salt : SaltOk salted)
    (h : t.edited hash edits salted = .ok t') : Whole t' := by
  unfold Tree.edited at h
  obtain ⟨all, _, h⟩ := bind_eq h
  cases all with
  | none => cases h; exact state
  | some e => exact edited_keeps wide e (fun _ e => by cases e; exact state) salt h

end ChronologLedger.StateTree

import ChronologLedger.StateTree

/-!
# What a part of a state says is true of the whole

Everything here is over any hash. `Apart` is the one assumption: among the nodes in question no two have one hash,
and none has that of an empty part.
-/

namespace ChronologLedger.StateTree

variable {hash : Hash}

/-- No collision among these. -/
structure Apart (hash : Hash) (blocks : List Block) : Prop where
  inj : ∀ x ∈ blocks, ∀ y ∈ blocks, hash x = hash y → x = y
  full : ∀ x ∈ blocks, hash x ≠ emptyDigest

theorem Apart.sub {xs ys : List Block} (h : Apart hash ys) (s : ∀ x ∈ xs, x ∈ ys) : Apart hash xs :=
  ⟨fun x hx y hy => h.inj x (s x hx) y (s y hy), fun x hx => h.full x (s x hx)⟩

/-- `w` is `t` with some of its parts closed. -/
inductive Opens (hash : Hash) : Tree → Tree → Prop where
  | stub {t : Tree} (some : t.isEmpty = false) : Opens hash (.stub (t.digest hash)) t
  | value (b) : Opens hash (.value b) (.value b)
  | piece (b) : Opens hash (.piece b) (.piece b)
  | record (b) : Opens hash (.record b) (.record b)
  | top (k n) {r r' : Tree} (h : Opens hash r r') : Opens hash (.top k n r) (.top k n r')
  | blind (s) {t t' : Tree} (h : Opens hash t t') : Opens hash (.blind s t) (.blind s t')
  | empty : Opens hash .empty .empty
  | leaf (p) {v v' : Tree} (h : Opens hash v v') : Opens hash (.leaf p v) (.leaf p v')
  | inner {l l' r r' : Tree} (hl : Opens hash l l') (hr : Opens hash r r') : Opens hash (.inner l r) (.inner l' r')
  | blank (n) : Opens hash (.blank n) (.blank n)
  | pair {l l' r r' : Tree} (hl : Opens hash l l') (hr : Opens hash r r') : Opens hash (.pair l r) (.pair l' r')

theorem Opens.digest {w t : Tree} (h : Opens hash w t) : w.digest hash = t.digest hash := by
  induction h <;> simp_all [Tree.digest]

theorem Opens.refl (t : Tree) : Opens hash t t := by
  induction t with
  | stub d => exact .stub (t := .stub d) rfl
  | value => exact .value ..
  | piece => exact .piece ..
  | record => exact .record ..
  | top _ _ _ ih => exact .top _ _ ih
  | blind _ _ ih => exact .blind _ ih
  | empty => exact .empty
  | leaf _ _ ih => exact .leaf _ ih
  | inner _ _ hl hr => exact .inner hl hr
  | blank => exact .blank ..
  | pair _ _ hl hr => exact .pair hl hr

theorem Opens.isEmpty {w t : Tree} (h : Opens hash w t) : w.isEmpty = t.isEmpty := by
  cases h <;> simp_all [Tree.isEmpty]

/-- A whole state has nothing more to open. -/
theorem Opens.of_whole {w t : Tree} (h : Opens hash w t) (all : w.whole = true) : w = t := by
  induction h <;> simp_all [Tree.whole]

/-! ## Two parts of one state fit together -/

theorem blank_apart {n : Nat} (apart : Apart hash (blankBlocks hash (n + 1))) : blankDigest hash (n + 1) ≠ emptyDigest :=
  apart.full _ (by simp [blankBlocks])

/-- A node one can see. -/
def Tree.shown : Tree → Bool
  | .blank _ | .stub _ => false
  | _ => true

/-- Where nothing is, there is nothing else. -/
theorem no_blank {t : Tree} {n : Nat} {place : Place} (ft : t.fits place = true) (fb : (Tree.blank n).fits place = true)
    (other : t.shown = true) : False := by
  cases place with
  | node | map | under => simp [Tree.fits] at fb
  | list p level count =>
    simp only [Tree.fits, Bool.and_eq_true, beq_iff_eq] at fb
    obtain ⟨rfl, rfl⟩ := fb
    cases t with
    | blank | stub => simp [Tree.shown] at other
    | pair l r => cases n <;> simp [Tree.fits] at ft
    | piece => cases n <;> simp [Tree.fits] at ft
    | _ => cases p <;> simp [Tree.fits, Place.open_, Place.takesBlind] at ft

theorem Apart.head {x y : Block} {xs ys : List Block} (h : Apart hash ((x :: xs) ++ (y :: ys))) (same : hash x = hash y) : x = y :=
  h.inj _ (by simp) _ (by simp) same
theorem Apart.below {x y : Block} {xs ys : List Block} (h : Apart hash ((x :: xs) ++ (y :: ys))) : Apart hash (xs ++ ys) :=
  h.sub fun z hz => by simp only [List.mem_append, List.mem_cons] at hz ⊢; exact hz.elim (.inl ∘ .inr) (.inr ∘ .inr)
theorem Apart.left {a b c d : List Block} (h : Apart hash ((a ++ b) ++ (c ++ d))) : Apart hash (a ++ c) :=
  h.sub fun z hz => by simp only [List.mem_append] at hz ⊢; exact hz.elim (.inl ∘ .inl) (.inr ∘ .inl)
theorem Apart.right {a b c d : List Block} (h : Apart hash ((a ++ b) ++ (c ++ d))) : Apart hash (b ++ d) :=
  h.sub fun z hz => by simp only [List.mem_append] at hz ⊢; exact hz.elim (.inl ∘ .inr) (.inr ∘ .inr)

theorem isEmpty_true {t : Tree} (h : t.isEmpty = true) : t = .empty := by
  cases t <;> first | rfl | simp [Tree.isEmpty] at h

/-- A part of a map that has the digest of an empty one is empty. -/
theorem empty_only {t : Tree} {p : Bool} {turns : List Bool} (fits : t.isEmpty = false → t.fits (.map p turns) = true) (apart : Apart hash (t.blocks hash))
    (same : t.digest hash = emptyDigest) : t = .empty := by
  cases t with
  | empty => rfl
  | stub d =>
    have := fits rfl
    simp only [Tree.fits, Bool.and_eq_true, bne_iff_ne] at this
    exact absurd same this.2
  | blank | value | piece | record | top | pair | blind => have := fits rfl; simp [Tree.fits, Place.open_, Place.takesBlind] at this
  | _ => exact absurd same (apart.full _ (by simp [Tree.blocks]))

/-- What `merge` says, for one tree. -/
def Merges (hash : Hash) (a : Tree) : Prop := ∀ (b : Tree) (place : Place), a.fits place = true → b.fits place = true →
  a.digest hash = b.digest hash → Apart hash (a.blocks hash ++ b.blocks hash) → ∃ u, Opens hash a u ∧ Opens hash b u

theorem Merges.stub (d : Digest32) : Merges hash (.stub d) := by
  intro b place fa fb same _
  refine ⟨b, ?_, .refl b⟩
  simp only [Tree.digest] at same
  subst same
  refine .stub ?_
  cases b <;> first | rfl | skip
  cases place <;> simp_all [Tree.fits, Tree.digest]

/-- A part of a map that may be empty. -/
theorem Merges.part {x y : Tree} {p : Bool} {turns : List Bool} (ih : Merges hash x) (fx : x.isEmpty = false → x.fits (.map p turns) = true)
    (fy : y.isEmpty = false → y.fits (.map p turns) = true) (same : x.digest hash = y.digest hash)
    (apart : Apart hash (x.blocks hash ++ y.blocks hash)) : ∃ u, Opens hash x u ∧ Opens hash y u := by
  cases ex : x.isEmpty with
  | true =>
    cases isEmpty_true ex
    cases empty_only fy (apart.sub fun _ h => List.mem_append_right _ h) same.symm
    exact ⟨_, .refl _, .refl _⟩
  | false => cases ey : y.isEmpty with
    | true =>
      cases isEmpty_true ey
      cases empty_only fx (apart.sub fun _ h => List.mem_append_left _ h) same
      exact ⟨_, .refl _, .refl _⟩
    | false => exact ih y _ (fx ex) (fy ey) same apart

/-- What an inner part of a map says of its two sides. -/
theorem inner_fits {l r : Tree} {place : Place} (h : (Tree.inner l r).fits place = true) : ∃ p turns, place = .map p turns ∧ turns.length < 256 ∧
    (l.isEmpty = false → l.fits (.map p (turns ++ [false])) = true) ∧ (r.isEmpty = false → r.fits (.map p (turns ++ [true])) = true) ∧
    (l.isEmpty = true → r.isInner = true) ∧ (r.isEmpty = true → l.isInner = true) := by
  cases place <;> simp only [Tree.fits, Bool.and_eq_true, Bool.false_eq_true, decide_eq_true_eq] at h
  refine ⟨_, _, rfl, h.1.1, ?_, ?_, ?_, ?_⟩ <;> intro e <;> simp_all

/-- And one of a list. -/
theorem pair_fits {l r : Tree} {place : Place} (h : (Tree.pair l r).fits place = true) : ∃ p level count, place = .list p (level + 1) count ∧ 0 < count ∧
    l.fits (.list p level (min count (2 ^ level))) = true ∧ r.fits (.list p level (count - 2 ^ level)) = true := by
  cases place with
  | list p level count => cases level with
    | zero => simp [Tree.fits] at h
    | succ level =>
      simp only [Tree.fits, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨p, level, count, rfl, h.1.1, h.1.2, h.2⟩
  | _ => simp [Tree.fits] at h

/-- Two trees with one root, each with the shape of a state, are parts of one. -/
theorem merge (a : Tree) : Merges hash a := by
  -- The other one is a stub, is empty, or stands where nothing is
  have easy : ∀ {a b : Tree} {x : Block} {xs : List Block} {place : Place}, a.blocks hash = x :: xs → a.digest hash = hash x → a.fits place = true → b.fits place = true →
      a.digest hash = b.digest hash → Apart hash (a.blocks hash ++ b.blocks hash) → a.shown = true →
      (∃ u, Opens hash a u ∧ Opens hash b u) ∨ ∃ y ys, b.blocks hash = y :: ys ∧ b.digest hash = hash y ∧ x = y ∧ b.isEmpty = false ∧ ∀ n, b ≠ .blank n := by
    intro a b x xs place ba da fa fb same apart other
    cases b with
    | stub d => obtain ⟨u, h, k⟩ := Merges.stub d a place fb fa same.symm (by simpa [Tree.blocks] using apart); exact .inl ⟨u, k, h⟩
    | empty => exact absurd (da ▸ same) (apart.full _ (by simp [ba]))
    | blank n => exact (no_blank fa fb other).elim
    | _ =>
      refine .inr ⟨_, _, rfl, rfl, ?_, rfl, by simp⟩
      rw [ba] at apart
      exact apart.head (da ▸ same)
  induction a with
  | stub d => exact .stub d
  | value x | piece x | record x =>
    intro b place fa fb same apart
    refine (easy rfl rfl fa fb same apart rfl).elim id fun ⟨y, ys, bb, db, e, _, nb⟩ => ?_
    cases b <;> simp only [Tree.blocks, List.cons.injEq, reduceCtorEq] at bb
    case blank => exact absurd rfl (nb _)
    all_goals
      obtain ⟨rfl, -⟩ := bb
      cases e <;> exact ⟨_, .refl _, .refl _⟩
  | empty =>
    intro b place fa fb same apart
    cases b with
    | stub d => obtain ⟨u, h, k⟩ := Merges.stub d _ place fb fa same.symm (by simpa [Tree.blocks] using apart); exact ⟨u, k, h⟩
    | empty => exact ⟨_, .refl _, .refl _⟩
    | blank n => exact (no_blank fa fb rfl).elim
    | _ => exact absurd same.symm (apart.full _ (by simp [Tree.blocks]))
  | blank n =>
    intro b place fa fb same apart
    cases b with
    | stub d => obtain ⟨u, h, k⟩ := Merges.stub d _ place fb fa same.symm (by simpa [Tree.blocks] using apart); exact ⟨u, k, h⟩
    | blank m =>
      cases place <;> simp only [Tree.fits, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at fa fb
      obtain ⟨_, rfl⟩ := fa
      obtain ⟨_, rfl⟩ := fb
      exact ⟨_, .refl _, .refl _⟩
    | _ => exact (no_blank fb fa rfl).elim
  | top k n root ih =>
    intro b place fa fb same apart
    refine (easy rfl rfl fa fb same apart rfl).elim id fun ⟨y, ys, bb, db, e, _, nb⟩ => ?_
    cases b <;> simp only [Tree.blocks, List.cons.injEq, reduceCtorEq] at bb
    case blank => exact absurd rfl (nb _)
    all_goals
      obtain ⟨rfl, -⟩ := bb
      try cases e
    case top =>
      injection e with e1 e2 e4
      subst e1 e2
      have inside : ∀ {root' : Tree}, (Tree.top k n root').fits place = true → root.digest hash = root'.digest hash →
          Apart hash (root.blocks hash ++ root'.blocks hash) → ∃ u, Opens hash root u ∧ Opens hash root' u := by
        intro root' fb e4 near
        cases o : place.open_ with
        | none => simp [Tree.fits, o] at fa
        | some hidden =>
          cases k <;> simp only [Tree.fits, o, Bool.and_eq_true] at fa fb
          · exact ih _ _ fa.2.1 fb.2.1 e4 near
          · exact ih _ _ fa.2 fb.2 e4 near
          · exact ih _ _ fa.2.2 fb.2.2 e4 near
          · exact ih _ _ fa.2.2 fb.2.2 e4 near
      obtain ⟨u, hu, hu'⟩ := inside fb e4 apart.below
      exact ⟨_, .top _ _ hu, .top _ _ hu'⟩
  | blind s t ih =>
    intro b place fa fb same apart
    refine (easy rfl rfl fa fb same apart rfl).elim id fun ⟨y, ys, bb, db, e, _, nb⟩ => ?_
    cases b <;> simp only [Tree.blocks, List.cons.injEq, reduceCtorEq] at bb
    case blank => exact absurd rfl (nb _)
    all_goals
      obtain ⟨rfl, -⟩ := bb
      try cases e
    case blind s' t' =>
      injection e with e1 e2
      subst e1
      simp only [Tree.fits, Bool.and_eq_true] at fa fb
      obtain ⟨u, hu, hu'⟩ := ih _ _ fa.2 fb.2 e2 apart.below
      exact ⟨_, .blind _ hu, .blind _ hu'⟩
  | leaf p v ih =>
    intro b place fa fb same apart
    refine (easy rfl rfl fa fb same apart rfl).elim id fun ⟨y, ys, bb, db, e, _, nb⟩ => ?_
    cases b <;> simp only [Tree.blocks, List.cons.injEq, reduceCtorEq] at bb
    case blank => exact absurd rfl (nb _)
    all_goals
      obtain ⟨rfl, -⟩ := bb
      try cases e
    case leaf p' v' =>
      injection e with e1 e2
      subst e1
      cases place <;> simp only [Tree.fits, Bool.and_eq_true, Bool.false_eq_true] at fa fb
      obtain ⟨u, hu, hu'⟩ := ih _ _ fa.2 fb.2 e2 apart.below
      exact ⟨_, .leaf _ hu, .leaf _ hu'⟩
  | inner l r hl hr =>
    intro b place fa fb same apart
    refine (easy rfl rfl fa fb same apart rfl).elim id fun ⟨y, ys, bb, db, e, _, nb⟩ => ?_
    cases b <;> simp only [Tree.blocks, List.cons.injEq, reduceCtorEq] at bb
    case blank => exact absurd rfl (nb _)
    all_goals
      obtain ⟨rfl, -⟩ := bb
      try cases e
    case inner l' r' =>
      injection e with e1 e2
      obtain ⟨p, turns, rfl, _, fl, fr, _⟩ := inner_fits fa
      obtain ⟨_, _, pl, _, fl', fr', _⟩ := inner_fits fb
      cases pl
      obtain ⟨u, hu, hu'⟩ := hl.part fl fl' e1 apart.below.left
      obtain ⟨v, hv, hv'⟩ := hr.part fr fr' e2 apart.below.right
      exact ⟨_, .inner hu hv, .inner hu' hv'⟩
  | pair l r hl hr =>
    intro b place fa fb same apart
    refine (easy rfl rfl fa fb same apart rfl).elim id fun ⟨y, ys, bb, db, e, _, nb⟩ => ?_
    cases b <;> simp only [Tree.blocks, List.cons.injEq, reduceCtorEq] at bb
    case blank => exact absurd rfl (nb _)
    all_goals
      obtain ⟨rfl, -⟩ := bb
      try cases e
    case pair l' r' =>
      injection e with e1 e2
      obtain ⟨p, level, count, rfl, _, fl, fr⟩ := pair_fits fa
      obtain ⟨_, _, _, pl, _, fl', fr'⟩ := pair_fits fb
      cases pl
      obtain ⟨u, hu, hu'⟩ := hl _ _ fl fl' e1 apart.below.left
      obtain ⟨v, hv, hv'⟩ := hr _ _ fr fr' e2 apart.below.right
      exact ⟨_, .pair hu hv, .pair hu' hv'⟩

theorem merge_good {a b : Tree} (ga : a.good = true) (gb : b.good = true) (same : a.digest hash = b.digest hash)
    (apart : Apart hash (a.blocks hash ++ b.blocks hash)) : ∃ u, Opens hash a u ∧ Opens hash b u := by
  -- A closed root is no other in a private state
  have closed : ∀ {d : Digest32} (p q : Bool), (Tree.stub d).fits (.node p) = true → (Tree.stub d).fits (.node q) = true := fun _ _ h => by simpa [Tree.fits] using h
  unfold Tree.good at ga gb
  cases a with
  | stub d => exact merge _ _ _ (closed _ _ ga) gb same apart
  | _ =>
    cases b with
    | stub d => exact merge _ _ _ ga (closed _ _ gb) same apart
    | empty | leaf | inner | blank | pair | piece => simp [Tree.fits] at gb
    | _ =>
      first
      | (simp [Tree.fits, Tree.isBlind] at ga; done)
      | exact merge _ _ _ ga gb same apart
      | (simp only [Tree.digest, Tree.blocks] at same apart; cases Apart.head apart same)

/-- **One root, one state.** Two whole states with one root are the same. -/
theorem one_state {a b : Tree} (ga : a.good = true) (gb : b.good = true) (wa : a.whole = true) (wb : b.whole = true)
    (same : a.digest hash = b.digest hash) (apart : Apart hash (a.blocks hash ++ b.blocks hash)) : a = b := by
  obtain ⟨u, hu, hu'⟩ := merge_good ga gb same apart
  rw [hu.of_whole wa, hu'.of_whole wb]

/-! ## What is done to a part comes out as on the whole -/

/-- What `x` gives for a part of a state, `y` gives for more of it, unless a part was missing. -/
def Shows {α β : Type} (R : α → β → Prop) : Read α → Read β → Prop
  | .ok a, y => ∃ b, y = .ok b ∧ R a b
  | .error (.missing _), _ => True
  | .error e, y => y = .error e

variable {α β γ δ : Type}

theorem Shows.bind {R : α → β → Prop} {S : γ → δ → Prop} {x : Read α} {y : Read β} {f : α → Read γ} {g : β → Read δ}
    (h : Shows R x y) (k : ∀ a b, R a b → Shows S (f a) (g b)) : Shows S (x >>= f) (y >>= g) := by
  match x, h with
  | .ok a, ⟨b, hy, r⟩ => subst hy; exact k a b r
  | .error (.missing _), _ => trivial
  | .error (.witness _), h | .error (.edit _), h | .error (.value _), h => subst h; exact rfl

theorem Shows.ok {R : α → β → Prop} {a : α} {b : β} (r : R a b) : Shows R (.ok a) (.ok b) := ⟨b, rfl, r⟩
theorem Shows.pure {R : α → β → Prop} {a : α} {b : β} (r : R a b) : Shows R (Pure.pure a) (Pure.pure b) := ⟨b, rfl, r⟩
theorem Shows.error {R : α → β → Prop} {e : Err} : Shows R (.error e) (.error e) := by
  cases e <;> first | trivial | exact rfl
theorem Shows.map {R : α → β → Prop} {S : γ → δ → Prop} {x : Read α} {y : Read β} {f : α → γ} {g : β → δ}
    (h : Shows R x y) (k : ∀ a b, R a b → S (f a) (g b)) : Shows S (x.map f) (y.map g) := by
  match x, h with
  | .ok a, ⟨b, hy, r⟩ => subst hy; exact ⟨_, rfl, k a b r⟩
  | .error (.missing _), _ => trivial
  | .error (.witness _), h | .error (.edit _), h | .error (.value _), h => subst h; exact rfl
theorem Shows.same {R : α → α → Prop} (refl : ∀ a, R a a) (x : Read α) : Shows R x x := by
  cases x with
  | ok a => exact .ok (refl a)
  | error e => exact .error

/-- What is asked of both alike. -/
theorem Shows.need {R : α → β → Prop} {c : Prop} [Decidable c] {why : String} {f : PUnit → Read α} {g : PUnit → Read β} (h : c → Shows R (f ⟨⟩) (g ⟨⟩)) :
    Shows R (if c then f ⟨⟩ else throw (.edit why) >>= f) (if c then g ⟨⟩ else throw (.edit why) >>= g) := by
  split
  · exact h ‹_›
  · exact rfl

/-- Both nothing, or one a part of the other. -/
inductive OpensOpt (hash : Hash) : Option Tree → Option Tree → Prop where
  | none : OpensOpt hash none none
  | some {w t : Tree} (h : Opens hash w t) : OpensOpt hash (some w) (some t)

theorem mapGet_shows (place : Digest32) {w t : Tree} (h : Opens hash w t) (depth : Nat) :
    Shows (OpensOpt hash) (mapGet place depth w) (mapGet place depth t) := by
  induction h generalizing depth with
  | stub => simp [mapGet, Shows]
  | inner _ _ hl hr =>
    simp only [mapGet]
    split
    · exact hr _
    · exact hl _
  | leaf p h _ =>
    simp only [mapGet]
    split
    · exact .ok (.some h)
    · exact .ok .none
  | empty => exact .ok .none
  | _ => exact .error

theorem listGet_shows (level : Nat) {w t : Tree} (h : Opens hash w t) (index : Nat) :
    Shows (Opens hash) (listGet level w index) (listGet level t index) := by
  induction level generalizing w t index with
  | zero => exact .ok h
  | succ level ih =>
    cases h with
    | stub => simp [listGet, Shows]
    | pair hl hr =>
      simp only [listGet]
      split
      · exact ih hl _
      · exact ih hr _
    | _ => exact .error

theorem bareMember_shows (step : ByteArray) {w t : Tree} (h : Opens hash w t) :
    Shows (OpensOpt hash) (bareMember hash step w) (bareMember hash step t) := by
  cases h with
  | stub => simp [bareMember, Shows]
  | top k n h => cases k with
    | map => exact mapGet_shows _ h _
    | list =>
      simp only [bareMember]
      split
      · split
        · exact (listGet_shows _ h _).map fun _ _ h => .some h
        · exact .ok .none
      · exact .ok .none
    | _ => exact .ok .none
  | _ => exact .ok .none

theorem member_shows (step : ByteArray) {w t : Tree} (h : Opens hash w t) :
    Shows (OpensOpt hash) (w.member hash step) (t.member hash step) := by
  unfold Tree.member
  cases h with
  | stub => simp [Tree.bare, bareMember, Shows]
  | blind _ h => exact bareMember_shows step h
  | top _ _ h => exact bareMember_shows step (.top _ _ h)
  | _ => exact .ok .none

def Tree.isStub : Tree → Bool
  | .stub _ => true
  | _ => false

/-- What was found by a path is a node one can see. -/
def Found (hash : Hash) (w t : Option Tree) : Prop := OpensOpt hash w t ∧ ∀ v, w = some v → v.isStub = false

theorem at_shows (path : List ByteArray) {w t : Tree} (h : Opens hash w t) :
    Shows (Found hash) (w.at hash path) (t.at hash path) := by
  induction path generalizing w t with
  | nil =>
    simp only [Tree.at]
    cases h with
    | stub => simp [Tree.opened, Shows, Except.map]
    | value | piece | record | empty | blank => exact .ok ⟨.some (.refl _), fun _ e => by cases e; rfl⟩
    | top _ _ h => exact .ok ⟨.some (.top _ _ h), fun _ e => by cases e; rfl⟩
    | blind _ h => exact .ok ⟨.some (.blind _ h), fun _ e => by cases e; rfl⟩
    | leaf _ h => exact .ok ⟨.some (.leaf _ h), fun _ e => by cases e; rfl⟩
    | inner h k => exact .ok ⟨.some (.inner h k), fun _ e => by cases e; rfl⟩
    | pair h k => exact .ok ⟨.some (.pair h k), fun _ e => by cases e; rfl⟩
  | cons step rest ih =>
    simp only [Tree.at]
    refine (member_shows step h).bind fun a b r => ?_
    cases r with
    | none => exact .ok ⟨.none, fun _ e => by cases e⟩
    | some h => exact ih h

/-! ### Changing -/

/-- One entry or none, or not known. -/
def Tree.small : Tree → Bool
  | .empty | .leaf _ _ | .stub _ => true
  | _ => false

theorem join_inner {l r : Tree} (h : l.small = false ∨ r.small = false) : join l r = .ok (.inner l r) := by
  cases l <;> cases r <;> simp_all [Tree.small, join]
theorem join_full {l r : Tree} (hl : l.isEmpty = false) (hr : r.isEmpty = false) : join l r = .ok (.inner l r) := by
  cases l <;> cases r <;> simp_all [Tree.isEmpty, join]
theorem Opens.small {w t : Tree} (h : Opens hash w t) (big : w.small = false) : t.small = false := by
  cases h <;> simp_all [Tree.small]

theorem join_shows {l l' r r' : Tree} (hl : Opens hash l l') (hr : Opens hash r r') : Shows (Opens hash) (join l r) (join l' r') := by
  by_cases big : l.small = false ∨ r.small = false
  · rw [join_inner big, join_inner (big.imp hl.small hr.small)]
    exact .ok (.inner hl hr)
  · simp only [not_or, Bool.not_eq_false] at big
    cases el : l.isEmpty with
    | false => cases er : r.isEmpty with
      | false =>
        rw [join_full el er, join_full (hl.isEmpty ▸ el) (hr.isEmpty ▸ er)]
        exact .ok (.inner hl hr)
      | true =>
        cases isEmpty_true er
        cases hr
        cases hl <;> simp_all [Tree.small, Tree.isEmpty]
        · simp [join, Shows]
        · exact .ok (.leaf _ ‹_›)
    | true =>
      cases isEmpty_true el
      cases hl
      cases hr <;> simp_all [Tree.small]
      · simp [join, Shows]
      · exact .ok .empty
      · exact .ok (.leaf _ ‹_›)

/-- Two lists that agree item by item. -/
inductive Each2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Each2 R [] []
  | cons {a b xs ys} (h : R a b) (t : Each2 R xs ys) : Each2 R (a :: xs) (b :: ys)

theorem Each2.filter {R : α → β → Prop} {p : α → Bool} {q : β → Bool} (same : ∀ a b, R a b → p a = q b) {xs : List α} {ys : List β}
    (h : Each2 R xs ys) : Each2 R (xs.filter p) (ys.filter q) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    simp only [List.filter_cons, same _ _ h]
    split
    · exact .cons h ih
    · exact ih
theorem Each2.map {R : α → β → Prop} {S : γ → δ → Prop} {f : α → γ} {g : β → δ} (k : ∀ a b, R a b → S (f a) (g b)) {xs : List α} {ys : List β}
    (h : Each2 R xs ys) : Each2 S (xs.map f) (ys.map g) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (k _ _ h) ih
theorem Each2.map_eq {R : α → β → Prop} {f : α → γ} {g : β → γ} (k : ∀ a b, R a b → f a = g b) {xs : List α} {ys : List β}
    (h : Each2 R xs ys) : xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [k _ _ h, ih]
theorem Each2.length {R : α → β → Prop} {xs : List α} {ys : List β} (h : Each2 R xs ys) : xs.length = ys.length := by
  induction h <;> simp_all
theorem Each2.all {R : α → β → Prop} {p : α → Bool} {q : β → Bool} (same : ∀ a b, R a b → p a = q b) {xs : List α} {ys : List β}
    (h : Each2 R xs ys) : xs.all p = ys.all q := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [same _ _ h, ih]

/-- An entry, or an item, and the same with some of its parts closed. -/
def OpensAt (hash : Hash) {κ : Type} (a b : κ × Tree) : Prop := a.1 = b.1 ∧ Opens hash a.2 b.2
def OpensAtOpt (hash : Hash) {κ : Type} (a b : κ × Option Tree) : Prop := a.1 = b.1 ∧ OpensOpt hash a.2 b.2

theorem setOnes_shows {κ : Type} {cs ds : List (κ × Option Tree)} (h : Each2 (OpensAtOpt hash) cs ds) :
    Each2 (OpensAt hash) (cs.filterMap fun c => c.2.map (c.1, ·)) (ds.filterMap fun c => c.2.map (c.1, ·)) := by
  induction h with
  | nil => exact .nil
  | @cons a b _ _ h _ ih =>
    obtain ⟨p, x⟩ := a
    obtain ⟨q, y⟩ := b
    obtain ⟨e, o⟩ := h
    cases e
    cases o with
    | none => simpa using ih
    | some o => exact .cons ⟨rfl, o⟩ ih

theorem mapOf_shows (room : Nat) : ∀ (depth : Nat) {xs ys : List (Digest32 × Tree)}, Each2 (OpensAt hash) xs ys →
    Shows (Opens hash) (mapOf room depth xs) (mapOf room depth ys) := by
  induction room with
  | zero =>
    intro depth xs ys h
    match h with
    | .nil => exact .ok .empty
    | .cons (a := (p, v)) (b := (q, w)) ⟨e, o⟩ .nil => cases e; exact .ok (.leaf _ o)
    | .cons _ (.cons _ _) => exact .error
  | succ room ih =>
    intro depth xs ys h
    match h with
    | .nil => exact .ok .empty
    | .cons (a := (p, v)) (b := (q, w)) ⟨e, o⟩ .nil => cases e; exact .ok (.leaf _ o)
    | .cons h1 (.cons h2 t) =>
      have h := Each2.cons h1 (.cons h2 t)
      simp only [mapOf]
      refine (ih _ (h.filter fun a b r => by rw [r.1])).bind fun l l' hl => ?_
      exact (ih _ (h.filter fun a b r => by rw [r.1])).bind fun r r' hr => join_shows hl hr

theorem mapWith_shows {w t : Tree} (h : Opens hash w t) : ∀ (depth : Nat) {cs ds : List Change}, Each2 (OpensAtOpt hash) cs ds →
    Shows (Opens hash) (mapWith depth w cs) (mapWith depth t ds) := by
  induction h with
  | stub some =>
    intro depth cs ds h
    cases h with
    | nil => simp only [mapWith]; exact .ok (.stub some)
    | cons => simp [mapWith, Shows]
  | empty =>
    intro depth cs ds h
    cases h with
    | nil => simp only [mapWith]; exact .ok .empty
    | cons h t => simp only [mapWith]; exact mapOf_shows _ _ (setOnes_shows (.cons h t))
  | leaf p o =>
    intro depth cs ds h
    cases h with
    | nil => simp only [mapWith]; exact .ok (.leaf _ o)
    | cons h t =>
      have all := Each2.cons h t
      simp only [mapWith, all.map_eq (f := Prod.fst) (g := Prod.fst) fun _ _ r => r.1]
      refine mapOf_shows _ _ ?_
      split
      · exact setOnes_shows all
      · exact .cons ⟨rfl, o⟩ (setOnes_shows all)
  | inner hl hr il ir =>
    intro depth cs ds h
    cases h with
    | nil => simp only [mapWith]; exact .ok (.inner hl hr)
    | cons h t =>
      have all := Each2.cons h t
      simp only [mapWith]
      refine (il _ (all.filter fun a b r => by rw [r.1])).bind fun l l' hl => ?_
      exact (ir _ (all.filter fun a b r => by rw [r.1])).bind fun r r' hr => join_shows hl hr
  | _ =>
    intro depth cs ds h
    cases h with
    | nil => simp only [mapWith]; exact .ok (by first | exact .refl _ | constructor <;> assumption)
    | cons => simp only [mapWith]; exact .error

theorem countWith_shows {w t : Tree} (h : Opens hash w t) (n : Nat) {cs ds : List Change} (c : Each2 (OpensAtOpt hash) cs ds) :
    Shows Eq (countWith w n cs) (countWith t n ds) := by
  induction c generalizing n with
  | nil => exact .ok rfl
  | @cons a b _ _ r _ ih =>
    obtain ⟨p, x⟩ := a
    obtain ⟨q, y⟩ := b
    obtain ⟨e, o⟩ := r
    cases e
    simp only [countWith]
    refine (mapGet_shows p h 0).bind fun u v g => ?_
    have : u.isSome = v.isSome := by cases g <;> rfl
    have : x.isSome = y.isSome := by cases o <;> rfl
    simp only [*]

theorem listSet_shows (level : Nat) : ∀ {w t : Tree}, Opens hash w t → ∀ {cs ds : List (Nat × Tree)}, Each2 (OpensAt hash) cs ds →
    Shows (Opens hash) (listSet level w cs) (listSet level t ds) := by
  induction level with
  | zero =>
    intro w t h cs ds c
    cases c with
    | nil => simp only [listSet]; exact .ok h
    | cons r _ => simp only [listSet]; exact .ok r.2
  | succ level ih =>
    intro w t h cs ds c
    have step : ∀ {l l' r r' : Tree} {cs ds : List (Nat × Tree)}, Opens hash l l' → Opens hash r r' → Each2 (OpensAt hash) cs ds →
        Shows (Opens hash) (do return Tree.pair (← listSet level l (cs.filter (·.1 < 2 ^ level))) (← listSet level r ((cs.filter (2 ^ level ≤ ·.1)).map fun c => (c.1 - 2 ^ level, c.2))))
          (do return Tree.pair (← listSet level l' (ds.filter (·.1 < 2 ^ level))) (← listSet level r' ((ds.filter (2 ^ level ≤ ·.1)).map fun c => (c.1 - 2 ^ level, c.2)))) := by
      intro l l' r r' cs ds hl hr c
      refine (ih hl (c.filter fun a b r => by rw [r.1])).bind fun _ _ h => ?_
      refine (ih hr ((c.filter fun a b r => by rw [r.1]).map fun a b r => ⟨by rw [r.1], r.2⟩)).bind fun _ _ k => ?_
      exact .pure (.pair h k)
    cases c with
    | nil => simp only [listSet]; exact .ok h
    | cons r c =>
      have all := Each2.cons r c
      cases h with
      | stub => simp [listSet, Shows]
      | pair hl hr => simp only [listSet]; exact step hl hr all
      | blank n => simp only [listSet]; exact step (.refl _) (.refl _) all
      | _ => simp only [listSet]; exact .error

theorem listCut_shows (level : Nat) : ∀ {w t : Tree}, Opens hash w t → ∀ count, Shows (Opens hash) (listCut level w count) (listCut level t count) := by
  induction level with
  | zero => intro w t h count; exact .ok h
  | succ level ih =>
    intro w t h count
    unfold listCut
    split
    · exact .ok h
    · cases h with
      | stub => simp [Shows]
      | pair hl hr =>
        simp only
        split
        · exact (ih hl _).bind fun _ _ h => .pure (.pair h (.refl _))
        · exact (ih hr _).bind fun _ _ h => .pure (.pair hl h)
      | _ => exact .error

theorem listLower_shows (n : Nat) : ∀ {w t : Tree}, Opens hash w t → Shows (Opens hash) (listLower n w) (listLower n t) := by
  induction n with
  | zero => intro w t h; exact .ok h
  | succ n ih =>
    intro w t h
    cases h with
    | stub => simp [listLower, Shows]
    | pair hl _ => exact ih hl
    | _ => exact .error

theorem listHigher_shows (level n : Nat) {w t : Tree} (h : Opens hash w t) : Opens hash (listHigher level n w) (listHigher level n t) := by
  induction n with
  | zero => exact h
  | succ n ih => exact .pair ih (.refl _)

theorem listWith_shows {w t : Tree} (h : Opens hash w t) (before count : Nat) {cs ds : List (Nat × Tree)} (c : Each2 (OpensAt hash) cs ds) :
    Shows (Opens hash) (listWith w before count cs) (listWith t before count ds) := by
  unfold listWith
  have e1 : cs.all (fun x => decide (x.1 < count)) = ds.all (fun x => decide (x.1 < count)) := c.all fun a b r => by rw [r.1]
  have e2 : cs.map Prod.fst = ds.map Prod.fst := c.map_eq fun _ _ r => r.1
  have e3 : (cs.filter (before ≤ ·.1)).length = (ds.filter (before ≤ ·.1)).length := (c.filter fun a b r => by rw [r.1]).length
  simp only [e1, e2, e3]
  refine .need fun _ => .need fun _ => .need fun _ => ?_
  split
  · exact .pure (.refl _)
  · split
    · exact (listLower_shows _ h).bind fun _ _ k => (listCut_shows _ k _).bind fun _ _ k => listSet_shows _ k c
    · exact (Shows.pure (listHigher_shows _ _ h)).bind fun _ _ k => listSet_shows _ k c

theorem closeTop_shows {k : Kind} {n : Nat} {w t : Tree} (h : Opens hash w t) : Shows (Opens hash) (closeTop k n w) (closeTop k n t) := by
  unfold closeTop
  split
  · exact .ok (.top _ _ h)
  · exact .error

theorem cover_shows {w t : Tree} (h : Opens hash w t) (s : Option Secrets) : Shows (Opens hash) (cover hash w s) (cover hash t s) := by
  unfold cover
  cases s with
  | none => exact .ok h
  | some s =>
    simp only [h.digest]
    split
    · exact .ok (.blind _ h)
    · exact .error

theorem allowed_shows {w t : Tree} (h : Opens hash w t) (s : Option Secrets) : Shows Eq (allowed hash w s) (allowed hash t s) := by
  cases h with
  | stub => simp [allowed, Shows]
  | blind salt h =>
    cases s <;> simp only [allowed, h.digest]
    · exact .error
    · exact .same (fun _ => rfl) _
  | _ => cases s <;> first | exact .ok rfl | exact .error

theorem OpensOpt.isNone {w t : Option Tree} (h : OpensOpt hash w t) : w.isNone = t.isNone := by cases h <;> rfl

/-- What an edit does to a part, it does to the whole. -/
def Carries (hash : Hash) (e : Edits) : Prop :=
  ∀ {w t : Option Tree}, OpensOpt hash w t → ∀ s, Shows (Opens hash) (edited hash w e s) (edited hash t e s)

theorem membersEdited_shows {steps : List (ByteArray × Edits)} (ih : ∀ p ∈ steps, Carries hash p.2) {r r' : Tree} (h : Opens hash r r') (s : Option Secrets) :
    Shows (Each2 (OpensAtOpt hash)) (membersEdited hash r steps s) (membersEdited hash r' steps s) := by
  induction steps with
  | nil => simp only [membersEdited]; exact .ok .nil
  | cons p rest tail =>
    obtain ⟨step, e⟩ := p
    have rest_ := tail fun p m => ih p (List.mem_cons_of_mem _ m)
    have done : ∀ {x y : Read (Option Tree)}, Shows (OpensOpt hash) x y →
        Shows (Each2 (OpensAtOpt hash)) (do return (hash (.key step), ← x) :: (← membersEdited hash r rest s))
          (do return (hash (.key step), ← y) :: (← membersEdited hash r' rest s)) :=
      fun h => h.bind fun _ _ k => rest_.bind fun _ _ ks => .pure (.cons ⟨rfl, k⟩ ks)
    cases e with
    | gone => simp only [membersEdited]; exact done (.ok .none)
    | set => simp only [membersEdited]; exact done ((Shows.same .refl _).map fun _ _ k => .some k)
    | _ =>
      simp only [membersEdited]
      exact done ((mapGet_shows _ h 0).bind fun _ _ k => (ih _ List.mem_cons_self k _).map fun _ _ k => .some k)

theorem itemsEdited_shows {steps : List (ByteArray × Edits)} (ih : ∀ p ∈ steps, Carries hash p.2) {r r' : Tree} (h : Opens hash r r') (n : Nat) (s : Option Secrets) :
    Shows (Each2 (OpensAtOpt hash)) (itemsEdited hash r n steps s) (itemsEdited hash r' n steps s) := by
  induction steps with
  | nil => simp only [itemsEdited]; exact .ok .nil
  | cons p rest tail =>
    obtain ⟨step, e⟩ := p
    have rest_ := tail fun p m => ih p (List.mem_cons_of_mem _ m)
    have done : ∀ {x y : Read (Option Tree)} (i : Nat), Shows (OpensOpt hash) x y →
        Shows (Each2 (OpensAtOpt hash)) (do return (i, ← x) :: (← itemsEdited hash r n rest s))
          (do return (i, ← y) :: (← itemsEdited hash r' n rest s)) :=
      fun _ h => h.bind fun _ _ k => rest_.bind fun _ _ ks => .pure (.cons ⟨rfl, k⟩ ks)
    have last : ∀ {x y : Read (Option Tree)} (i : Nat), Shows (OpensOpt hash) x y → Shows (OpensOpt hash)
        (do (edited hash (← x) e (s.map (·.item i))).map some) (do (edited hash (← y) e (s.map (·.item i))).map some) :=
      fun _ h => h.bind fun _ _ k => (ih _ List.mem_cons_self k _).map fun _ _ k => .some k
    cases e with
    | gone =>
      simp only [itemsEdited]
      split
      · exact done _ (.ok .none)
      · exact .error
    | set =>
      simp only [itemsEdited]
      split
      · exact done _ ((Shows.same .refl _).map fun _ _ k => .some k)
      · exact .error
    | _ =>
      simp only [itemsEdited]
      split
      · refine done _ ?_
        split
        · exact last _ ((listGet_shows _ h _).map fun _ _ k => .some k)
        · exact last _ (.ok .none)
      · exact .error

/-- **An edit on a part of a state comes out as on the whole**, or a part was missing. -/
theorem edited_shows : ∀ (e : Edits), Carries hash e
  | .gone, w, t, _, s => by simp only [edited]; exact .error
  | .set v, w, t, _, s => by simp only [edited]; exact .same .refl _
  | .record b, w, t, _, s => by simp only [edited]; exact .same .refl _
  | .inside steps, _, _, .none, s => by simp only [edited]; exact .error
  | .inside steps, _, _, .some (w := w') (t := t') h, s => by
    have below : ∀ p ∈ steps, Carries hash p.2 := fun p m => edited_shows p.2
    simp only [edited]
    refine (allowed_shows h s).bind fun _ _ _ => ?_
    have bare : (∃ d, w'.bare = .stub d) ∨ Opens hash w'.bare t'.bare := by
      cases h with
      | stub => exact .inl ⟨_, rfl⟩
      | blind _ h => exact .inr h
      | top _ _ h => exact .inr (.top _ _ h)
      | inner h k => exact .inr (.inner h k)
      | pair h k => exact .inr (.pair h k)
      | leaf _ h => exact .inr (.leaf _ h)
      | _ => exact .inr (.refl _)
    generalize w'.bare = a at bare
    generalize t'.bare = b at bare
    rcases bare with ⟨d, rfl⟩ | h
    · trivial
    cases h with
    | stub => trivial
    | top k n h => cases k with
      | map =>
        refine (membersEdited_shows below h s).bind fun cs ds c => ?_
        simp only [c.map_eq (f := Prod.fst) (g := Prod.fst) fun _ _ r => r.1]
        refine .need fun _ => ?_
        refine (countWith_shows h n c).bind fun a b e => ?_
        cases e
        exact (mapWith_shows h 0 c).bind fun _ _ k => (closeTop_shows k).bind fun _ _ k => cover_shows k s
      | list =>
        refine (itemsEdited_shows below h n s).bind fun cs ds c => ?_
        have went : (cs.filter (·.2.isNone)).map Prod.fst = (ds.filter (·.2.isNone)).map Prod.fst :=
          (c.filter (q := (·.2.isNone)) fun a b r => r.2.isNone).map_eq fun _ _ r => r.1
        have set_ := setOnes_shows c
        have high : ∀ n, (cs.filterMap fun c => c.2.map (c.1, ·)).foldl (fun n c => max n (c.1 + 1)) n = (ds.filterMap fun c => c.2.map (c.1, ·)).foldl (fun n c => max n (c.1 + 1)) n := by
          intro n
          generalize (cs.filterMap fun c => c.2.map (c.1, ·)) = xs at set_
          generalize (ds.filterMap fun c => c.2.map (c.1, ·)) = ys at set_
          induction set_ generalizing n with
          | nil => rfl
          | cons r _ ih => simp only [List.foldl_cons, r.1, ih]
        simp only [went, high]
        refine .need fun _ => ?_
        exact (listWith_shows h n _ set_).bind fun _ _ k => (closeTop_shows k).bind fun _ _ k => cover_shows k s
      | _ => exact .error
    | _ => exact .error
termination_by e => sizeOf e
decreasing_by
  have := List.sizeOf_lt_of_mem m
  obtain ⟨_, _⟩ := p
  simp only [Prod.mk.sizeOf_spec, Edits.inside.sizeOf_spec] at *
  omega

theorem treeEdited_shows {w t : Tree} (h : Opens hash w t) (edits : List (List ByteArray × Edits)) (s : Option Secrets) :
    Shows (Opens hash) (w.edited hash edits s) (t.edited hash edits s) := by
  unfold Tree.edited
  refine (Shows.same (R := Eq) (fun _ => rfl) _).bind fun all _ e => ?_
  subst e
  cases all with
  | none => exact .pure h
  | some e => exact (allowed_shows h s).bind fun _ _ _ => edited_shows e (.some h) s

/-! ## A state always answers, and a part of it answers or lacks a part -/

/-- No other fault than a missing part. -/
def Clear {α : Type} (R : α → Prop) : Read α → Prop
  | .ok a => R a
  | .error (.missing _) => True
  | .error _ => False

theorem mapGet_clear (place : Digest32) {t : Tree} (depth : Nat) {turns : List Bool} {p : Bool} (fits : t.isEmpty = false → t.fits (.map p turns) = true) :
    Clear (fun x => ∀ v, x = some v → v.fits (.node p) = true) (mapGet place depth t) := by
  induction t generalizing depth turns with
  | stub => trivial
  | empty => simp [mapGet, Clear]
  | leaf p v =>
    have := fits rfl
    simp only [Tree.fits, Bool.and_eq_true] at this
    simp only [mapGet, Clear]
    intro x e
    split at e
    · cases e; exact this.2
    · cases e
  | inner l r hl hr =>
    obtain ⟨_, _, e, _, fl, fr, _⟩ := inner_fits (fits rfl)
    cases e
    simp only [mapGet]
    split
    · exact hr _ fr
    · exact hl _ fl
  | _ => have := fits rfl; simp [Tree.fits, Place.open_, Place.takesBlind] at this

theorem listGet_clear {p : Items} (level : Nat) : ∀ {t : Tree} {count index : Nat}, t.fits (.list p level count) = true → index < count → count ≤ 2 ^ level →
    Clear (fun v => v.fits (.list p 0 1) = true) (listGet level t index) := by
  induction level with
  | zero =>
    intro t count index fits lt most
    have : count = 1 := by simp at most; omega
    subst this
    exact fits
  | succ level ih =>
    intro t count index fits lt most
    have two : 2 ^ (level + 1) = 2 ^ level + 2 ^ level := by omega
    cases t with
    | stub => trivial
    | pair l r =>
      obtain ⟨_, _, _, e, _, fl, fr⟩ := pair_fits fits
      cases e
      simp only [listGet]
      split
      · exact ih fl (by omega) (by omega)
      · exact ih fr (by omega) (by omega)
    | blank => simp only [Tree.fits, Bool.and_eq_true, beq_iff_eq] at fits; omega
    | piece => simp [Tree.fits] at fits
    | _ => cases p <;> simp [Tree.fits, Place.open_, Place.takesBlind] at fits

theorem depth_enough (count : Nat) : count ≤ 2 ^ depth count := by
  unfold depth
  split
  · simp; omega
  · have := Nat.lt_log2_self (n := count - 1)
    omega

/-- An item of a list is at a place like any. -/
theorem item_node {t : Tree} {p : Bool} (h : t.fits (.list (.places p) 0 1) = true) : t.fits (.node p) = true := by
  cases t <;> cases p <;> simp_all [Tree.fits, Place.open_, Place.takesBlind]

/-- What is at a place inside a state is a state. -/
theorem node_good {t : Tree} {p : Bool} (h : t.fits (.node p) = true) : t.good = true := by
  cases t <;> cases p <;> simp_all [Tree.good, Tree.fits, Tree.isBlind, Place.open_, Place.takesBlind]

theorem bareMember_clear (step : ByteArray) {t : Tree} {p : Bool} {place : Place} (o : place.open_ = some p) (fits : t.fits place = true) :
    Clear (fun x => ∀ v, x = some v → v.good = true) (bareMember hash step t) := by
  cases t with
  | stub => trivial
  | top k n root =>
    cases k with
    | map =>
      simp only [Tree.fits, o, Bool.and_eq_true] at fits
      have := mapGet_clear (hash (.key step)) 0 fun _ => fits.2.1
      revert this
      simp only [bareMember]
      cases mapGet (hash (.key step)) 0 root with
      | ok x => exact fun h v e => node_good (h v e)
      | error e => cases e <;> exact id
    | list =>
      simp only [Tree.fits, o, Bool.and_eq_true] at fits
      simp only [bareMember]
      split
      · split
        · have := listGet_clear _ fits.2 ‹_› (depth_enough n)
          revert this
          cases listGet (depth n) root _ with
          | ok v => intro h x e; cases e; exact node_good (item_node h)
          | error e => cases e <;> exact id
        · intro _ e; cases e
      · intro _ e; cases e
    | _ => intro _ e; cases e
  | _ => intro _ e; cases e

theorem member_clear (step : ByteArray) {t : Tree} (good : t.good = true) :
    Clear (fun x => ∀ v, x = some v → v.good = true) (t.member hash step) := by
  unfold Tree.member Tree.good at *
  cases t with
  | blind s t =>
    simp only [Tree.fits, Bool.and_eq_true] at good
    exact bareMember_clear step (place := .under) rfl good.2
  | _ => exact bareMember_clear step (place := .node false) rfl good

theorem at_clear (path : List ByteArray) {t : Tree} (good : t.good = true) :
    Clear (fun x => ∀ v, x = some v → v.good = true ∧ v.isStub = false) (t.at hash path) := by
  induction path generalizing t with
  | nil =>
    cases t <;> first | trivial | (intro _ e; cases e; exact ⟨good, rfl⟩)
  | cons step rest ih =>
    simp only [Tree.at]
    have := member_clear (hash := hash) step good
    revert this
    cases t.member hash step with
    | ok x => cases x with
      | none => intro _ _ e; cases e
      | some v => intro h; exact ih (h v rfl)
    | error e => cases e <;> exact id

theorem whole_mapGet (place : Digest32) {t : Tree} (whole : t.whole = true) (depth : Nat) :
    (∀ d, mapGet place depth t ≠ .error (.missing d)) ∧ ∀ v, mapGet place depth t = .ok (some v) → v.whole = true := by
  induction t generalizing depth with
  | stub => simp [Tree.whole] at whole
  | inner l r hl hr =>
    simp only [Tree.whole, Bool.and_eq_true] at whole
    simp only [mapGet]
    split
    · exact hr whole.2 _
    · exact hl whole.1 _
  | leaf p v =>
    simp only [mapGet]
    split
    · simp_all [Tree.whole]
    · simp
  | _ => simp [mapGet]

theorem whole_listGet (level : Nat) : ∀ {t : Tree}, t.whole = true → ∀ index,
    (∀ d, listGet level t index ≠ .error (.missing d)) ∧ ∀ v, listGet level t index = .ok v → v.whole = true := by
  induction level with
  | zero => intro t whole index; simp only [listGet]; exact ⟨by simp, fun v e => by cases e; exact whole⟩
  | succ level ih =>
    intro t whole index
    cases t with
    | stub => simp [Tree.whole] at whole
    | pair l r =>
      simp only [Tree.whole, Bool.and_eq_true] at whole
      simp only [listGet]
      split
      · exact ih whole.1 _
      · exact ih whole.2 _
    | _ => simp [listGet]

theorem whole_bareMember (step : ByteArray) {t : Tree} (whole : t.whole = true) :
    (∀ d, bareMember hash step t ≠ .error (.missing d)) ∧ ∀ v, bareMember hash step t = .ok (some v) → v.whole = true := by
  cases t with
  | stub => simp [Tree.whole] at whole
  | top k n root => cases k with
    | map => exact whole_mapGet _ (by simpa [Tree.whole] using whole) _
    | list =>
      simp only [bareMember]
      split
      · split
        · rename_i i _ _
          have := whole_listGet (depth n) (t := root) (by simpa [Tree.whole] using whole) i
          revert this
          cases listGet (depth n) root i with
          | ok v => intro h; exact ⟨by simp [Except.map], fun x e => by simp [Except.map] at e; subst e; exact h.2 _ rfl⟩
          | error e => intro h; exact ⟨fun d k => h.1 d (by simpa [Except.map] using k), by simp [Except.map]⟩
        · simp
      · simp
    | _ => simp [bareMember]
  | _ => simp [bareMember]

theorem whole_member (step : ByteArray) {t : Tree} (whole : t.whole = true) :
    (∀ d, t.member hash step ≠ .error (.missing d)) ∧ ∀ v, t.member hash step = .ok (some v) → v.whole = true := by
  refine whole_bareMember step ?_
  cases t <;> exact whole

theorem whole_at (path : List ByteArray) {t : Tree} (whole : t.whole = true) : ∀ d, t.at hash path ≠ .error (.missing d) := by
  induction path generalizing t with
  | nil => cases t <;> simp_all [Tree.whole, Tree.at, Tree.opened, Except.map]
  | cons step rest ih =>
    intro d
    simp only [Tree.at]
    have := whole_member (hash := hash) step whole
    revert this
    cases t.member hash step with
    | ok x => cases x with
      | none => intro _ e; cases e
      | some v => intro h; exact ih (h.2 v rfl) d
    | error e => intro h k; exact h.1 d k

end ChronologLedger.StateTree

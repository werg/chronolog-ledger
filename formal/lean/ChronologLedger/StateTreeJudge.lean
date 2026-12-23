import ChronologLedger.StateTreeBlind

/-!
# Judging a private step with the keys of one edit

Whoever runs one step of a private state again gets a witness and the keys that the signer committed to. Three things
decide it: the keys are the committed ones; they cover the edit (`Tree.covered`); the edit gives a root, or is
refused. What that says of the public states is `private_verdict`. It assumes that the keys are the state's where the
edit goes, and for that the signer answers.

Whether keys cover an edit is decided from the edit, the witness and the keys alone, before anything else, and any
witness that is large enough gives the same (`one_cover`). If they don't, the signer has signed keys that do not
make the step.
-/

namespace ChronologLedger.StateTree

/-- Something asked of the places of a state. -/
def Asked := List Digest32 → Bool
def Asked.member (ask : Asked) (place : Digest32) : Asked := fun way => ask (place :: way)
def Asked.item (ask : Asked) (i : Nat) : Asked := ask.member (itemPlace i)

variable (hash : Hash)

mutual
/-- Whether it is so for each place of a value. -/
def everyIn : Val → Asked → Bool
  | .plain _, ask | .long _ _, ask => ask []
  | .list xs, ask => ask [] && everyItem xs 0 ask
  | .map kvs, ask => ask [] && everyEntry kvs ask
def everyItem : List Val → Nat → Asked → Bool
  | [], _, _ => true
  | x :: xs, i, ask => everyIn x (ask.item i) && everyItem xs (i + 1) ask
def everyEntry : List (ByteArray × Val) → Asked → Bool
  | [], _ => true
  | (k, v) :: kvs, ask => everyIn v (ask.member (hash (.key k))) && everyEntry kvs ask
end

/-- Whether both are so. -/
def both (x y : Read Bool) : Read Bool := x >>= fun a => y >>= fun b => .ok (a && b)

mutual
/-- Whether it is so for each place that an edit goes through or sets. What is not there, or has nothing inside, is
    gone through by no edit: that is refused whatever the keys. -/
def everyPlace : Option Tree → Edits → Asked → Read Bool
  | _, .gone, _ | none, .inside _, _ => .ok true
  | _, .set v, ask => .ok (everyIn hash v ask)
  | _, .record _, ask => .ok (ask [])
  | some t, .inside steps, ask => if ask [] then match t.bare with
      | .stub d => .error (.missing d)
      | .top .map _ root => everyMember root steps ask
      | .top .list n root => everyChanged root n steps ask
      | _ => .ok true
    else .ok false
def everyMember (root : Tree) : List (ByteArray × Edits) → Asked → Read Bool
  | [], _ => .ok true
  | (step, e) :: rest, ask => both
    (match e with
      | .gone => .ok true
      | .set v => .ok (everyIn hash v (ask.member (hash (.key step))))
      | e => mapGet (hash (.key step)) 0 root >>= fun old => everyPlace old e (ask.member (hash (.key step))))
    (everyMember root rest ask)
def everyChanged (root : Tree) (n : Nat) : List (ByteArray × Edits) → Asked → Read Bool
  | [], _ => .ok true
  | (step, e) :: rest, ask => match stepIndex step with
    | none => .ok true
    | some index => both
      (match e with
        | .gone => .ok true
        | .set v => .ok (everyIn hash v (ask.item index))
        | e => (if index < n then (listGet (depth n) root index).map some else .ok none) >>= fun old => everyPlace old e (ask.item index))
      (everyChanged root n rest ask)
end

/-- Whether it is so for the root and each place that the changes go through or set. `missing` if the witness does not show enough
    to tell. -/
def Tree.every (t : Tree) (edits : List (List ByteArray × Edits)) (ask : Asked) : Read Bool :=
  match (edits.mergeSort fun a b => pathLE a.1 b.1).foldlM (fun all (path, e) => (e.put path all).map some) none with
  | .ok (some e) => if ask [] then everyPlace hash (some t) e ask else .ok false
  | _ => .ok true

/-- **Whether keys cover an edit**: each place that it goes through or sets has one. -/
def Tree.covered (t : Tree) (edits : List (List ByteArray × Edits)) (keys : Secrets) : Read Bool := t.every hash edits fun way => (keys way).isSome

/-- That keys are those of the state wherever an edit goes: none is another one. -/
def Tree.Right (t : Tree) (edits : List (List ByteArray × Edits)) (keys : Secrets) (s : AllSecrets) : Prop :=
  t.every hash edits (fun way => keys way == none || keys way == some (s way)) = .ok true

variable {hash}

theorem both_ok {x y : Read Bool} : both x y = .ok true ↔ x = .ok true ∧ y = .ok true := by
  constructor
  · intro h
    obtain ⟨a, ha, h⟩ := bind_eq h
    obtain ⟨b, hb, h⟩ := bind_eq h
    have : (a && b) = true := Except.ok.inj h
    rw [Bool.and_eq_true] at this
    rw [ha, hb, this.1, this.2]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem everyMember_cons (root : Tree) (step : ByteArray) (e : Edits) (rest : List (ByteArray × Edits)) (ask : Asked) :
    everyMember hash root ((step, e) :: rest) ask = both (match e with
      | .gone => .ok true
      | .set v => .ok (everyIn hash v (ask.member (hash (.key step))))
      | e => mapGet (hash (.key step)) 0 root >>= fun old => everyPlace hash old e (ask.member (hash (.key step)))) (everyMember hash root rest ask) := by
  cases e <;> simp only [everyMember]
theorem everyChanged_none {step : ByteArray} (none_ : stepIndex step = none) (root : Tree) (n : Nat) (e : Edits) (rest : List (ByteArray × Edits)) (ask : Asked) :
    everyChanged hash root n ((step, e) :: rest) ask = .ok true := by
  cases e <;> simp only [everyChanged, none_]
theorem everyChanged_some {step : ByteArray} {index : Nat} (some_ : stepIndex step = some index) (root : Tree) (n : Nat) (e : Edits) (rest : List (ByteArray × Edits)) (ask : Asked) :
    everyChanged hash root n ((step, e) :: rest) ask = both (match e with
      | .gone => .ok true
      | .set v => .ok (everyIn hash v (ask.item index))
      | e => (if index < n then (listGet (depth n) root index).map some else .ok none) >>= fun old => everyPlace hash old e (ask.item index)) (everyChanged hash root n rest ask) := by
  cases e <;> simp only [everyChanged, some_]

/-! ## Two things asked at once -/

/-- `a` and `b` give `c`, at each place. -/
def Follows (a b c : Asked) : Prop := ∀ way, a way = true → b way = true → c way = true
theorem Follows.member {a b c : Asked} (h : Follows a b c) (place : Digest32) : Follows (a.member place) (b.member place) (c.member place) := fun way => h (place :: way)
theorem Follows.item {a b c : Asked} (h : Follows a b c) (i : Nat) : Follows (a.item i) (b.item i) (c.item i) := h.member _

mutual
theorem everyIn_follows : ∀ (v : Val) {a b c : Asked}, Follows a b c → everyIn hash v a = true → everyIn hash v b = true → everyIn hash v c = true
  | .plain _, a, b, c, h, x, y | .long _ _, a, b, c, h, x, y => by simp only [everyIn] at *; exact h [] x y
  | .list xs, a, b, c, h, x, y => by
    simp only [everyIn, Bool.and_eq_true] at *
    exact ⟨h [] x.1 y.1, everyItem_follows xs 0 h x.2 y.2⟩
  | .map kvs, a, b, c, h, x, y => by
    simp only [everyIn, Bool.and_eq_true] at *
    exact ⟨h [] x.1 y.1, everyEntry_follows kvs h x.2 y.2⟩
theorem everyItem_follows : ∀ (xs : List Val) (i : Nat) {a b c : Asked}, Follows a b c → everyItem hash xs i a = true → everyItem hash xs i b = true → everyItem hash xs i c = true
  | [], _, _, _, _, _, _, _ => rfl
  | v :: xs, i, a, b, c, h, x, y => by
    simp only [everyItem, Bool.and_eq_true] at *
    exact ⟨everyIn_follows v (h.item i) x.1 y.1, everyItem_follows xs (i + 1) h x.2 y.2⟩
theorem everyEntry_follows : ∀ (kvs : List (ByteArray × Val)) {a b c : Asked}, Follows a b c → everyEntry hash kvs a = true → everyEntry hash kvs b = true → everyEntry hash kvs c = true
  | [], _, _, _, _, _, _ => rfl
  | (k, v) :: kvs, a, b, c, h, x, y => by
    simp only [everyEntry, Bool.and_eq_true] at *
    exact ⟨everyIn_follows v (h.member _) x.1 y.1, everyEntry_follows kvs h x.2 y.2⟩
end

def FollowsAt (hash : Hash) (e : Edits) : Prop := ∀ (old : Option Tree) {a b c : Asked}, Follows a b c → everyPlace hash old e a = .ok true → everyPlace hash old e b = .ok true →
  everyPlace hash old e c = .ok true

theorem bind_ok_true {α : Type} {x : Read α} {f : α → Read Bool} : (x >>= f) = .ok true ↔ ∃ v, x = .ok v ∧ f v = .ok true :=
  ⟨fun h => bind_eq h, fun ⟨_, h, k⟩ => by rw [h]; exact k⟩

theorem everyMember_follows {steps : List (ByteArray × Edits)} (ih : ∀ e ∈ steps, FollowsAt hash e.2) (root : Tree) {a b c : Asked} (h : Follows a b c)
    (x : everyMember hash root steps a = .ok true) (y : everyMember hash root steps b = .ok true) : everyMember hash root steps c = .ok true := by
  induction steps with
  | nil => simp only [everyMember]
  | cons first rest tail =>
    obtain ⟨step, e⟩ := first
    rw [everyMember_cons, both_ok] at x y ⊢
    refine ⟨?_, tail (fun e m => ih e (List.mem_cons_of_mem _ m)) x.2 y.2⟩
    have at_ := ih _ List.mem_cons_self
    cases e with
    | gone => rfl
    | set v => exact congrArg _ (everyIn_follows v (h.member _) (Except.ok.inj x.1) (Except.ok.inj y.1))
    | _ =>
      obtain ⟨old, ho, x⟩ := bind_ok_true.mp x.1
      obtain ⟨old', ho', y⟩ := bind_ok_true.mp y.1
      cases ho.symm.trans ho'
      exact bind_ok_true.mpr ⟨old, ho, at_ old (h.member _) x y⟩

theorem everyChanged_follows {steps : List (ByteArray × Edits)} (ih : ∀ e ∈ steps, FollowsAt hash e.2) (root : Tree) (n : Nat) {a b c : Asked} (h : Follows a b c)
    (x : everyChanged hash root n steps a = .ok true) (y : everyChanged hash root n steps b = .ok true) : everyChanged hash root n steps c = .ok true := by
  induction steps with
  | nil => simp only [everyChanged]
  | cons first rest tail =>
    obtain ⟨step, e⟩ := first
    cases at_ : stepIndex step with
    | none => exact everyChanged_none at_ ..
    | some i =>
      rw [everyChanged_some at_, both_ok] at x y ⊢
      refine ⟨?_, tail (fun e m => ih e (List.mem_cons_of_mem _ m)) x.2 y.2⟩
      have go := ih _ List.mem_cons_self
      cases e with
      | gone => rfl
      | set v => exact congrArg _ (everyIn_follows v (h.item _) (Except.ok.inj x.1) (Except.ok.inj y.1))
      | _ =>
        obtain ⟨old, ho, x⟩ := bind_ok_true.mp x.1
        obtain ⟨old', ho', y⟩ := bind_ok_true.mp y.1
        cases ho.symm.trans ho'
        exact bind_ok_true.mpr ⟨old, ho, go old (h.item _) x y⟩

theorem everyPlace_follows : ∀ (e : Edits), FollowsAt hash e
  | .gone, _, _, _, _, _, _, _ => by simp only [everyPlace]
  | .set v, _, _, _, _, h, x, y => by simp only [everyPlace, Except.ok.injEq] at *; exact everyIn_follows v h x y
  | .record _, _, _, _, _, h, x, y => by simp only [everyPlace, Except.ok.injEq] at *; exact h [] x y
  | .inside _, none, _, _, _, _, _, _ => by simp only [everyPlace]
  | .inside steps, some t, a, b, c, h, x, y => by
    have below : ∀ e ∈ steps, FollowsAt hash e.2 := fun e m => everyPlace_follows e.2
    simp only [everyPlace] at x y ⊢
    split at x
    · rename_i ha
      split at y
      · rename_i hb
        rw [h [] ha hb, ite_eq_left rfl]
        split
        · rename_i eq; rw [eq] at x; cases x
        · rename_i eq; rw [eq] at x y; exact everyMember_follows below _ h x y
        · rename_i eq; rw [eq] at x y; exact everyChanged_follows below _ _ h x y
        · rfl
      · cases y
    · cases x
termination_by e => sizeOf e
decreasing_by
  have := List.sizeOf_lt_of_mem m
  obtain ⟨_, _⟩ := e
  simp only [Prod.mk.sizeOf_spec, Edits.inside.sizeOf_spec] at *
  omega

/-! ## Only the keys where an edit goes matter -/

/-- Where two are the same. -/
def alike (p q : Secrets) : Asked := fun way => p way == q way
theorem alike_here {p q : Secrets} (h : alike p q [] = true) : p.here = q.here := eq_of_beq h
theorem cover_same {p q : Secrets} (h : alike p q [] = true) (t : Tree) : cover hash t (some p) = cover hash t (some q) := by
  simp only [cover, alike_here h]
theorem allowed_same {p q : Secrets} (h : alike p q [] = true) (t : Tree) : allowed hash t (some p) = allowed hash t (some q) := by
  cases t <;> simp only [allowed, alike_here h]

mutual
theorem treeOf_alike : ∀ (v : Val) {p q : Secrets}, everyIn hash v (alike p q) = true → treeOf hash v (some p) = treeOf hash v (some q)
  | .plain b, p, q, c => by simp only [everyIn] at c; simp only [treeOf, cover_same c]
  | .long kind b, p, q, c => by simp only [everyIn] at c; simp only [treeOf, cover_same c]
  | .list xs, p, q, c => by
    simp only [everyIn, Bool.and_eq_true] at c
    simp only [treeOf, cover_same c.1, itemsOf_alike xs 0 c.2]
  | .map kvs, p, q, c => by
    simp only [everyIn, Bool.and_eq_true] at c
    simp only [treeOf, cover_same c.1, entriesOf_alike kvs c.2]
theorem itemsOf_alike : ∀ (xs : List Val) (i : Nat) {p q : Secrets}, everyItem hash xs i (alike p q) = true → itemsOf hash xs i (some p) = itemsOf hash xs i (some q)
  | [], i, p, q, _ => rfl
  | x :: xs, i, p, q, c => by
    simp only [everyItem, Bool.and_eq_true] at c
    simp only [itemsOf, Option.map_some, treeOf_alike x (p := p.item i) (q := q.item i) c.1, itemsOf_alike xs (i + 1) c.2]
theorem entriesOf_alike : ∀ (kvs : List (ByteArray × Val)) {p q : Secrets}, everyEntry hash kvs (alike p q) = true → entriesOf hash kvs (some p) = entriesOf hash kvs (some q)
  | [], p, q, _ => rfl
  | (k, v) :: kvs, p, q, c => by
    simp only [everyEntry, Bool.and_eq_true] at c
    simp only [entriesOf, Option.map_some, treeOf_alike v (p := p.member _) (q := q.member _) c.1, entriesOf_alike kvs c.2]
end

def Same (hash : Hash) (e : Edits) : Prop := ∀ (old : Option Tree) {p q : Secrets}, everyPlace hash old e (alike p q) = .ok true → edited hash old e (some p) = edited hash old e (some q)

theorem membersEdited_alike {steps : List (ByteArray × Edits)} (ih : ∀ e ∈ steps, Same hash e.2) (root : Tree) {p q : Secrets}
    (c : everyMember hash root steps (alike p q) = .ok true) : membersEdited hash root steps (some p) = membersEdited hash root steps (some q) := by
  induction steps with
  | nil => rfl
  | cons x rest tail =>
    obtain ⟨step, e⟩ := x
    rw [everyMember_cons, both_ok] at c
    obtain ⟨one, c⟩ := c
    have rest_ := tail (fun e m => ih e (List.mem_cons_of_mem _ m)) c
    have at_ := ih _ List.mem_cons_self
    cases e with
    | gone => simp only [membersEdited, rest_]
    | set v => simp only [membersEdited, rest_, Option.map_some, treeOf_alike v (p := p.member _) (q := q.member _) (Except.ok.inj one)]
    | _ =>
      obtain ⟨old, ho, one⟩ := bind_eq one
      simp only [membersEdited, rest_, Option.map_some, ho, ok_bind, at_ old (p := p.member _) (q := q.member _) one]

theorem itemsEdited_alike {steps : List (ByteArray × Edits)} (ih : ∀ e ∈ steps, Same hash e.2) (root : Tree) (n : Nat) {p q : Secrets}
    (c : everyChanged hash root n steps (alike p q) = .ok true) : itemsEdited hash root n steps (some p) = itemsEdited hash root n steps (some q) := by
  induction steps with
  | nil => rfl
  | cons x rest tail =>
    obtain ⟨step, e⟩ := x
    cases at_ : stepIndex step with
    | none => cases e <;> simp only [itemsEdited, at_]
    | some i =>
      rw [everyChanged_some at_, both_ok] at c
      obtain ⟨one, c⟩ := c
      have rest_ := tail (fun e m => ih e (List.mem_cons_of_mem _ m)) c
      have go := ih _ List.mem_cons_self
      cases e with
      | gone => simp only [itemsEdited, at_, rest_]
      | set v => simp only [itemsEdited, at_, rest_, Option.map_some, treeOf_alike v (p := p.item i) (q := q.item i) (Except.ok.inj one)]
      | _ =>
        obtain ⟨old, ho, one⟩ := bind_eq one
        have one := go old (p := p.item i) (q := q.item i) one
        split at ho
        · rename_i lt; simp only [itemsEdited, at_, rest_, Option.map_some, lt, ite_true, ho, ok_bind, one]
        · rename_i lt; cases ho; simp only [itemsEdited, at_, rest_, Option.map_some, lt, ite_false, ok_bind, one]

theorem edited_alike : ∀ (e : Edits), Same hash e
  | .gone, old, p, q, _ => by simp only [edited]
  | .set v, old, p, q, c => by
    simp only [everyPlace, Except.ok.injEq] at c
    simp only [edited, treeOf_alike v c]
  | .record b, old, p, q, c => by
    simp only [everyPlace, Except.ok.injEq] at c
    simp only [edited, cover_same c]
  | .inside steps, none, p, q, _ => by simp only [edited]
  | .inside steps, some t, p, q, c => by
    have below : ∀ e ∈ steps, Same hash e.2 := fun e m => edited_alike e.2
    simp only [everyPlace] at c
    split at c
    · rename_i here
      simp only [edited, allowed_same here]
      refine congrArg _ (funext fun _ => ?_)
      split
      · rfl
      · rename_i eq; rw [eq] at c; simp only [membersEdited_alike below _ c, cover_same here]
      · rename_i eq; rw [eq] at c; simp only [itemsEdited_alike below _ _ c, cover_same here]
      · rfl
    · cases c
termination_by e => sizeOf e
decreasing_by
  have := List.sizeOf_lt_of_mem m
  obtain ⟨_, _⟩ := e
  simp only [Prod.mk.sizeOf_spec, Edits.inside.sizeOf_spec] at *
  omega

/-- **Right keys that cover an edit do what all keys do**: the same state, or a refusal for the same reason. -/
theorem covering_keys {t : Tree} {edits : List (List ByteArray × Edits)} {keys : Secrets} {s : AllSecrets} (right : t.Right hash edits keys s) (covers : t.covered hash edits keys = .ok true) :
    t.edited hash edits (some keys) = t.edited hash edits s.given := by
  unfold Tree.Right at right
  unfold Tree.covered at covers
  unfold Tree.every at right covers
  unfold Tree.edited
  generalize (edits.mergeSort fun a b => pathLE a.1 b.1).foldlM (fun all (x : List ByteArray × Edits) => (x.2.put x.1 all).map some) none = all at right covers ⊢
  match all, right, covers with
  | .error _, _, _ | .ok none, _, _ => rfl
  | .ok (some e), right, covers =>
    have same : Follows (fun way => keys way == none || keys way == some (s way)) (fun way => (keys way).isSome) (alike keys fun way => some (s way)) := fun way x y => by
      simp only [Bool.or_eq_true, beq_iff_eq] at x
      simp only [alike, beq_iff_eq]
      rcases x with x | x
      · simp [x] at y
      · exact x
    change (if _ then _ else _) = _ at right covers
    split at right
    · rename_i r
      split at covers
      · rename_i c
        simp only [ok_bind, AllSecrets.given, allowed_same (same [] r c), edited_alike e _ (everyPlace_follows e _ same right covers)]
      · cases covers
    · cases right

/-! ## Any witness that is large enough says the same -/

def EveryShows (hash : Hash) (e : Edits) : Prop := ∀ {w t : Option Tree}, OpensOpt hash w t → ∀ s, Shows Eq (everyPlace hash w e s) (everyPlace hash t e s)

theorem both_shows {x y x' y' : Read Bool} (h : Shows Eq x x') (k : Shows Eq y y') : Shows Eq (both x y) (both x' y') :=
  h.bind fun _ _ e => k.bind fun _ _ f => .ok (by rw [e, f])

theorem everyMember_shows {steps : List (ByteArray × Edits)} (ih : ∀ e ∈ steps, EveryShows hash e.2) {r r' : Tree} (h : Opens hash r r') (ask : Asked) :
    Shows Eq (everyMember hash r steps ask) (everyMember hash r' steps ask) := by
  induction steps with
  | nil => simp only [everyMember]; exact .ok rfl
  | cons x rest tail =>
    obtain ⟨step, e⟩ := x
    have rest_ := tail fun e m => ih e (List.mem_cons_of_mem _ m)
    rw [everyMember_cons, everyMember_cons]
    cases e with
    | gone | set => exact both_shows (.ok rfl) rest_
    | _ => exact both_shows ((mapGet_shows _ h 0).bind fun _ _ k => ih _ List.mem_cons_self k _) rest_

theorem everyChanged_shows {steps : List (ByteArray × Edits)} (ih : ∀ e ∈ steps, EveryShows hash e.2) {r r' : Tree} (h : Opens hash r r') (n : Nat) (ask : Asked) :
    Shows Eq (everyChanged hash r n steps ask) (everyChanged hash r' n steps ask) := by
  induction steps with
  | nil => simp only [everyChanged]; exact .ok rfl
  | cons x rest tail =>
    obtain ⟨step, e⟩ := x
    have rest_ := tail fun e m => ih e (List.mem_cons_of_mem _ m)
    cases at_ : stepIndex step with
    | none => rw [everyChanged_none at_, everyChanged_none at_]; exact .ok rfl
    | some i =>
      rw [everyChanged_some at_, everyChanged_some at_]
      cases e with
      | gone | set => exact both_shows (.ok rfl) rest_
      | _ =>
        refine both_shows (Shows.bind (R := OpensOpt hash) ?_ fun _ _ k => ih _ List.mem_cons_self k _) rest_
        split
        · exact (listGet_shows _ h _).map fun _ _ k => .some k
        · exact .ok .none

theorem everyPlace_shows : ∀ (e : Edits), EveryShows hash e
  | .gone, _, _, _, s => by simp only [everyPlace]; exact .ok rfl
  | .set v, _, _, _, s => by simp only [everyPlace]; exact .ok rfl
  | .record b, _, _, _, s => by simp only [everyPlace]; exact .ok rfl
  | .inside steps, _, _, .none, s => by simp only [everyPlace]; exact .ok rfl
  | .inside steps, _, _, .some (w := w') (t := t') h, s => by
    have below : ∀ e ∈ steps, EveryShows hash e.2 := fun e m => everyPlace_shows e.2
    simp only [everyPlace]
    split
    case isFalse => exact .ok rfl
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
      | map => exact everyMember_shows below h s
      | list => exact everyChanged_shows below h n s
      | _ => exact .ok rfl
    | _ => exact .ok rfl
termination_by e => sizeOf e
decreasing_by
  have := List.sizeOf_lt_of_mem m
  obtain ⟨_, _⟩ := e
  simp only [Prod.mk.sizeOf_spec, Edits.inside.sizeOf_spec] at *
  omega

theorem every_shows {w t : Tree} (h : Opens hash w t) (edits : List (List ByteArray × Edits)) (ask : Asked) : Shows Eq (w.every hash edits ask) (t.every hash edits ask) := by
  unfold Tree.every
  generalize (edits.mergeSort fun a b => pathLE a.1 b.1).foldlM (fun all (x : List ByteArray × Edits) => (x.2.put x.1 all).map some) none = all
  match all with
  | .error _ | .ok none => exact .ok rfl
  | .ok (some e) =>
    simp only
    split
    · exact everyPlace_shows e (.some h) ask
    · exact .ok rfl

/-! ## The verdict -/

/-- Two judges with two witnesses never differ on whether the keys cover the edit. -/
theorem one_cover {root : Digest32} {a b : ByteArray} {la lb : WitnessLimits} {v w : Tree} {edits : List (List ByteArray × Edits)} {keys : Secrets} {x y : Bool}
    (first : openWitness root a la = .ok v) (second : openWitness root b lb = .ok w) (apart : NoCollision (v.inputs ++ w.inputs))
    (one : v.covered blake edits keys = .ok x) (other : w.covered blake edits keys = .ok y) : x = y := by
  obtain ⟨gv, rv⟩ := opened_ok first
  obtain ⟨gw, rw_⟩ := opened_ok second
  obtain ⟨u, hv, hw⟩ := merge_good gv gw (rv.trans rw_.symm) (apart.nodes gv gw)
  have a := every_shows hv edits fun way => (keys way).isSome
  have b := every_shows hw edits fun way => (keys way).isSome
  rw [show v.every blake edits _ = _ from one] at a
  rw [show w.every blake edits _ = _ from other] at b
  obtain ⟨_, e, rfl⟩ := a
  obtain ⟨_, e', rfl⟩ := b
  exact Except.ok.inj (e.symm.trans e')

/-- What `private_verdict` says of what the step gave. -/
def Verdict (t : Tree) (s : AllSecrets) (edits : List (List ByteArray × Edits)) : Read Tree → Prop
  | .ok w' => ∃ t', t.edited blake edits none = .ok t' ∧ (t'.veiled blake s).digest blake = w'.digest blake
  | .error (.missing _) => True
  | .error e => t.edited blake edits none = .error e

/-- **What a judge finds with the keys of the edit alone.** If they are the state's where the edit goes, and cover it, then
    a root is the one of the public edit under the state's blinds, and a refusal is the refusal of the public edit, for
    the same reason. -/
theorem private_verdict {root : Digest32} {b : ByteArray} {limits : WitnessLimits} {w t : Tree} {edits : List (List ByteArray × Edits)} {s : AllSecrets} {keys : Secrets}
    (opened : openWitness root b limits = .ok w) (state : Whole false t) (rooted : (t.veiled blake s).digest blake = root) (apart : NoCollision (w.inputs ++ (t.veiled blake s).inputs))
    (right : (t.veiled blake s).Right blake edits keys s) (covers : w.covered blake edits keys = .ok true) : Verdict t s edits (w.edited blake edits (some keys)) := by
  have ht := veiled_whole blake_size state s
  obtain ⟨gw, rw_⟩ := opened_ok opened
  obtain ⟨u, hw, hu⟩ := merge_good gw ht.good (rw_.trans rooted.symm) (apart.nodes gw ht.good)
  cases hu.of_whole ht.2
  have covers : (t.veiled blake s).covered blake edits keys = .ok true := by
    have := every_shows hw edits fun way => (keys way).isSome
    rw [show w.every blake edits _ = _ from covers] at this
    obtain ⟨_, e, rfl⟩ := this
    exact e
  have all := (covering_keys right covers).trans (veiled_edited state edits s)
  cases x : w.edited blake edits (some keys) with
  | ok w' =>
    obtain ⟨u, hu, same⟩ := edit_sound opened ht.good ht.2 rooted apart x
    obtain ⟨t', h, rfl⟩ := map_eq (all.symm.trans hu)
    exact ⟨t', h, same⟩
  | error e =>
    cases e with
    | missing => trivial
    | _ =>
      have := refusal_sound opened ht.good ht.2 rooted apart x (fun _ h => by cases h)
      rw [this] at all
      cases y : t.edited blake edits none with
      | ok => rw [y] at all; cases all
      | error => rw [y] at all; cases all; exact y

/-! ## The keys that a signer makes are such keys

By a run: they cover the edit and are the state's, a secret by one level down too, and without one of them they don't cover it. -/

private def text (s : String) : ByteArray := ByteArray.empty.push 1 ++ s.toUTF8
private def number (n : Nat) : ByteArray := ByteArray.empty.push 3 ++ littleEndian 8 n
private def plain (n : UInt8) : Val := .plain (ByteArray.empty.push n)
private def sampleState : Val := .map [(text "a", .list [plain 1, .map [(number 1, plain 2)], plain 3]), (number 1, plain 4), (text "b", plain 5)]
private def sampleEdits : List (List ByteArray × Edits) :=
  [([text "a", number 1, number 1], .set (.map [(text "x", .list [plain 6, plain 7])])), ([text "a", number 3], .set (plain 8)), ([text "b"], .gone), ([text "c"], .set (plain 9))]
private def sampleKeys (drop : Nat) : Read (Bool × Bool × Bool) := do
  let stateKey := "some state key".toUTF8
  let secrets := stateSecrets stateKey
  let t ← treeOf blake sampleState (some secrets)
  let made ← t.keysOfEdit sampleEdits stateKey
  let keys := keySecrets none none (made.eraseIdx drop)
  return (← t.covered blake sampleEdits keys, ← t.every blake sampleEdits fun way => keys way == none || keys way == secrets way,
    match t.edited blake sampleEdits (some keys), t.edited blake sampleEdits (some secrets) with
      | .ok a, .ok b => a.digest blake == b.digest blake
      | _, _ => false)
#guard (match sampleKeys 100 with | .ok (true, true, true) => true | _ => false)
#guard ((List.range 6).all fun i => match sampleKeys i with | .ok (false, true, false) => true | _ => false)

end ChronologLedger.StateTree

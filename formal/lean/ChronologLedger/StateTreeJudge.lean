import ChronologLedger.StateTreeBlind

/-!
# Judging a private step with the keys of one edit

Whoever runs one step of a private state again gets a witness and the keys that the signer committed to. Three things
decide it: the keys are the committed ones; they cover the edit (`Tree.covered`); the edit gives a root, or is
refused. What that says of the public states is `private_verdict`: a refusal is the refusal of the public edit, whoever
made the keys, and a root is that of the public edit, if the keys are the state's where the edit goes.

Whether keys cover an edit is decided from the edit, the witness and the keys alone, before anything else, and any
witness that is large enough gives the same (`one_cover`). If they don't, the signer has signed keys that do not
make the step.
-/

namespace ChronologLedger.StateTree

/-- Something asked of the places of an edit, by the way there: of one that it goes through with what stands there, of
    one that it sets with nothing. -/
def Asked := List Digest32 → Option Tree → Bool
def Asked.member (ask : Asked) (place : Digest32) : Asked := fun way => ask (place :: way)
def Asked.item (ask : Asked) (i : Nat) : Asked := ask.member (itemPlace i)

variable (hash : Hash)

mutual
/-- Whether it is so for each place of a value. -/
def everyIn : Val → Asked → Bool
  | .plain _, ask | .long _ _, ask => ask [] none
  | .list xs, ask => ask [] none && everyItem xs 0 ask
  | .map kvs, ask => ask [] none && everyEntry kvs ask
def everyItem : List Val → Nat → Asked → Bool
  | [], _, _ => true
  | x :: xs, i, ask => everyIn x (ask.item i) && everyItem xs (i + 1) ask
def everyEntry : List (ByteArray × Val) → Asked → Bool
  | [], _ => true
  | (k, v) :: kvs, ask => everyIn v (ask.member (hash (.key k))) && everyEntry kvs ask
end

/-- Whether both are so. Both are looked at, so what is missing in either is missing. -/
def both (x y : Read Bool) : Read Bool := x >>= fun a => y >>= fun b => .ok (a && b)

mutual
/-- Whether it is so for each place that an edit goes through or sets. A way ends where nothing can be: under a place
    that is not there, though that one still counts, or that has nothing inside, and at a step in a list that is no number. -/
def everyPlace : Option Tree → Edits → Asked → Read Bool
  | _, .gone, _ => .ok true
  | none, .inside _, ask => .ok (ask [] none)
  | _, .set v, ask => .ok (everyIn hash v ask)
  | _, .record _, ask => .ok (ask [] none)
  | some t, .inside steps, ask => both (.ok (ask [] (some t))) (match t.bare with
      | .stub d => .error (.missing d)
      | .top .map _ root => everyMember root steps ask
      | .top .list n root => everyChanged root n steps ask
      | _ => .ok true)
def everyMember (root : Tree) : List (ByteArray × Edits) → Asked → Read Bool
  | [], _ => .ok true
  | (step, e) :: rest, ask => both
    (match e with
      | .gone => .ok true
      | .set v => .ok (everyIn hash v (ask.member (hash (.key step))))
      | .record _ => .ok (ask.member (hash (.key step)) [] none)
      | e => mapGet (hash (.key step)) 0 root >>= fun old => everyPlace old e (ask.member (hash (.key step))))
    (everyMember root rest ask)
def everyChanged (root : Tree) (n : Nat) : List (ByteArray × Edits) → Asked → Read Bool
  | [], _ => .ok true
  | (step, e) :: rest, ask => match stepIndex step with
    | none => everyChanged root n rest ask
    | some index => both
      (match e with
        | .gone => .ok true
        | .set v => .ok (everyIn hash v (ask.item index))
        | .record _ => .ok (ask.item index [] none)
        | e => (if index < n then (listGet (depth n) root index).map some else .ok none) >>= fun old => everyPlace old e (ask.item index))
      (everyChanged root n rest ask)
end

/-- The root is always gone through. -/
def rootAsked (t : Tree) (ask : Asked) : Read Bool := match t with
  | .stub d => .error (.missing d)
  | t => .ok (ask [] (some t))
/-- Whether it is so for the root and each place that a change goes through or sets. `missing` if the witness does not
    show enough to tell. -/
def Tree.every (t : Tree) (ask : Asked) : List (List ByteArray × Edits) → Read Bool
  | [] => .ok true
  | (path, e) :: rest => both (both (rootAsked t ask) (everyPlace hash (some t) (e.alone path) ask)) (t.every ask rest)

/-- The secret for a place is known. For one that is gone through, it makes the salt there; a public one takes none. -/
def covers (keys : Option Secrets) : Asked := fun way old => match old with
  | some t => match allowed hash t (keys.map fun s _ => s way) with
    | .ok _ => true
    | .error _ => false
  | none => match keys with
    | some s => (s way).isSome
    | none => true

/-- **Whether keys cover an edit**: if it is refused, it is not for its keys. -/
def Tree.covered (t : Tree) (edits : List (List ByteArray × Edits)) (keys : Option Secrets) : Read Bool := t.every hash (covers hash keys) edits

/-- None of the keys is another one than the readers', who have some for every place (`all`): what is written is written with
    the same secret, and what is opened is opened with one of theirs. -/
def fitting (keys : Secrets) (all : List Digest32 → Held) : Asked := fun way _ => (keys way).all fun k => k.writes == (all way).writes && k.opens.all fun s => (all way).opens.contains s
/-- That keys are the readers' wherever an edit goes. -/
def Tree.Right (t : Tree) (edits : List (List ByteArray × Edits)) (keys : Secrets) (all : List Digest32 → Held) : Prop := t.every hash (fitting keys all) edits = .ok true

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
      | .record _ => .ok (ask.member (hash (.key step)) [] none)
      | e => mapGet (hash (.key step)) 0 root >>= fun old => everyPlace hash old e (ask.member (hash (.key step)))) (everyMember hash root rest ask) := by
  cases e <;> simp only [everyMember]
theorem everyChanged_none {step : ByteArray} (none_ : stepIndex step = none) (root : Tree) (n : Nat) (e : Edits) (rest : List (ByteArray × Edits)) (ask : Asked) :
    everyChanged hash root n ((step, e) :: rest) ask = everyChanged hash root n rest ask := by
  cases e <;> simp only [everyChanged, none_]
theorem everyChanged_some {step : ByteArray} {index : Nat} (some_ : stepIndex step = some index) (root : Tree) (n : Nat) (e : Edits) (rest : List (ByteArray × Edits)) (ask : Asked) :
    everyChanged hash root n ((step, e) :: rest) ask = both (match e with
      | .gone => .ok true
      | .set v => .ok (everyIn hash v (ask.item index))
      | .record _ => .ok (ask.item index [] none)
      | e => (if index < n then (listGet (depth n) root index).map some else .ok none) >>= fun old => everyPlace hash old e (ask.item index)) (everyChanged hash root n rest ask) := by
  cases e <;> simp only [everyChanged, some_]

/-! ## Two things asked at once -/

/-- `a` and `b` give `c`, at each place. -/
def Follows (a b c : Asked) : Prop := ∀ way old, a way old = true → b way old = true → c way old = true
theorem Follows.member {a b c : Asked} (h : Follows a b c) (place : Digest32) : Follows (a.member place) (b.member place) (c.member place) := fun way => h (place :: way)
theorem Follows.item {a b c : Asked} (h : Follows a b c) (i : Nat) : Follows (a.item i) (b.item i) (c.item i) := h.member _

mutual
theorem everyIn_follows : ∀ (v : Val) {a b c : Asked}, Follows a b c → everyIn hash v a = true → everyIn hash v b = true → everyIn hash v c = true
  | .plain _, a, b, c, h, x, y | .long _ _, a, b, c, h, x, y => by simp only [everyIn] at *; exact h [] _ x y
  | .list xs, a, b, c, h, x, y => by
    simp only [everyIn, Bool.and_eq_true] at *
    exact ⟨h [] _ x.1 y.1, everyItem_follows xs 0 h x.2 y.2⟩
  | .map kvs, a, b, c, h, x, y => by
    simp only [everyIn, Bool.and_eq_true] at *
    exact ⟨h [] _ x.1 y.1, everyEntry_follows kvs h x.2 y.2⟩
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
    | record => exact congrArg _ (h.member _ [] _ (Except.ok.inj x.1) (Except.ok.inj y.1))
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
    | none =>
      rw [everyChanged_none at_] at x y ⊢
      exact tail (fun e m => ih e (List.mem_cons_of_mem _ m)) x y
    | some i =>
      rw [everyChanged_some at_, both_ok] at x y ⊢
      refine ⟨?_, tail (fun e m => ih e (List.mem_cons_of_mem _ m)) x.2 y.2⟩
      have go := ih _ List.mem_cons_self
      cases e with
      | gone => rfl
      | set v => exact congrArg _ (everyIn_follows v (h.item _) (Except.ok.inj x.1) (Except.ok.inj y.1))
      | record => exact congrArg _ (h.item _ [] _ (Except.ok.inj x.1) (Except.ok.inj y.1))
      | _ =>
        obtain ⟨old, ho, x⟩ := bind_ok_true.mp x.1
        obtain ⟨old', ho', y⟩ := bind_ok_true.mp y.1
        cases ho.symm.trans ho'
        exact bind_ok_true.mpr ⟨old, ho, go old (h.item _) x y⟩

theorem everyPlace_follows : ∀ (e : Edits), FollowsAt hash e
  | .gone, _, _, _, _, _, _, _ => by simp only [everyPlace]
  | .set v, _, _, _, _, h, x, y => by simp only [everyPlace, Except.ok.injEq] at *; exact everyIn_follows v h x y
  | .record _, _, _, _, _, h, x, y => by simp only [everyPlace, Except.ok.injEq] at *; exact h [] _ x y
  | .inside _, none, _, _, _, h, x, y => by simp only [everyPlace, Except.ok.injEq] at *; exact h [] _ x y
  | .inside steps, some t, a, b, c, h, x, y => by
    have below : ∀ e ∈ steps, FollowsAt hash e.2 := fun e m => everyPlace_follows e.2
    simp only [everyPlace] at x y ⊢
    obtain ⟨hx, x⟩ := both_ok.mp x
    obtain ⟨hy, y⟩ := both_ok.mp y
    refine both_ok.mpr ⟨congrArg _ (h [] _ (Except.ok.inj hx) (Except.ok.inj hy)), ?_⟩
    split
    · rename_i eq; rw [eq] at x; cases x
    · rename_i eq; rw [eq] at x y; exact everyMember_follows below _ h x y
    · rename_i eq; rw [eq] at x y; exact everyChanged_follows below _ _ h x y
    · rfl
termination_by e => sizeOf e
decreasing_by
  have := List.sizeOf_lt_of_mem m
  obtain ⟨_, _⟩ := e
  simp only [Prod.mk.sizeOf_spec, Edits.inside.sizeOf_spec] at *
  omega

theorem every_follows {t : Tree} {a b c : Asked} (h : Follows a b c) : ∀ {edits : List (List ByteArray × Edits)}, t.every hash a edits = .ok true → t.every hash b edits = .ok true →
    t.every hash c edits = .ok true
  | [], _, _ => rfl
  | (path, e) :: rest, x, y => by
    simp only [Tree.every, both_ok] at x y ⊢
    refine ⟨⟨?_, everyPlace_follows _ _ h x.1.2 y.1.2⟩, every_follows h x.2 y.2⟩
    have x := x.1.1
    have y := y.1.1
    unfold rootAsked at x y ⊢
    cases t <;> first | (cases x; done) | exact congrArg _ (h [] _ (Except.ok.inj x) (Except.ok.inj y))

/-! ## Changes put together ask the same as each alone -/

theorem put_none (e : Edits) : ∀ path, e.put path none = .ok (e.alone path)
  | [] => rfl
  | step :: rest => by simp only [Edits.put, put_none e rest, Edits.alone]; rfl

/-- What is asked of one member. -/
def memberAsked (hash : Hash) (root : Tree) (ask : Asked) (step : ByteArray) (e : Edits) : Read Bool := match e with
  | .gone => .ok true
  | .set v => .ok (everyIn hash v (ask.member (hash (.key step))))
  | .record _ => .ok (ask.member (hash (.key step)) [] none)
  | e => mapGet (hash (.key step)) 0 root >>= fun old => everyPlace hash old e (ask.member (hash (.key step)))
def itemAsked (hash : Hash) (root : Tree) (n : Nat) (ask : Asked) (step : ByteArray) (e : Edits) : Read Bool := match stepIndex step with
  | none => .ok true
  | some index => match e with
    | .gone => .ok true
    | .set v => .ok (everyIn hash v (ask.item index))
    | .record _ => .ok (ask.item index [] none)
    | e => (if index < n then (listGet (depth n) root index).map some else .ok none) >>= fun old => everyPlace hash old e (ask.item index)

theorem everyMember_all {root : Tree} {ask : Asked} {steps : List (ByteArray × Edits)} : everyMember hash root steps ask = .ok true ↔ ∀ x ∈ steps, memberAsked hash root ask x.1 x.2 = .ok true := by
  induction steps with
  | nil => simp [everyMember]
  | cons x rest ih => rw [everyMember_cons, both_ok, ih, List.forall_mem_cons]; rfl
theorem everyChanged_all {root : Tree} {n : Nat} {ask : Asked} {steps : List (ByteArray × Edits)} : everyChanged hash root n steps ask = .ok true ↔ ∀ x ∈ steps, itemAsked hash root n ask x.1 x.2 = .ok true := by
  induction steps with
  | nil => simp [everyChanged]
  | cons x rest ih =>
    obtain ⟨step, e⟩ := x
    rw [List.forall_mem_cons, ← ih]
    cases at_ : stepIndex step with
    | none => rw [everyChanged_none at_]; simp [itemAsked, at_]
    | some i => rw [everyChanged_some at_, both_ok]; simp only [itemAsked, at_]

theorem put_asked (e : Edits) : ∀ (path : List ByteArray) {ask : Asked} {all : Option Edits} {e' : Edits} {old : Option Tree}, e.put path all = .ok e' →
    (∀ a, all = some a → everyPlace hash old a ask = .ok true) → everyPlace hash old (e.alone path) ask = .ok true → everyPlace hash old e' ask = .ok true := by
  intro path
  induction path with
  | nil =>
    intro ask all e' old h _ one
    cases all <;> cases h
    exact one
  | cons step rest ih =>
    intro ask all e' old h had one
    cases all with
    | none => rw [put_none] at h; cases h; exact one
    | some a =>
      cases a with
      | inside steps =>
        simp only [Edits.put] at h
        obtain ⟨new, made, h⟩ := bind_eq h
        cases h
        have had := had _ rfl
        cases old with
        | none => simp only [everyPlace] at had ⊢; exact had
        | some t =>
          simp only [Edits.alone, everyPlace, both_ok] at one had ⊢
          refine ⟨had.1, ?_⟩
          have one := one.2
          have had := had.2
          -- Each of the changes after it is one of those before, or the new one
          have after : ∀ {ok : ByteArray → Edits → Prop}, (∀ x ∈ steps, ok x.1 x.2) → ok step new → ∀ x ∈ (if steps.any (·.1 = step) then steps.map fun p => if p.1 = step then (step, new) else p else steps ++ [(step, new)]), ok x.1 x.2 := by
            intro ok before now x hx
            split at hx
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
              split
              · exact now
              · exact before y hy
            · rcases List.mem_append.mp hx with hx | hx
              · exact before x hx
              · cases List.mem_singleton.mp hx; exact now
          -- What the new one is made of is asked the same
          have step_ : ∀ {ok : ByteArray → Edits → Prop} {place : Asked} {was : Read (Option Tree)}, (∀ x ∈ steps, ok x.1 x.2) → ok step (e.alone rest) →
              (∀ s, ok step (.inside s) ↔ (was >>= fun old => everyPlace hash old (.inside s) place) = .ok true) → ok step new := by
            intro ok place was before now inside
            cases f : steps.find? (·.1 = step) with
            | none => rw [f, Option.map_none, put_none] at made; cases made; exact now
            | some found =>
              have is : found.1 = step := by simpa using List.find?_some f
              have at_ := before found (List.mem_of_find?_eq_some f)
              rw [f, Option.map_some] at made
              rw [is] at at_
              cases ef : found.2 with
              | inside s =>
                rw [ef] at made at_
                cases rest with
                | nil => cases made
                | cons next rest =>
                  obtain ⟨old, ho, had⟩ := bind_ok_true.mp ((inside s).mp at_)
                  obtain ⟨old', ho', one⟩ := bind_ok_true.mp ((inside _).mp now)
                  cases ho.symm.trans ho'
                  have := ih (old := old) made (fun a h => by cases h; exact had) one
                  have shape : ∃ s', new = .inside s' := by
                    simp only [Edits.put] at made
                    obtain ⟨_, _, h⟩ := bind_eq made
                    cases h
                    exact ⟨_, rfl⟩
                  obtain ⟨s', rfl⟩ := shape
                  exact (inside s').mpr (bind_ok_true.mpr ⟨old, ho, this⟩)
              | _ => rw [ef] at made; cases rest <;> cases made
          generalize t.bare = b at one had ⊢
          split
          · cases had
          · simp only [everyMember_all, List.forall_mem_singleton] at one had ⊢
            exact after (ok := fun step e => memberAsked hash _ ask step e = .ok true) had (step_ (ok := fun step e => memberAsked hash _ ask step e = .ok true) (place := ask.member (hash (.key step))) (was := mapGet (hash (.key step)) 0 _) had one (fun s => Iff.rfl))
          · simp only [everyChanged_all, List.forall_mem_singleton] at one had ⊢
            rename_i n root
            refine after (ok := fun step e => itemAsked hash root n ask step e = .ok true) had ?_
            cases at_ : stepIndex step with
            | none => simp [itemAsked, at_]
            | some i =>
              refine step_ (ok := fun step e => itemAsked hash root n ask step e = .ok true) (place := ask.item i) (was := if i < n then (listGet (depth n) root i).map some else .ok none) had one ?_
              simp [itemAsked, at_]
          · rfl
      | _ => cases h

/-- So they may be asked of the changes put together, as an edit makes them. -/
theorem every_together {t : Tree} {ask : Asked} : ∀ {edits : List (List ByteArray × Edits)} {all : Option Edits} {e : Edits}, t.every hash ask edits = .ok true →
    (∀ a, all = some a → everyPlace hash (some t) a ask = .ok true) → edits.foldlM (fun all (path, e) => (e.put path all).map some) all = .ok (some e) → everyPlace hash (some t) e ask = .ok true
  | [], _, _, _, had, h => by cases h; exact had _ rfl
  | (path, x) :: rest, all, e, every, had, h => by
    simp only [Tree.every, both_ok] at every
    simp only [List.foldlM_cons] at h
    obtain ⟨next, made, h⟩ := bind_eq h
    obtain ⟨e', made, rfl⟩ := map_eq made
    exact every_together every.2 (fun a h => by cases h; exact put_asked x path (by assumption) had every.1.2) h
theorem every_perm {t : Tree} {ask : Asked} {edits edits' : List (List ByteArray × Edits)} (same : edits.Perm edits') (h : t.every hash ask edits = .ok true) : t.every hash ask edits' = .ok true := by
  have all : ∀ {edits : List (List ByteArray × Edits)}, t.every hash ask edits = .ok true ↔ ∀ x ∈ edits, both (rootAsked t ask) (everyPlace hash (some t) (x.2.alone x.1) ask) = .ok true := by
    intro edits
    induction edits with
    | nil => simp [Tree.every]
    | cons x rest ih => simp only [Tree.every]; rw [both_ok, ih, List.forall_mem_cons]
  exact all.mpr fun x hx => all.mp h x (same.mem_iff.mpr hx)

/-- What is asked of the changes one by one, asked of the edit they are. -/
theorem every_edit {t : Tree} {ask : Asked} {edits : List (List ByteArray × Edits)} (h : t.every hash ask edits = .ok true) {e : Edits}
    (is : (edits.mergeSort fun a b => pathLE a.1 b.1).foldlM (fun all (path, e) => (e.put path all).map some) none = .ok (some e)) :
    ask [] (some t) = true ∧ everyPlace hash (some t) e ask = .ok true := by
  have sorted := every_perm (List.mergeSort_perm edits fun a b => pathLE a.1 b.1).symm h
  refine ⟨?_, every_together sorted (fun _ h => by cases h) is⟩
  cases edits with
  | nil => simp at is; cases is
  | cons x rest =>
    simp only [Tree.every, both_ok] at h
    have h := h.1.1
    unfold rootAsked at h
    split at h
    · cases h
    · exact Except.ok.inj h

/-! ## Only the keys where an edit goes matter -/

theorem covers_known {keys : Secrets} {way : List Digest32} {old : Option Tree} (h : covers hash (some keys) way old = true) : (keys way).isSome = true := by
  cases old with
  | none => exact h
  | some t =>
    cases e : keys way with
    | some => rfl
    | none => cases t <;> simp [covers, allowed, Secrets.here, e] at h

theorem covers_through {keys : Secrets} {t : Tree} (h : covers hash (some keys) [] (some t) = true) : allowed hash t (some keys) = .ok () := by
  have same : allowed hash t ((some keys).map fun s _ => s []) = allowed hash t (some keys) := by cases t <;> rfl
  simp only [covers] at h
  rw [same] at h
  cases e : allowed hash t (some keys) with
  | ok => rfl
  | error => rw [e] at h; cases h

/-- Where two write the same, and both open what stands there. -/
def alike (hash : Hash) (p q : Secrets) : Asked := fun way old => (p way).map (·.writes) == (q way).map (·.writes) && (covers hash (some p) way old && covers hash (some q) way old)
theorem cover_same {p q : Secrets} {old : Option Tree} (h : alike hash p q [] old = true) (t : Tree) : cover hash t (some p) = cover hash t (some q) := by
  simp only [alike, Bool.and_eq_true, beq_iff_eq] at h
  have h := h.1
  simp only [cover, Secrets.here]
  cases a : p [] <;> cases b : q [] <;> simp_all
theorem allowed_same {p q : Secrets} {t : Tree} (h : alike hash p q [] (some t) = true) : allowed hash t (some p) = allowed hash t (some q) := by
  simp only [alike, Bool.and_eq_true] at h
  rw [covers_through h.2.1, covers_through h.2.2]

mutual
theorem treeOf_alike : ∀ (v : Val) {p q : Secrets}, everyIn hash v (alike hash p q) = true → treeOf hash v (some p) = treeOf hash v (some q)
  | .plain b, p, q, c => by simp only [everyIn] at c; simp only [treeOf, cover_same c]
  | .long kind b, p, q, c => by simp only [everyIn] at c; simp only [treeOf, cover_same c]
  | .list xs, p, q, c => by
    simp only [everyIn, Bool.and_eq_true] at c
    simp only [treeOf, cover_same c.1, itemsOf_alike xs 0 c.2]
  | .map kvs, p, q, c => by
    simp only [everyIn, Bool.and_eq_true] at c
    simp only [treeOf, cover_same c.1, entriesOf_alike kvs c.2]
theorem itemsOf_alike : ∀ (xs : List Val) (i : Nat) {p q : Secrets}, everyItem hash xs i (alike hash p q) = true → itemsOf hash xs i (some p) = itemsOf hash xs i (some q)
  | [], i, p, q, _ => rfl
  | x :: xs, i, p, q, c => by
    simp only [everyItem, Bool.and_eq_true] at c
    simp only [itemsOf, Option.map_some, treeOf_alike x (p := p.item i) (q := q.item i) c.1, itemsOf_alike xs (i + 1) c.2]
theorem entriesOf_alike : ∀ (kvs : List (ByteArray × Val)) {p q : Secrets}, everyEntry hash kvs (alike hash p q) = true → entriesOf hash kvs (some p) = entriesOf hash kvs (some q)
  | [], p, q, _ => rfl
  | (k, v) :: kvs, p, q, c => by
    simp only [everyEntry, Bool.and_eq_true] at c
    simp only [entriesOf, Option.map_some, treeOf_alike v (p := p.member _) (q := q.member _) c.1, entriesOf_alike kvs c.2]
end

def Same (hash : Hash) (e : Edits) : Prop := ∀ (old : Option Tree) {p q : Secrets}, everyPlace hash old e (alike hash p q) = .ok true → edited hash old e (some p) = edited hash old e (some q)

theorem membersEdited_alike {steps : List (ByteArray × Edits)} (ih : ∀ e ∈ steps, Same hash e.2) (root : Tree) {p q : Secrets}
    (c : everyMember hash root steps (alike hash p q) = .ok true) : membersEdited hash root steps (some p) = membersEdited hash root steps (some q) := by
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
    | record b =>
      have := fun old => at_ old (p := p.member (hash (.key step))) (q := q.member (hash (.key step))) (by simp only [everyPlace]; exact one)
      simp only [membersEdited, rest_, Option.map_some, this]
    | inside =>
      obtain ⟨old, ho, one⟩ := bind_eq one
      simp only [membersEdited, rest_, Option.map_some, ho, ok_bind, at_ old (p := p.member _) (q := q.member _) one]

theorem itemsEdited_alike {steps : List (ByteArray × Edits)} (ih : ∀ e ∈ steps, Same hash e.2) (root : Tree) (n : Nat) {p q : Secrets}
    (c : everyChanged hash root n steps (alike hash p q) = .ok true) : itemsEdited hash root n steps (some p) = itemsEdited hash root n steps (some q) := by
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
      | record b =>
        have := fun old => go old (p := p.item i) (q := q.item i) (by simp only [everyPlace]; exact one)
        simp only [itemsEdited, at_, rest_, Option.map_some, this]
      | inside =>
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
    simp only [everyPlace, both_ok, Except.ok.injEq] at c
    obtain ⟨here, c⟩ := c
    simp only [edited, allowed_same here]
    refine congrArg _ (funext fun _ => ?_)
    split
    · rfl
    · rename_i eq; rw [eq] at c; simp only [membersEdited_alike below _ c, cover_same here]
    · rename_i eq; rw [eq] at c; simp only [itemsEdited_alike below _ _ c, cover_same here]
    · rfl
termination_by e => sizeOf e
decreasing_by
  have := List.sizeOf_lt_of_mem m
  obtain ⟨_, _⟩ := e
  simp only [Prod.mk.sizeOf_spec, Edits.inside.sizeOf_spec] at *
  omega

/-- **Right keys that cover an edit do what all of the readers' keys do**: the same state, or a refusal for the same reason. -/
theorem covering_keys {t : Tree} {edits : List (List ByteArray × Edits)} {keys : Secrets} {all : List Digest32 → Held} (right : t.Right hash edits keys all) (covered : t.covered hash edits (some keys) = .ok true) :
    t.edited hash edits (some keys) = t.edited hash edits (some fun way => some (all way)) := by
  have same := every_follows (c := alike hash keys fun way => some (all way)) (fun way old x y => by
    obtain ⟨k, here⟩ := Option.isSome_iff_exists.mp (covers_known y)
    simp only [fitting, here, Option.all_some, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at x
    simp only [alike, here, Option.map_some, x.1, BEq.rfl, y, Bool.true_and]
    cases old with
    | none => rfl
    | some t =>
      simp only [covers, Option.map_some] at y ⊢
      cases t with
      | blind salt below =>
        simp only [allowed, Secrets.here, here] at y ⊢
        have found : (k.opens.any fun s => decide (hash (.salt s (below.digest hash)) = salt)) = true := by
          cases f : k.opens.any fun s => decide (hash (.salt s (below.digest hash)) = salt) with
          | true => rfl
          | false => rw [f] at y; cases y
        obtain ⟨s, m, made⟩ := List.any_eq_true.mp found
        rw [List.any_eq_true.mpr ⟨s, x.2 s m, made⟩]; rfl
      | _ => simp [allowed] at y) right covered
  unfold Tree.edited
  cases put : (edits.mergeSort fun a b => pathLE a.1 b.1).foldlM (fun all (x : List ByteArray × Edits) => (x.2.put x.1 all).map some) none with
  | error => rfl
  | ok e => cases e with
    | none => rfl
    | some e =>
      obtain ⟨root, rest⟩ := every_edit same put
      simp only [ok_bind, allowed_same root, edited_alike e _ rest]

/-! ## With covering keys, the edit does under the blinds what it does in public

Whoever made the keys: a refusal is the refusal of the public edit. Only what is new may have another blind than the
state's readers would give it. -/

abbrev bareEntry : Digest32 → Tree → Tree := fun _ v => v.strip
abbrev bareItem : Nat → Tree → Tree := fun _ v => v.strip
theorem bare_leaves : Leaves bareItem := fun _ _ => rfl

theorem strip_map {t : Tree} : ∀ {turns : List Bool}, Part hid t turns → t.strip = t.mapVals bareEntry := by
  induction t with
  | inner l r hl hr => intro turns h; obtain ⟨_, a, b⟩ := h.of_inner; simp only [Tree.strip, Tree.mapVals, hl a, hr b]
  | empty | leaf => intro _ _; rfl
  | _ => intro _ h; have := h.1 rfl; first | (simp [Tree.fits, Place.open_, Place.takesBlind] at this; done) | cases h.2

theorem strip_list (level : Nat) : ∀ {t : Tree} {count start : Nat}, t.fits (.list (.places hid) level count) = true → t.whole = true → t.strip = t.listVals bareItem level start := by
  induction level with
  | zero => intro _ _ _ _ _; rfl
  | succ level ih =>
    intro t count start fits whole
    cases t with
    | pair l r =>
      obtain ⟨_, _, _, e, _, fl, fr⟩ := pair_fits fits
      cases e
      simp only [Tree.whole, Bool.and_eq_true] at whole
      simp only [Tree.strip, Tree.listVals, ← ih (start := start) fl whole.1, ← ih (start := start + 2 ^ level) fr whole.2]
    | blank => rfl
    | stub => cases whole
    | _ => simp [Tree.fits, Place.open_, Place.takesBlind] at fits

theorem bind_same {α β : Type} {x : Read α} {f g : α → Read β} (h : ∀ a, x = .ok a → f a = g a) : x >>= f = x >>= g := by
  cases x with
  | error => rfl
  | ok a => exact h a rfl

theorem close_strip {p : Secrets} (here : p.here.isSome = true) (k : Kind) (n : Nat) (root : Tree) :
    (closeTop k n root.strip >>= fun t => cover hash t none) = (closeTop k n root >>= fun t => cover hash t (some p)).map Tree.strip := by
  obtain ⟨secret, e⟩ := Option.isSome_iff_exists.mp here
  unfold closeTop
  split
  · simp only [ok_bind, cover, e]; rfl
  · rfl

theorem longTree_strip {k : Kind} {b : ByteArray} {t : Tree} (h : longTree k b = .ok t) : t.strip = t := by
  have fits := (longTree_keeps (hid := false) h)
  unfold longTree at h
  split at h
  · cases h
  rename_i long
  have kinds : k = .text ∨ k = .bytes := Decidable.byContradiction fun h => long (.inl h)
  unfold closeTop at h
  dsimp only at h
  split at h <;> cases h
  rcases kinds with rfl | rfl <;>
  · simp only [under, Bool.false_eq_true, ↓reduceIte, Tree.fits, Place.open_, Bool.and_eq_true] at fits
    simp only [Tree.strip, strip_pieces _ fits.1.2.2 fits.2]

section
variable (wide : ∀ b, (hash b).size = 32)
include wide
set_option linter.unusedSectionVars false

mutual
theorem treeOf_strip : ∀ (v : Val) {p : Secrets}, everyIn hash v (covers hash (some p)) = true → treeOf hash v none = (treeOf hash v (some p)).map Tree.strip
  | .plain b, p, c => by
    simp only [everyIn] at c
    obtain ⟨secret, e⟩ := Option.isSome_iff_exists.mp (covers_known c)
    simp only [treeOf, cover, Secrets.here, e]; rfl
  | .long kind b, p, c => by
    simp only [everyIn] at c
    obtain ⟨secret, e⟩ := Option.isSome_iff_exists.mp (covers_known c)
    simp only [treeOf, map_bind]
    refine bind_same fun t h => ?_
    simp only [cover, Secrets.here, e, Except.map, Tree.strip, longTree_strip h]
  | .list xs, p, c => by
    simp only [everyIn, Bool.and_eq_true] at c
    simp only [treeOf, itemsOf_strip xs 0 c.2, bind_map, map_bind, mapFrom_length]
    refine bind_same fun ts h => ?_
    have all := itemsOf_keeps wide xs h
    have fits := listOf_fits (.places true) _ (depth_enough ts.length) all
    rw [listOf_vals bare_leaves _ _ _ (depth_enough ts.length), ← strip_list _ fits.1 fits.2]
    exact (close_strip (covers_known c.1) ..).trans (map_bind _ _ _)
  | .map kvs, p, c => by
    simp only [everyIn, Bool.and_eq_true] at c
    simp only [treeOf, entriesOf_strip kvs c.2, bind_map, map_bind, List.length_map, mapOf_vals]
    refine bind_same fun es h => bind_same fun root made => ?_
    rw [← strip_map (mapOf_keeps 256 (turns := []) rfl (entriesOf_keeps wide kvs h) made).1]
    exact (close_strip (covers_known c.1) ..).trans (map_bind _ _ _)
theorem itemsOf_strip : ∀ (xs : List Val) (i : Nat) {p : Secrets}, everyItem hash xs i (covers hash (some p)) = true → itemsOf hash xs i none = (itemsOf hash xs i (some p)).map (mapFrom bareItem i)
  | [], i, p, _ => rfl
  | x :: xs, i, p, c => by
    simp only [everyItem, Bool.and_eq_true] at c
    simp only [itemsOf, Option.map_none, Option.map_some, treeOf_strip x (p := p.item i) c.1, itemsOf_strip xs (i + 1) c.2, bind_map, map_bind]
    rfl
theorem entriesOf_strip : ∀ (kvs : List (ByteArray × Val)) {p : Secrets}, everyEntry hash kvs (covers hash (some p)) = true → entriesOf hash kvs none = (entriesOf hash kvs (some p)).map (List.map (onEntry bareEntry))
  | [], p, _ => rfl
  | (k, v) :: kvs, p, c => by
    simp only [everyEntry, Bool.and_eq_true] at c
    simp only [entriesOf, Option.map_none, Option.map_some, treeOf_strip v (p := p.member _) c.1, entriesOf_strip kvs c.2, bind_map, map_bind]
    rfl
end

/-- What an edit makes at a place, without its blinds. -/
def Strips (hash : Hash) (e : Edits) : Prop := ∀ (old : Option Tree) {p : Secrets}, (∀ o, old = some o → Whole true o) → everyPlace hash old e (covers hash (some p)) = .ok true →
  edited hash (old.map Tree.strip) e none = (edited hash old e (some p)).map Tree.strip

omit wide in
theorem mapGet_whole' {root : Tree} (part : Part hid root []) {p : Digest32} {was : Option Tree} (h : mapGet p 0 root = .ok was) : ∀ o, was = some o → Whole hid o := by
  rintro o rfl
  have clear := mapGet_clear p 0 (t := root) (turns := []) part.1
  rw [h] at clear
  exact ⟨clear o rfl, (whole_mapGet _ part.2 0).2 o h⟩

theorem membersEdited_strip {steps : List (ByteArray × Edits)} (ih : ∀ e ∈ steps, Strips hash e.2) {root : Tree} (part : Part true root []) {p : Secrets}
    (c : everyMember hash root steps (covers hash (some p)) = .ok true) :
    membersEdited hash (root.mapVals bareEntry) steps none = (membersEdited hash root steps (some p)).map (List.map (onChange bareEntry)) := by
  induction steps with
  | nil => simp only [membersEdited]; rfl
  | cons x rest tail =>
    obtain ⟨step, e⟩ := x
    rw [everyMember_cons, both_ok] at c
    obtain ⟨one, c⟩ := c
    have rest_ := tail (fun e m => ih e (List.mem_cons_of_mem _ m)) c
    have at_ := ih _ List.mem_cons_self
    have done : ∀ {x y : Read (Option Tree)}, x = y.map (Option.map Tree.strip) →
        (do return (hash (.key step), ← x) :: (← membersEdited hash (root.mapVals bareEntry) rest none) : Read (List Change)) =
          (do return (hash (.key step), ← y) :: (← membersEdited hash root rest (some p)) : Read (List Change)).map (List.map (onChange bareEntry)) := by
      rintro x y rfl
      rw [rest_]
      simp only [bind_map, map_bind]
      rfl
    cases e with
    | gone => simp only [membersEdited]; exact done rfl
    | set v =>
      simp only [membersEdited, Option.map_none, Option.map_some, treeOf_strip wide v (p := p.member _) (Except.ok.inj one)]
      exact done (by cases treeOf hash v (some (p.member (hash (.key step)))) <;> rfl)
    | record b =>
      simp only [membersEdited, Option.map_none, Option.map_some, mapGet_vals]
      refine done ?_
      cases ho : mapGet (hash (.key step)) 0 root with
      | error => rfl
      | ok old =>
        have := at_ old (p := p.member _) (mapGet_whole' part ho) (by simp only [everyPlace]; exact one)
        simp only [Except.map, ok_bind]
        simp only at this
        rw [this]
        cases edited hash old _ (some (p.member (hash (.key step)))) <;> rfl
    | inside =>
      obtain ⟨old, ho, one⟩ := bind_eq one
      simp only [membersEdited, Option.map_none, Option.map_some, mapGet_vals, ho, ok_bind, Except.map]
      have := at_ old (p := p.member _) (mapGet_whole' part ho) one
      refine done ?_
      simp only at this
      rw [this]
      cases edited hash old _ (some (p.member (hash (.key step)))) <;> rfl

theorem itemsEdited_strip {steps : List (ByteArray × Edits)} (ih : ∀ e ∈ steps, Strips hash e.2) {root : Tree} {n : Nat} (fits : root.fits (.list (.places true) (depth n) n) = true)
    (whole : root.whole = true) {p : Secrets} (c : everyChanged hash root n steps (covers hash (some p)) = .ok true) :
    itemsEdited hash (root.listVals bareItem (depth n) 0) n steps none = (itemsEdited hash root n steps (some p)).map (List.map (onItemChange bareItem)) := by
  induction steps with
  | nil => simp only [itemsEdited]; rfl
  | cons x rest tail =>
    obtain ⟨step, e⟩ := x
    cases index : stepIndex step with
    | none => cases e <;> simp only [itemsEdited, index] <;> rfl
    | some i =>
      rw [everyChanged_some index, both_ok] at c
      obtain ⟨one, c⟩ := c
      have rest_ := tail (fun e m => ih e (List.mem_cons_of_mem _ m)) c
      have at_ := ih _ List.mem_cons_self
      have done : ∀ {x y : Read (Option Tree)}, x = y.map (Option.map Tree.strip) →
          (do return (i, ← x) :: (← itemsEdited hash (root.listVals bareItem (depth n) 0) n rest none) : Read (List (Nat × Option Tree))) =
            (do return (i, ← y) :: (← itemsEdited hash root n rest (some p)) : Read (List (Nat × Option Tree))).map (List.map (onItemChange bareItem)) := by
        rintro x y rfl
        rw [rest_]
        simp only [bind_map, map_bind]
        rfl
      cases e with
      | gone => simp only [itemsEdited, index]; exact done rfl
      | set v =>
        simp only [itemsEdited, index, Option.map_none, Option.map_some, treeOf_strip wide v (p := p.item i) (Except.ok.inj one)]
        exact done (by cases treeOf hash v (some (p.item i)) <;> rfl)
      | record b =>
        have one : ∀ old, everyPlace hash old (.record b) (covers hash (some (p.item i))) = .ok true := fun old => by simp only [everyPlace]; exact one
        simp only [itemsEdited, index, Option.map_none, Option.map_some]
        refine done ?_
        split
        · rename_i lt
          simp only [listGet_vals _ _ _ _ _ (Nat.lt_of_lt_of_le lt (depth_enough n))]
          have clear := listGet_clear _ fits lt (depth_enough n)
          cases hv : listGet (depth n) root i with
          | error => rfl
          | ok v =>
            rw [hv] at clear
            have := at_ (some v) (p := p.item i) (fun o e => by cases e; exact ⟨item_node clear, (whole_listGet (depth n) whole i).2 v hv⟩) (one _)
            simp only [Option.map_some] at this
            simp only [Except.map, ok_bind]
            rw [this]
            cases edited hash (some v) _ (some (p.item i)) <;> rfl
        · have := at_ none (p := p.item i) (fun _ e => by cases e) (one _)
          simp only [Option.map_none] at this
          simp only [ok_bind]
          rw [this]
          cases edited hash none _ (some (p.item i)) <;> rfl
      | inside =>
        obtain ⟨old, ho, one⟩ := bind_eq one
        simp only [itemsEdited, index, Option.map_none, Option.map_some]
        refine done ?_
        split at ho
        · rename_i lt
          obtain ⟨v, hv, rfl⟩ := map_eq ho
          have clear := listGet_clear _ fits lt (depth_enough n)
          rw [hv] at clear
          have := at_ (some v) (p := p.item i) (fun o e => by cases e; exact ⟨item_node clear, (whole_listGet (depth n) whole i).2 v hv⟩) one
          simp only [Option.map_some] at this
          simp only [lt, ↓reduceIte, listGet_vals _ _ _ _ _ (Nat.lt_of_lt_of_le lt (depth_enough n)), hv, Except.map, ok_bind]
          rw [this]
          cases edited hash (some v) _ (some (p.item i)) <;> rfl
        · rename_i lt
          cases ho
          have := at_ none (p := p.item i) (fun _ e => by cases e) one
          simp only [Option.map_none] at this
          simp only [lt, ↓reduceIte, ok_bind]
          rw [this]
          cases edited hash none _ (some (p.item i)) <;> rfl

theorem edited_strip : ∀ (e : Edits), Strips hash e
  | .gone, old, p, _, _ => by simp only [edited]; rfl
  | .set v, old, p, _, c => by
    simp only [everyPlace, Except.ok.injEq] at c
    simp only [edited]; exact treeOf_strip wide v c
  | .record b, old, p, _, c => by
    simp only [everyPlace, Except.ok.injEq] at c
    obtain ⟨secret, e⟩ := Option.isSome_iff_exists.mp (covers_known c)
    simp only [edited]
    split
    · simp only [cover, Secrets.here, e]; rfl
    · rfl
  | .inside steps, none, p, _, _ => by simp only [Option.map_none, edited]; rfl
  | .inside steps, some t, p, state, c => by
    have below : ∀ e ∈ steps, Strips hash e.2 := fun e m => edited_strip e.2
    simp only [everyPlace, both_ok, Except.ok.injEq] at c
    obtain ⟨here, c⟩ := c
    have known := covers_known here
    have open_ := covers_through here
    obtain ⟨fits, whole⟩ := state t rfl
    cases t with
    | blind salt u =>
      simp only [Tree.fits, Bool.and_eq_true] at fits
      have fits := fits.2
      simp only [Option.map_some, edited, open_, ok_bind, Tree.bare, Tree.strip] at c ⊢
      cases u with
      | value | record => rfl
      | top k n root =>
        simp only [Tree.whole] at whole
        cases k with
        | map =>
          simp only [Tree.fits, Place.open_, Bool.and_eq_true] at fits
          have part : Part true root [] := ⟨fun _ => fits.2.1, whole⟩
          simp only [Tree.strip, strip_map part, allowed, ok_bind]
          rw [membersEdited_strip wide below part c]
          simp only [bind_map, map_bind]
          refine bind_same fun cs made => ?_
          simp only [places_onChange]
          refine need_map fun _ => ?_
          simp only [countWith_vals, mapWith_vals, bind_map, map_bind]
          refine bind_same fun count _ => bind_same fun new h => ?_
          have ok := membersEdited_keeps wide (s := some p) (fun e m => edited_keeps wide e.2) fits.2.1 whole made
          rw [← strip_map (mapWith_keeps (turns := []) part (by simp) ok h).1]
          exact (close_strip known ..).trans (map_bind _ _ _)
        | list =>
          simp only [Tree.fits, Place.open_, Bool.and_eq_true] at fits
          simp only [Tree.strip, strip_list _ (start := 0) fits.2 whole, allowed, ok_bind]
          rw [itemsEdited_strip wide below fits.2 whole c]
          simp only [bind_map, map_bind]
          refine bind_same fun cs made => ?_
          simp only [set_items, gone_items, high_items]
          refine need_map fun _ => ?_
          simp only [listWith_vals bare_leaves, bind_map, map_bind]
          refine bind_same fun new h => ?_
          have ok := itemsEdited_keeps wide (s := some p) (fun e m => edited_keeps wide e.2) fits.2 whole made
          have kept := list_keeps fits.2 whole (fun c hc => by
            obtain ⟨⟨i, x⟩, hx, e⟩ := List.mem_filterMap.mp hc
            cases x with
            | none => cases e
            | some v => cases e; exact good_item (ok _ hx v rfl).1 (ok _ hx v rfl).2) h
          rw [← strip_list _ kept.1 kept.2]
          exact (close_strip known ..).trans (map_bind _ _ _)
        | _ => rfl
      | _ => first | (cases whole; done) | (simp [Tree.fits] at fits; done) | (simp [Tree.fits, Place.takesBlind] at fits; done)
    | _ => first | (cases whole; done) | (simp [Tree.fits] at fits; done) | (simp [Tree.fits, Place.open_] at fits; done)
termination_by e => sizeOf e
decreasing_by
  have := List.sizeOf_lt_of_mem m
  obtain ⟨_, _⟩ := e
  simp only [Prod.mk.sizeOf_spec, Edits.inside.sizeOf_spec] at *
  omega
end

/-- **With keys that cover it, an edit does under the blinds what it does in public**, whoever made the keys: the same
    state comes out, or a refusal for the same reason. -/
theorem covered_edit (wide : ∀ b, (hash b).size = 32) {t : Tree} (whole : Whole true t) {edits : List (List ByteArray × Edits)} {keys : Secrets} (covered : t.covered hash edits (some keys) = .ok true) :
    t.strip.edited hash edits none = (t.edited hash edits (some keys)).map Tree.strip := by
  unfold Tree.edited
  cases all : (edits.mergeSort fun a b => pathLE a.1 b.1).foldlM (fun all (x : List ByteArray × Edits) => (x.2.put x.1 all).map some) none with
  | error => rfl
  | ok e => cases e with
    | none => rfl
    | some e =>
      obtain ⟨here, rest⟩ := every_edit covered all
      have := edited_strip wide e (some t) (fun _ h => by cases h; exact whole) rest
      simp only [Option.map_some] at this
      have open_ := covers_through here
      have bare : allowed hash t.strip none = .ok () := by
        obtain ⟨fits, whole⟩ := whole
        cases t with
        | blind salt u =>
          simp only [Tree.fits, Bool.and_eq_true] at fits
          have fits := fits.2
          cases u <;> first | rfl | (cases whole; done) | (simp [Tree.fits] at fits; done) | (simp [Tree.fits, Place.takesBlind] at fits; done)
        | _ => first | (cases whole; done) | (simp [Tree.fits] at fits; done) | (simp [Tree.fits, Place.open_] at fits; done)
      simp only [ok_bind, open_, bare, this]

/-! ## Any witness that is large enough says the same -/

/-- It is the same for a place whatever is closed below. -/
def Steady (hash : Hash) (ask : Asked) : Prop := ∀ way {w t : Tree}, Opens hash w t → w.isStub = false → ask way (some w) = ask way (some t)
theorem Steady.member {ask : Asked} (h : Steady hash ask) (p : Digest32) : Steady hash (ask.member p) := fun way => h (p :: way)
theorem Steady.item {ask : Asked} (h : Steady hash ask) (i : Nat) : Steady hash (ask.item i) := h.member _
theorem covers_steady (keys : Option Secrets) : Steady hash (covers hash keys) := by
  intro way w t h seen
  cases h with
  | stub => cases seen
  | blind _ h => cases keys <;> simp only [covers, Option.map_none, Option.map_some, allowed, h.digest]
  | _ => cases keys <;> rfl

def EveryShows (hash : Hash) (e : Edits) : Prop := ∀ {w t : Option Tree}, OpensOpt hash w t → ∀ {ask : Asked}, Steady hash ask → Shows Eq (everyPlace hash w e ask) (everyPlace hash t e ask)

theorem both_shows {x y x' y' : Read Bool} (h : Shows Eq x x') (k : Shows Eq y y') : Shows Eq (both x y) (both x' y') :=
  h.bind fun _ _ e => k.bind fun _ _ f => .ok (by rw [e, f])

theorem everyMember_shows {steps : List (ByteArray × Edits)} (ih : ∀ e ∈ steps, EveryShows hash e.2) {r r' : Tree} (h : Opens hash r r') {ask : Asked} (steady : Steady hash ask) :
    Shows Eq (everyMember hash r steps ask) (everyMember hash r' steps ask) := by
  induction steps with
  | nil => simp only [everyMember]; exact .ok rfl
  | cons x rest tail =>
    obtain ⟨step, e⟩ := x
    have rest_ := tail fun e m => ih e (List.mem_cons_of_mem _ m)
    rw [everyMember_cons, everyMember_cons]
    cases e with
    | gone | set | record => exact both_shows (.ok rfl) rest_
    | _ => exact both_shows ((mapGet_shows _ h 0).bind fun _ _ k => ih _ List.mem_cons_self k (steady.member _)) rest_

theorem everyChanged_shows {steps : List (ByteArray × Edits)} (ih : ∀ e ∈ steps, EveryShows hash e.2) {r r' : Tree} (h : Opens hash r r') (n : Nat) {ask : Asked} (steady : Steady hash ask) :
    Shows Eq (everyChanged hash r n steps ask) (everyChanged hash r' n steps ask) := by
  induction steps with
  | nil => simp only [everyChanged]; exact .ok rfl
  | cons x rest tail =>
    obtain ⟨step, e⟩ := x
    have rest_ := tail fun e m => ih e (List.mem_cons_of_mem _ m)
    cases at_ : stepIndex step with
    | none => rw [everyChanged_none at_, everyChanged_none at_]; exact rest_
    | some i =>
      rw [everyChanged_some at_, everyChanged_some at_]
      cases e with
      | gone | set | record => exact both_shows (.ok rfl) rest_
      | _ =>
        refine both_shows (Shows.bind (R := OpensOpt hash) ?_ fun _ _ k => ih _ List.mem_cons_self k (steady.item _)) rest_
        split
        · exact (listGet_shows _ h _).map fun _ _ k => .some k
        · exact .ok .none

theorem everyPlace_shows : ∀ (e : Edits), EveryShows hash e
  | .gone, _, _, _, _, _ => by simp only [everyPlace]; exact .ok rfl
  | .set v, _, _, _, _, _ => by simp only [everyPlace]; exact .ok rfl
  | .record b, _, _, _, _, _ => by simp only [everyPlace]; exact .ok rfl
  | .inside steps, _, _, .none, _, _ => by simp only [everyPlace]; exact .ok rfl
  | .inside steps, _, _, .some (w := w') (t := t') h, ask, steady => by
    have below : ∀ e ∈ steps, EveryShows hash e.2 := fun e m => everyPlace_shows e.2
    simp only [everyPlace]
    have same : w'.isStub = true ∨ ask [] (some w') = ask [] (some t') := by
      cases seen : w'.isStub with
      | true => exact .inl rfl
      | false => exact .inr (steady [] h seen)
    rcases same with stub | same
    · cases w' <;> first | (cases stub; done) | trivial
    rw [same]
    refine both_shows (.ok rfl) ?_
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
      | map => exact everyMember_shows below h steady
      | list => exact everyChanged_shows below h n steady
      | _ => exact .ok rfl
    | _ => exact .ok rfl
termination_by e => sizeOf e
decreasing_by
  have := List.sizeOf_lt_of_mem m
  obtain ⟨_, _⟩ := e
  simp only [Prod.mk.sizeOf_spec, Edits.inside.sizeOf_spec] at *
  omega

theorem every_shows {w t : Tree} (h : Opens hash w t) {ask : Asked} (steady : Steady hash ask) : ∀ (edits : List (List ByteArray × Edits)), Shows Eq (w.every hash ask edits) (t.every hash ask edits)
  | [] => .ok rfl
  | (path, e) :: rest => by
    refine both_shows (both_shows ?_ (everyPlace_shows _ (.some h) steady)) (every_shows h steady rest)
    cases seen : w.isStub with
    | true => cases w <;> first | (cases seen; done) | trivial
    | false =>
      have same := steady [] h seen
      have clear : t.isStub = false := by cases h <;> first | rfl | cases seen
      unfold rootAsked
      cases w <;> cases t <;> first | (cases seen; done) | (cases clear; done) | (rw [same]; exact .ok rfl) | exact .ok same

/-! ## The verdict -/

/-- Two judges with two witnesses never differ on whether the keys cover the edit. -/
theorem one_cover {root : Digest32} {a b : ByteArray} {la lb : WitnessLimits} {v w : Tree} {edits : List (List ByteArray × Edits)} {keys : Option Secrets} {x y : Bool}
    (first : openWitness root a la = .ok v) (second : openWitness root b lb = .ok w) (apart : NoCollision (v.inputs ++ w.inputs))
    (one : v.covered blake edits keys = .ok x) (other : w.covered blake edits keys = .ok y) : x = y := by
  obtain ⟨gv, rv⟩ := opened_ok first
  obtain ⟨gw, rw_⟩ := opened_ok second
  obtain ⟨u, hv, hw⟩ := merge_good gv gw (rv.trans rw_.symm) (apart.nodes gv gw)
  have a := every_shows hv (covers_steady keys) edits
  have b := every_shows hw (covers_steady keys) edits
  rw [show v.every blake _ edits = _ from one] at a
  rw [show w.every blake _ edits = _ from other] at b
  obtain ⟨_, e, rfl⟩ := a
  obtain ⟨_, e', rfl⟩ := b
  exact Except.ok.inj (e.symm.trans e')

/-- What `private_verdict` says of what the step gave. The places of a state may stand under any secrets (`s`), as those do
    that were written under one key after another. `all`: what its readers have for each place. -/
def Verdict (t : Tree) (s : AllSecrets) (edits : List (List ByteArray × Edits)) (keys : Secrets) : Read Tree → Prop
  | .ok w' => ∃ t', t.edited blake edits none = .ok t' ∧ ∀ all, (t.veiled blake s).Right blake edits keys all →
      ∃ u, (t.veiled blake s).edited blake edits (some fun way => some (all way)) = .ok u ∧ u.strip = t' ∧ u.digest blake = w'.digest blake
  | .error (.missing _) => True
  | .error e => t.edited blake edits none = .error e

/-- **What a judge finds with the keys of the edit alone**, if they cover it. A refusal is the refusal of the public edit,
    for the same reason, whoever made the keys. A root says that the public edit goes through. If the keys are the readers'
    where the edit goes, the root is that of the state the readers come to themselves, which holds what the public edit makes. -/
theorem private_verdict {root : Digest32} {b : ByteArray} {limits : WitnessLimits} {w t : Tree} {edits : List (List ByteArray × Edits)} {s : AllSecrets} {keys : Secrets}
    (opened : openWitness root b limits = .ok w) (state : Whole false t) (rooted : (t.veiled blake s).digest blake = root) (apart : NoCollision (w.inputs ++ (t.veiled blake s).inputs))
    (covered : w.covered blake edits (some keys) = .ok true) : Verdict t s edits keys (w.edited blake edits (some keys)) := by
  have ht := veiled_whole blake_size state s
  obtain ⟨gw, rw_⟩ := opened_ok opened
  obtain ⟨u, hw, hu⟩ := merge_good gw ht.good (rw_.trans rooted.symm) (apart.nodes gw ht.good)
  cases hu.of_whole ht.2
  have covered : (t.veiled blake s).covered blake edits (some keys) = .ok true := by
    have := every_shows hw (covers_steady (some keys)) edits
    rw [show w.every blake _ edits = _ from covered] at this
    obtain ⟨_, e, rfl⟩ := this
    exact e
  have all := covered_edit blake_size ht covered
  rw [((veil_all blake_size t).place s state).2] at all
  cases x : w.edited blake edits (some keys) with
  | ok w' =>
    obtain ⟨u, hu, same⟩ := edit_sound opened ht.good ht.2 rooted apart x
    rw [hu] at all
    exact ⟨_, all, fun _ right => ⟨u, (covering_keys right covered).symm.trans hu, rfl, same⟩⟩
  | error e =>
    cases e with
    | missing => trivial
    | _ =>
      have := refusal_sound opened ht.good ht.2 rooted apart x (fun _ h => by cases h)
      rw [this] at all
      exact all

end ChronologLedger.StateTree

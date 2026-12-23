import ChronologLedger.StateTreeKeeps

/-!
# One content, one root

Two whole states that say the same everywhere are the same tree, so they have one root, in whatever order
they came about. And edits made together come out the same in whatever order they are written.
-/

namespace ChronologLedger.StateTree

variable {hash : Hash} {hid : Bool}

/-! ## Maps -/

theorem join_get {l r t : Tree} {turns : List Bool} (hl : Part hid l (turns ++ [false])) (hr : Part hid r (turns ++ [true])) (h : join l r = .ok t) {p : Digest32} (_on : agrees p turns) :
    mapGet p turns.length t = if turn p turns.length then mapGet p (turns.length + 1) r else mapGet p (turns.length + 1) l := by
  have other : ∀ {q v b}, Part hid (.leaf q v) (turns ++ [b]) → turn p turns.length ≠ b → q ≠ p := fun h no e => by
    subst e
    exact no (agrees_snoc.mp h.of_leaf.2.2.1).2
  rcases hl.cases with rfl | ⟨q, v, rfl⟩ | ⟨a, b, rfl⟩ <;> rcases hr.cases with rfl | ⟨q', w, rfl⟩ | ⟨c, d, rfl⟩ <;> cases h <;> try rfl
  · simp [mapGet]
  · by_cases way : turn p turns.length = true
    · simp [mapGet, way]
    · simp [mapGet, way, other hr way]
  · by_cases way : turn p turns.length = false
    · simp [mapGet, way]
    · have : turn p turns.length = true := by simpa using way
      simp [mapGet, this, other hl way]

/-- The entry at `p`, among some. -/
def lookup {α : Type} (p : Digest32) : List (Digest32 × α) → Option α
  | [] => none
  | (q, x) :: xs => if q = p then some x else lookup p xs

theorem lookup_none {α : Type} {p : Digest32} {xs : List (Digest32 × α)} : lookup p xs = none ↔ p ∉ xs.map Prod.fst := by
  induction xs with
  | nil => simp [lookup]
  | cons x xs ih =>
    obtain ⟨q, x⟩ := x
    by_cases e : q = p
    · simp [lookup, e]
    · have : p ≠ q := fun h => e h.symm
      simp [lookup, e, ih, this]

theorem lookup_filter {α : Type} {p : Digest32} (keep : Digest32 → Bool) (yes : keep p = true) (xs : List (Digest32 × α)) :
    lookup p (xs.filter fun e => keep e.1) = lookup p xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨q, x⟩ := x
    by_cases e : q = p
    · subst e; simp [yes, lookup]
    · cases k : keep q <;> simp [k, lookup, e, ih]

theorem mapOf_get (room : Nat) : ∀ {turns : List Bool} {xs : List (Digest32 × Tree)} {t : Tree}, turns.length + room = 256 → (∀ e ∈ xs, Entry hid turns e) →
    mapOf room turns.length xs = .ok t → ∀ {p : Digest32}, agrees p turns → mapGet p turns.length t = .ok (lookup p xs) := by
  have few : ∀ {room : Nat} {turns : List Bool} {xs : List (Digest32 × Tree)} {t : Tree}, xs.length < 2 → mapOf room turns.length xs = .ok t →
      ∀ {p : Digest32}, mapGet p turns.length t = .ok (lookup p xs) := by
    intro room turns xs t lt h p
    match xs, lt with
    | [], _ => cases room <;> cases h <;> rfl
    | [(q, v)], _ =>
      cases room <;> cases h <;> by_cases e : q = p <;> simp [mapGet, lookup, e]
  induction room with
  | zero =>
    intro turns xs t _ _ h p _
    refine few ?_ h
    match xs, h with
    | [], _ | [_], _ => simp
    | _ :: _ :: _, h => cases h
  | succ room ih =>
    intro turns xs t size all h p on
    match xs, h with
    | [], h | [_], h => exact few (by simp) h
    | x :: y :: rest, h =>
      simp only [mapOf] at h
      generalize x :: y :: rest = xs at h all
      obtain ⟨l, el, h⟩ := bind_eq h
      obtain ⟨r, er, h⟩ := bind_eq h
      have side : ∀ (b : Bool), (turns ++ [b]).length = turns.length + 1 := by simp
      have el' : mapOf room (turns ++ [false]).length (xs.filter fun e => !turn e.1 turns.length) = .ok l := by rw [side]; exact el
      have er' : mapOf room (turns ++ [true]).length (xs.filter fun e => turn e.1 turns.length) = .ok r := by rw [side]; exact er
      have al : ∀ e ∈ xs.filter fun e => !turn e.1 turns.length, Entry hid (turns ++ [false]) e := fun e he => by
        obtain ⟨he, ht⟩ := List.mem_filter.mp he
        obtain ⟨a, b, c⟩ := all e he
        exact ⟨a, agrees_snoc.mpr ⟨b, by simpa using ht⟩, c⟩
      have ar : ∀ e ∈ xs.filter fun e => turn e.1 turns.length, Entry hid (turns ++ [true]) e := fun e he => by
        obtain ⟨he, ht⟩ := List.mem_filter.mp he
        obtain ⟨a, b, c⟩ := all e he
        exact ⟨a, agrees_snoc.mpr ⟨b, by simpa using ht⟩, c⟩
      rw [join_get (mapOf_keeps room (by simp; omega) al el').1 (mapOf_keeps room (by simp; omega) ar er').1 h on]
      cases way : turn p turns.length with
      | true =>
        simp only [↓reduceIte]
        rw [← side true, ih (by simp; omega) ar er' (agrees_snoc.mpr ⟨on, way⟩), lookup_filter (fun q => turn q turns.length) way]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← side false, ih (by simp; omega) al el' (agrees_snoc.mpr ⟨on, way⟩), lookup_filter (fun q => !turn q turns.length) (by simp [way])]

theorem lookup_setOnes {p : Digest32} {cs : List Change} (once : (cs.map Prod.fst).Nodup) : lookup p (setOnes cs) = (lookup p cs).join := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨q, x⟩ := c
    obtain ⟨no, once⟩ := List.nodup_cons.mp once
    have ih := ih once
    cases x with
    | some v =>
      show lookup p ((q, v) :: setOnes cs) = _
      by_cases e : q = p <;> simp [lookup, e, ih]
    | none =>
      show lookup p (setOnes cs) = _
      by_cases e : q = p
      · subst e
        rw [ih, lookup_none.mpr no]
        simp [lookup]
      · simp [lookup, e, ih]

/-- **A changed map** has the new entries, and else the old ones. -/
theorem mapWith_get {t : Tree} : ∀ {turns : List Bool} {cs : List Change} {t' : Tree}, Part hid t turns → turns.length ≤ 256 → (∀ c ∈ cs, ChangeOk hid turns c) → (cs.map Prod.fst).Nodup →
    mapWith turns.length t cs = .ok t' → ∀ {p : Digest32}, agrees p turns →
    mapGet p turns.length t' = match lookup p cs with | some x => .ok x | none => mapGet p turns.length t := by
  have none_ : ∀ {t : Tree} {d : Nat} {t' : Tree}, mapWith d t [] = .ok t' → t' = t := by
    intro t d t' h
    have : mapWith d t [] = .ok t := by cases t <;> rfl
    exact Except.ok.inj (h.symm.trans this)
  induction t with
  | empty =>
    intro turns cs t' part few all once h p on
    cases cs with
    | nil => rw [none_ h]; rfl
    | cons c cs =>
      simp only [mapWith] at h
      rw [mapOf_get _ (by omega) (setOnes_ok all) h on, lookup_setOnes once]
      cases lookup p (c :: cs) <;> rfl
  | leaf q v =>
    intro turns cs t' part few all once h p on
    cases cs with
    | nil => rw [none_ h]; rfl
    | cons c cs =>
      simp only [mapWith] at h
      generalize c :: cs = cs at h all once
      have absent : q ∉ cs.map Prod.fst → lookup q cs = none := lookup_none.mpr
      have present : q ∈ cs.map Prod.fst → lookup q cs ≠ none := fun yes e => lookup_none.mp e yes
      split at h
      · rename_i yes
        rw [mapOf_get _ (by omega) (setOnes_ok all) h on, lookup_setOnes once]
        cases e : lookup p cs with
        | some => rfl
        | none =>
          have : q ≠ p := fun same => present yes (same ▸ e)
          simp [mapGet, this]
      · rename_i no
        obtain ⟨a, _, b, c⟩ := part.of_leaf
        rw [mapOf_get _ (by omega) (fun e he => by
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨a, b, c⟩
          · exact setOnes_ok all e he) h on]
        by_cases same : q = p
        · subst same
          rw [absent no]
          simp [lookup, mapGet]
        · have : lookup p ((q, v) :: setOnes cs) = lookup p (setOnes cs) := by simp [lookup, same]
          rw [this, lookup_setOnes once]
          cases lookup p cs <;> simp [mapGet, same]
  | inner l r hl hr =>
    intro turns cs t' part few all once h p on
    cases cs with
    | nil => rw [none_ h]; rfl
    | cons c cs =>
      simp only [mapWith] at h
      generalize c :: cs = cs at h all once
      obtain ⟨few', pl, pr⟩ := part.of_inner
      obtain ⟨l', el, h⟩ := bind_eq h
      obtain ⟨r', er, h⟩ := bind_eq h
      have side : ∀ (b : Bool), (turns ++ [b]).length = turns.length + 1 := by simp
      have el' : mapWith (turns ++ [false]).length l (cs.filter fun c => !turn c.1 turns.length) = .ok l' := by rw [side]; exact el
      have er' : mapWith (turns ++ [true]).length r (cs.filter fun c => turn c.1 turns.length) = .ok r' := by rw [side]; exact er
      have al : ∀ e ∈ cs.filter fun e => !turn e.1 turns.length, ChangeOk hid (turns ++ [false]) e := fun e he => by
        obtain ⟨he, ht⟩ := List.mem_filter.mp he
        obtain ⟨a, b, c⟩ := all e he
        exact ⟨a, agrees_snoc.mpr ⟨b, by simpa using ht⟩, c⟩
      have ar : ∀ e ∈ cs.filter fun e => turn e.1 turns.length, ChangeOk hid (turns ++ [true]) e := fun e he => by
        obtain ⟨he, ht⟩ := List.mem_filter.mp he
        obtain ⟨a, b, c⟩ := all e he
        exact ⟨a, agrees_snoc.mpr ⟨b, by simpa using ht⟩, c⟩
      rw [join_get (mapWith_keeps pl (by simp; omega) al el').1 (mapWith_keeps pr (by simp; omega) ar er').1 h on]
      have onceOf : ∀ f : Change → Bool, ((cs.filter f).map Prod.fst).Nodup := fun f => (List.filter_sublist.map Prod.fst).nodup once
      cases way : turn p turns.length with
      | true =>
        simp only [↓reduceIte, mapGet, way]
        rw [← side true, hr pr (by simp; omega) ar (onceOf _) er' (agrees_snoc.mpr ⟨on, way⟩), lookup_filter (fun q => turn q turns.length) way]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, mapGet, way]
        rw [← side false, hl pl (by simp; omega) al (onceOf _) el' (agrees_snoc.mpr ⟨on, way⟩), lookup_filter (fun q => !turn q turns.length) (by simp [way])]
  | stub => intro _ _ _ part; cases part.2
  | _ => intro _ _ _ part; have := part.1 rfl; simp [Tree.fits, Place.open_, Place.takesBlind] at this

theorem places_some {t : Tree} : ∀ {turns : List Bool}, Part hid t turns → t.isEmpty = false → 0 < t.places.length ∧ (t.isInner = true → 2 ≤ t.places.length) := by
  induction t with
  | leaf => intro _ _ _; exact ⟨by simp [Tree.places], fun h => by cases h⟩
  | inner l r hl hr =>
    intro turns part _
    obtain ⟨_, pl, pr⟩ := part.of_inner
    obtain ⟨_, _, e, _, _, _, cl, cr⟩ := inner_fits (part.1 rfl)
    have : 2 ≤ (Tree.inner l r).places.length := by
      simp only [Tree.places, List.length_append]
      cases el : l.isEmpty with
      | true =>
        have := cl el
        have := (hr pr (by cases r <;> simp_all [Tree.isInner, Tree.isEmpty])).2 this
        omega
      | false => cases er : r.isEmpty with
        | true =>
          have := (hl pl el).2 (cr er)
          omega
        | false =>
          have := (hl pl el).1
          have := (hr pr er).1
          omega
    exact ⟨by omega, fun _ => this⟩
  | empty => intro _ _ h; cases h
  | stub => intro _ part; cases part.2
  | _ => intro _ part; have := part.1 rfl; simp [Tree.fits, Place.open_, Place.takesBlind] at this

/-- Two parts of a map with the same entries are the same. -/
theorem map_ext {a : Tree} : ∀ {b : Tree} {turns : List Bool}, Part hid a turns → Part hid b turns → (∀ p, agrees p turns → mapGet p turns.length a = mapGet p turns.length b) → a = b := by
  -- What has other places is no such part
  have places : ∀ {a b : Tree} {turns : List Bool}, Part hid a turns → Part hid b turns → (∀ p, agrees p turns → mapGet p turns.length a = mapGet p turns.length b) →
      ∀ p ∈ b.places, p ∈ a.places := by
    intro a b turns pa pb same p m
    have on := pb.places.1 p m
    cases e : mapGet p turns.length b with
    | ok x =>
      have hb := mapGet_has p pb on e
      have ha := mapGet_has p pa on ((same p on).trans e)
      rw [hb] at ha
      exact decide_eq_true_eq.mp (ha.symm.trans (decide_eq_true m))
    | error e' =>
      have clear := mapGet_clear p turns.length pb.1
      rw [e] at clear
      cases e' with
      | missing d => exact absurd e ((whole_mapGet p pb.2 _).1 d)
      | _ => exact clear.elim
  have count : ∀ {a b : Tree} {turns : List Bool}, Part hid a turns → Part hid b turns → (∀ p, agrees p turns → mapGet p turns.length a = mapGet p turns.length b) →
      a.places.length = b.places.length := fun pa pb same =>
    Nat.le_antisymm (pa.places.2.1.length_le_of_subset (places pb pa fun p h => (same p h).symm)) (pb.places.2.1.length_le_of_subset (places pa pb same))
  have zero : ∀ {b : Tree} {turns : List Bool}, Part hid b turns → b.places.length = 0 → b = .empty := fun pb h => by
    refine isEmpty_true ?_
    refine Bool.eq_true_of_ne_false fun e => ?_
    have := (places_some pb e).1
    omega
  induction a with
  | empty => intro b turns pa pb same; exact (zero pb (count pa pb same).symm).symm
  | leaf p v =>
    intro b turns pa pb same
    have n := count pa pb same
    rcases pb.cases with rfl | ⟨q, w, rfl⟩ | ⟨l, r, rfl⟩
    · cases n
    · have := same p pa.of_leaf.2.2.1
      by_cases e : q = p <;> simp [mapGet, e] at this
      rw [e, this]
    · have := (places_some pb rfl).2 rfl
      rw [← n] at this
      simp [Tree.places] at this
  | inner l r hl hr =>
    intro b turns pa pb same
    have n := count pa pb same
    have two := (places_some pa rfl).2 rfl
    rcases pb.cases with rfl | ⟨q, w, rfl⟩ | ⟨l', r', rfl⟩
    · rw [n] at two; simp [Tree.places] at two
    · rw [n] at two; simp [Tree.places] at two
    · obtain ⟨_, pl, pr⟩ := pa.of_inner
      obtain ⟨_, pl', pr'⟩ := pb.of_inner
      have side : ∀ (b : Bool), (turns ++ [b]).length = turns.length + 1 := by simp
      rw [hl pl pl' fun p on => ?_, hr pr pr' fun p on => ?_]
      · obtain ⟨on, way⟩ := agrees_snoc.mp on
        have := same p on
        simpa [mapGet, way] using this
      · obtain ⟨on, way⟩ := agrees_snoc.mp on
        have := same p on
        simpa [mapGet, way] using this
  | stub => intro _ _ part; cases part.2
  | _ => intro _ _ part; have := part.1 rfl; simp [Tree.fits, Place.open_, Place.takesBlind] at this

/-- **A map comes out the same whether it is changed or made anew.** `es'` are the entries `es` after the changes `cs`. -/
theorem map_rebuilt {es es' : List (Digest32 × Tree)} {cs : List Change} {root changed made : Tree} (all : ∀ e ∈ es, Entry hid [] e) (all' : ∀ e ∈ es', Entry hid [] e)
    (ok : ∀ c ∈ cs, ChangeOk hid [] c) (once : (cs.map Prod.fst).Nodup) (was : mapOf 256 0 es = .ok root) (change : mapWith 0 root cs = .ok changed)
    (make : mapOf 256 0 es' = .ok made) (after : ∀ p, lookup p es' = match lookup p cs with | some x => x | none => lookup p es) : changed = made := by
  have part := (mapOf_keeps 256 (turns := []) rfl all was).1
  refine map_ext (turns := []) (mapWith_keeps (turns := []) part (by simp) ok change).1 (mapOf_keeps 256 (turns := []) rfl all' make).1 fun p on => ?_
  rw [mapWith_get (turns := []) part (by simp) ok once change on, mapOf_get 256 (turns := []) rfl all' make on, after p, mapOf_get 256 (turns := []) rfl all was on]
  cases lookup p cs <;> rfl

/-- **The order of the entries does not matter.** -/
theorem map_any_order {es es' : List (Digest32 × Tree)} {a b : Tree} (all : ∀ e ∈ es, Entry hid [] e) (all' : ∀ e ∈ es', Entry hid [] e)
    (one : mapOf 256 0 es = .ok a) (other : mapOf 256 0 es' = .ok b) (same : ∀ p, lookup p es = lookup p es') : a = b :=
  map_ext (turns := []) (mapOf_keeps 256 (turns := []) rfl all one).1 (mapOf_keeps 256 (turns := []) rfl all' other).1 fun p on => by
    rw [mapOf_get 256 (turns := []) rfl all one on, mapOf_get 256 (turns := []) rfl all' other on, same p]

/-! ## States -/

/-- A step down: to the entry at a place, or to an item or piece. -/
inductive Way where
  | entry (place : Digest32)
  | item (index : Nat)

/-- What stands at a place, without what is inside it; in a private state with the salt over it. -/
inductive Shown where
  | nothing
  | value (bytes : ByteArray)
  | piece (bytes : ByteArray)
  | record (bytes : ByteArray)
  | container (kind : Kind) (count : Nat)
  | hidden (salt : Digest32) (below : Shown)

def Tree.face : Tree → Shown
  | .value b => .value b
  | .piece b => .piece b
  | .record b => .record b
  | .top k n _ => .container k n
  | .blind s t => .hidden s t.face
  | _ => .nothing

def Tree.under : Tree → Way → Option Tree
  | .blind _ t, way => t.under way
  | .top .map _ root, .entry p => (mapGet p 0 root).toOption.join
  | .top .list n root, .item i => if i < n then (listGet (depth n) root i).toOption else none
  | .top .text n root, .item i | .top .bytes n root, .item i => if i < piecesOf n then (listGet (depth (piecesOf n)) root i).toOption else none
  | _, _ => none

/-- What a state says at a place. All of these together are its content. -/
def Tree.look : Tree → List Way → Shown
  | t, [] => t.face
  | t, way :: ways => match t.under way with
    | none => .nothing
    | some next => next.look ways

/-- What an entry or item says, if there is one. -/
def lookIn : Option Tree → List Way → Shown
  | none, _ => .nothing
  | some t, ways => t.look ways

theorem look_step (t : Tree) (way : Way) (ways : List Way) : t.look (way :: ways) = lookIn (t.under way) ways := by
  simp only [Tree.look]
  cases t.under way <;> rfl

/-- Where something may stand: at a place, under a blind, or as a piece. -/
inductive Stands : Place → Prop where
  | item (items : Items) : Stands (.list items 0 1)
  | under : Stands .under

theorem stands_face {place : Place} {t : Tree} (at_ : Stands place) (fits : t.fits place = true) (whole : t.whole = true) : t.face ≠ .nothing := by
  cases t <;> first | simp [Tree.face]; done | (cases at_ <;> simp [Tree.fits] at fits; done) | cases whole

theorem mapGet_size (p : Digest32) {t v : Tree} (d : Nat) (h : mapGet p d t = .ok (some v)) : sizeOf v < sizeOf t := by
  induction t generalizing d with
  | leaf q w =>
    simp only [mapGet, Except.ok.injEq] at h
    split at h <;> cases h
    simp only [Tree.leaf.sizeOf_spec]; omega
  | inner l r hl hr =>
    simp only [mapGet] at h
    simp only [Tree.inner.sizeOf_spec]
    split at h
    · have := hr _ h; omega
    · have := hl _ h; omega
  | _ => cases h

theorem listOf_get (level : Nat) : ∀ {xs : List Tree} {i : Nat} (h : i < xs.length), xs.length ≤ 2 ^ level → listGet level (listOf level xs) i = .ok xs[i] := by
  induction level with
  | zero =>
    intro xs i h most
    match xs, h, most with
    | [x], h, _ => cases i with
      | zero => rfl
      | succ => simp at h
    | _ :: _ :: _, _, m => simp at m
  | succ level ih =>
    intro xs i h most
    have two := two_pow level
    rw [listOf_succ _ (by rintro rfl; simp at h)]
    simp only [listGet]
    split
    · rw [ih (by rw [List.length_take]; omega) (by rw [List.length_take]; omega), List.getElem_take]
    · rw [ih (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega), List.getElem_drop]
      congr 2; omega

theorem listOf_size (level : Nat) : ∀ {xs : List Tree} {i : Nat} (h : i < xs.length), xs.length ≤ 2 ^ level → sizeOf xs[i] ≤ sizeOf (listOf level xs) := by
  induction level with
  | zero =>
    intro xs i h most
    match xs, h, most with
    | [x], h, _ => cases i with
      | zero => exact Nat.le_refl _
      | succ => simp at h
    | _ :: _ :: _, _, m => simp at m
  | succ level ih =>
    intro xs i h most
    have two := two_pow level
    rw [listOf_succ _ (by rintro rfl; simp at h)]
    simp only [Tree.pair.sizeOf_spec]
    by_cases left : i < 2 ^ level
    · have := ih (xs := xs.take (2 ^ level)) (i := i) (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
      rw [List.getElem_take] at this
      omega
    · have := ih (xs := xs.drop (2 ^ level)) (i := i - 2 ^ level) (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
      rw [List.getElem_drop] at this
      have e : xs[2 ^ level + (i - 2 ^ level)]'(by omega) = xs[i] := by congr 1; omega
      rw [e] at this
      omega

/-- A map read below a state always answers. -/
theorem part_reads {t : Tree} {turns : List Bool} (part : Part hid t turns) (p : Digest32) (d : Nat) : ∃ x, mapGet p d t = .ok x ∧ ∀ v, x = some v → Whole hid v := by
  have clear := mapGet_clear p d part.1
  cases e : mapGet p d t with
  | ok x => rw [e] at clear; exact ⟨x, rfl, fun v h => ⟨clear v h, (whole_mapGet p part.2 d).2 v (h ▸ e)⟩⟩
  | error f =>
    rw [e] at clear
    cases f with
    | missing m => exact absurd e ((whole_mapGet p part.2 d).1 m)
    | _ => exact clear.elim

/-- **One content, one state.** What says the same everywhere is the same, however it was made. -/
theorem same_content {place : Place} {a b : Tree} (at_ : Stands place) (fa : a.fits place = true) (wa : a.whole = true) (fb : b.fits place = true) (wb : b.whole = true)
    (same : ∀ ways, a.look ways = b.look ways) : a = b := by
  have face := same []
  have down : ∀ way {u v : Option Tree}, a.under way = u → b.under way = v → ∀ ways, lookIn u ways = lookIn v ways := by
    intro way u v hu hv ways
    rw [← hu, ← hv, ← look_step, ← look_step]
    exact same _
  -- Two lists of the same items
  have lists : ∀ {q : Items} {n : Nat} {ra rb : Tree}, ra.fits (.list q (depth n) n) = true → rb.fits (.list q (depth n) n) = true → ra.whole = true → rb.whole = true →
      sizeOf ra < sizeOf a → (∀ i, i < n → a.under (.item i) = (listGet (depth n) ra i).toOption ∧ b.under (.item i) = (listGet (depth n) rb i).toOption) → ra = rb := by
    intro q n ra rb fa fb wa wb small go
    obtain ⟨xs, lx, rfl, ax⟩ := fits_listOf _ fa wa (depth_enough n)
    obtain ⟨ys, ly, rfl, ay⟩ := fits_listOf _ fb wb (depth_enough n)
    have : xs = ys := List.ext_getElem (by omega) fun i hx hy => by
      obtain ⟨ga, gb⟩ := go i (by omega)
      rw [listOf_get _ hx (by rw [lx]; exact depth_enough n)] at ga
      rw [listOf_get _ hy (by rw [ly]; exact depth_enough n)] at gb
      have := listOf_size (depth n) hx (by rw [lx]; exact depth_enough n)
      have ix := ax _ (List.getElem_mem hx)
      have iy := ay _ (List.getElem_mem hy)
      exact same_content (.item q) ix.1 ix.2 iy.1 iy.2 (down (.item i) ga gb)
    rw [this]
  cases ha : a with
  | value | piece | record =>
    subst ha
    cases hb : b <;> subst hb <;> simp only [Tree.look, Tree.face, reduceCtorEq, Shown.value.injEq, Shown.piece.injEq, Shown.record.injEq] at face
    all_goals simp [face]
  | blind s t =>
    cases hb : b with
    | blind s' t' =>
      rw [ha, hb] at face
      simp only [Tree.look, Tree.face, Shown.hidden.injEq] at face
      obtain ⟨rfl, face⟩ := face
      rw [ha] at fa wa
      rw [hb] at fb wb
      simp only [Tree.fits, Bool.and_eq_true] at fa fb
      have small : sizeOf t < sizeOf a := by rw [ha]; simp only [Tree.blind.sizeOf_spec]; omega
      rw [same_content .under fa.2 wa fb.2 wb fun ways => by
        cases ways with
        | nil => exact face
        | cons way ways =>
          have := down way rfl rfl ways
          rw [ha, hb] at this
          rw [look_step, look_step]
          exact this]
    | _ => rw [ha, hb] at face; simp [Tree.look, Tree.face] at face
  | top k n ra =>
    cases hb : b with
    | top k' n' rb =>
      rw [ha, hb] at face
      simp only [Tree.look, Tree.face, Shown.container.injEq] at face
      obtain ⟨rfl, rfl⟩ := face
      rw [ha] at fa wa
      rw [hb] at fb wb
      have small : sizeOf ra < sizeOf a := by rw [ha]; simp only [Tree.top.sizeOf_spec]; omega
      congr 1
      cases o : place.open_ with
      | none => simp [Tree.fits, o] at fa
      | some hid =>
      cases k <;> simp only [Tree.fits, o, Bool.and_eq_true] at fa fb
      case map =>
        have pa : Part hid ra [] := ⟨fun _ => fa.2.1, wa⟩
        have pb : Part hid rb [] := ⟨fun _ => fb.2.1, wb⟩
        refine map_ext pa pb fun q _ => ?_
        obtain ⟨x, hx, ix⟩ := part_reads pa q 0
        obtain ⟨y, hy, iy⟩ := part_reads pb q 0
        have go := down (.entry q) (u := x) (v := y) (by rw [ha]; simp only [Tree.under, hx]; rfl) (by rw [hb]; simp only [Tree.under, hy]; rfl)
        rw [List.length_nil, hx, hy]
        have item : ∀ {t : Tree}, Whole hid t → t.fits (.list (.places hid) 0 1) = true := fun h => (good_item h.1 h.2).1
        cases x with
        | none => cases y with
          | none => rfl
          | some v => exact absurd (go []).symm (stands_face (.item _) (item (iy v rfl)) (iy v rfl).2)
        | some u => cases y with
          | none => exact absurd (go []) (stands_face (.item _) (item (ix u rfl)) (ix u rfl).2)
          | some v =>
            have := mapGet_size q 0 hx
            rw [same_content (.item _) (item (ix u rfl)) (ix u rfl).2 (item (iy v rfl)) (iy v rfl).2 go]
      case list => exact lists fa.2 fb.2 wa wb small fun i lt => by rw [ha, hb]; simp only [Tree.under, lt, ↓reduceIte, and_self]
      case text => exact lists (n := piecesOf n) fa.2.2 fb.2.2 wa wb small fun i lt => by rw [ha, hb]; simp only [Tree.under, lt, ↓reduceIte, and_self]
      case bytes => exact lists (n := piecesOf n) fa.2.2 fb.2.2 wa wb small fun i lt => by rw [ha, hb]; simp only [Tree.under, lt, ↓reduceIte, and_self]
    | _ => rw [ha, hb] at face; simp [Tree.look, Tree.face] at face
  | _ => subst ha; exact absurd rfl (stands_face at_ fa wa)
termination_by sizeOf a
decreasing_by all_goals omega

/-! ## Edits made together -/

theorem pathKey_inj {a b : List ByteArray} (h : pathKey a = pathKey b) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => cases h
  | cons x a ih => cases b with
    | nil => cases h
    | cons y b =>
      obtain ⟨e, t⟩ := List.cons.inj h
      rw [ih t, ByteArray.ext (Array.toList_inj.mp e)]

/-- **The order edits are written in does not matter**, neither for the state after them nor for why they are
    refused. Two edits at one path are refused in any order. -/
theorem edits_any_order {t : Tree} {edits edits' : List (List ByteArray × Edits)} {s : Option Secrets} (same : edits.Perm edits') (once : (edits.map Prod.fst).Nodup) :
    t.edited hash edits s = t.edited hash edits' s := by
  have total : ∀ a b : List ByteArray × Edits, (pathLE a.1 b.1 || pathLE b.1 a.1) = true := fun a b => by
    simp only [pathLE, Bool.or_eq_true, decide_eq_true_eq]; exact List.le_total _ _
  have trans : ∀ a b c : List ByteArray × Edits, pathLE a.1 b.1 = true → pathLE b.1 c.1 = true → pathLE a.1 c.1 = true := fun a b c => by
    simp only [pathLE, decide_eq_true_eq]; exact List.le_trans
  have sorted : (edits.mergeSort fun a b => pathLE a.1 b.1) = edits'.mergeSort fun a b => pathLE a.1 b.1 := by
    refine List.Perm.eq_of_pairwise (le := fun a b => pathLE a.1 b.1 = true) (fun a b ma mb h k => ?_) (List.pairwise_mergeSort trans total _) (List.pairwise_mergeSort trans total _)
      ((List.mergeSort_perm _ _).trans (same.trans (List.mergeSort_perm _ _).symm))
    have path : a.1 = b.1 := pathKey_inj (List.le_antisymm (of_decide_eq_true h) (of_decide_eq_true k))
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ((List.mergeSort_perm _ _).mem_iff.mp ma)
    obtain ⟨j, hj⟩ := List.getElem?_of_mem (same.mem_iff.mpr ((List.mergeSort_perm _ _).mem_iff.mp mb))
    have := once.eq_of_getElem?_eq (i := i) (j := j) (by simpa using (List.getElem?_eq_some_iff.mp hi).1) (by rw [List.getElem?_map, List.getElem?_map, hi, hj]; simp [path])
    subst this
    exact Option.some.inj (hi.symm.trans hj)
  unfold Tree.edited
  rw [sorted]

end ChronologLedger.StateTree

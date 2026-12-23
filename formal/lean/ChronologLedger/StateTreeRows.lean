import ChronologLedger.StateTreeSound

/-!
# Rows in a state tree

A ledger keeps its tables as maps of byte strings: a table by its name, a row by its key. Here is what a path to a
row says of the tables (`RowIs`, `row_sound`), whoever shows it.
-/

namespace ChronologLedger.StateTree

variable {hash : Hash}

/-- A byte string as a value: plain, or cut in pieces if it is long. -/
def bytesVal (b : ByteArray) : Val := if b.size ≤ pieceBytes then .plain (headBytes 2 b.size ++ b) else .long .bytes b

abbrev Tables := List (String × List (ByteArray × ByteArray))

def tableVal (rows : List (ByteArray × ByteArray)) : Val := .map (rows.map fun (k, v) => (bytesStep k, bytesVal v))
def tablesVal (tables : Tables) : Val := .map (tables.map fun (name, rows) => (textStep name, tableVal rows))
/-- The state tree of tables. -/
def tablesTree (tables : Tables) : Read Tree := treeOf blake (tablesVal tables) none

/-! ## What is built of a map -/

theorem entriesOf_lookup {kvs : List (ByteArray × Val)} {es : List (Digest32 × Tree)} (h : entriesOf hash kvs none = .ok es) (p : Digest32) :
    (∀ t, lookup p es = some t → ∃ k v, (k, v) ∈ kvs ∧ hash (.key k) = p ∧ treeOf hash v none = .ok t) ∧
    (lookup p es = none → ∀ k v, (k, v) ∈ kvs → hash (.key k) ≠ p) := by
  induction kvs generalizing es with
  | nil => simp only [entriesOf] at h; cases h; simp [lookup]
  | cons kv kvs ih =>
    obtain ⟨k, v⟩ := kv
    simp only [entriesOf] at h
    obtain ⟨t, ht, h⟩ := bind_eq h
    obtain ⟨rest, hr, h⟩ := bind_eq h
    cases h
    obtain ⟨yes, no⟩ := ih hr
    by_cases e : hash (.key k) = p
    · simp only [lookup, e, ↓reduceIte, reduceCtorEq, false_implies, and_true]
      rintro u ⟨⟩
      exact ⟨k, v, List.mem_cons_self, e, ht⟩
    · simp only [lookup, e, ↓reduceIte]
      refine ⟨fun u hu => ?_, fun none_ k' v' m => ?_⟩
      · obtain ⟨k', v', m, r⟩ := yes u hu
        exact ⟨k', v', List.mem_cons_of_mem _ m, r⟩
      · rcases List.mem_cons.mp m with e' | m
        · cases e'; exact e
        · exact no none_ k' v' m

theorem mapOf_once (room : Nat) : ∀ {depth : Nat} {xs : List (Digest32 × Tree)} {t : Tree}, mapOf room depth xs = .ok t → (xs.map Prod.fst).Nodup := by
  induction room with
  | zero =>
    intro depth xs t h
    match xs, h with
    | [], _ | [_], _ => simp
  | succ room ih =>
    intro depth xs t h
    match xs, h with
    | [], _ | [_], _ => simp
    | x :: y :: rest, h =>
      simp only [mapOf] at h
      generalize x :: y :: rest = xs at h
      obtain ⟨l, el, h⟩ := bind_eq h
      obtain ⟨r, er, _⟩ := bind_eq h
      refine (((split_perm (fun e : Digest32 × Tree => turn e.1 depth) xs).map Prod.fst).nodup_iff).mp ?_
      rw [List.map_append]
      refine List.nodup_append.mpr ⟨ih el, ih er, fun a ha b hb e => ?_⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      have hu := (List.mem_filter.mp hu).2
      have hv := (List.mem_filter.mp hv).2
      rw [e] at hu
      simp_all

theorem once_same {α β : Type} {f : α → β} {xs : List α} (once : (xs.map f).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (e : f a = f b) : a = b := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hb
  have := once.eq_of_getElem?_eq (i := i) (j := j) (by simpa using (List.getElem?_eq_some_iff.mp hi).1) (by rw [List.getElem?_map, List.getElem?_map, hi, hj]; simp [e])
  subst this
  exact Option.some.inj (hi.symm.trans hj)

theorem entriesOf_places {kvs : List (ByteArray × Val)} : ∀ {es : List (Digest32 × Tree)}, entriesOf hash kvs none = .ok es → es.map Prod.fst = kvs.map fun e => hash (.key e.1) := by
  induction kvs with
  | nil => intro es h; cases h; rfl
  | cons kv kvs ih =>
    intro es h
    simp only [entriesOf] at h
    obtain ⟨t, _, h⟩ := bind_eq h
    obtain ⟨rest, hr, h⟩ := bind_eq h
    cases h
    simp [ih hr]

/-- A step into a map that was built of a value. -/
theorem member_built (wide : ∀ b, (hash b).size = 32) {kvs : List (ByteArray × Val)} {t : Tree} (h : treeOf hash (.map kvs) none = .ok t) (step : ByteArray) :
    ∃ x, t.member hash step = .ok x ∧ (∀ u, x = some u → ∃ k v, (k, v) ∈ kvs ∧ hash (.key k) = hash (.key step) ∧ treeOf hash v none = .ok u) ∧
      (x = none → ∀ k v, (k, v) ∈ kvs → hash (.key k) ≠ hash (.key step)) ∧ (kvs.map fun e => hash (.key e.1)).Nodup := by
  simp only [treeOf] at h
  obtain ⟨es, he, h⟩ := bind_eq h
  obtain ⟨root, hr, h⟩ := bind_eq h
  unfold closeTop at h
  split at h <;> cases h
  have get := mapOf_get 256 (turns := []) rfl (entriesOf_keeps wide kvs he) hr (agrees_nil (hash (.key step)))
  exact ⟨_, get, (entriesOf_lookup he _).1, (entriesOf_lookup he _).2, entriesOf_places he ▸ mapOf_once _ hr⟩

/-! ## What is hashed for a part is hashed for the whole -/

theorem mapGet_blocks {p : Digest32} {t v : Tree} {d : Nat} (h : mapGet p d t = .ok (some v)) : ∀ x ∈ v.blocks hash, x ∈ t.blocks hash := by
  induction t generalizing d with
  | leaf q w =>
    simp only [mapGet, Except.ok.injEq] at h
    split at h <;> cases h
    exact fun x hx => List.mem_cons_of_mem _ hx
  | inner l r hl hr =>
    simp only [mapGet] at h
    split at h
    · exact fun x hx => List.mem_cons_of_mem _ (List.mem_append_right _ (hr h x hx))
    · exact fun x hx => List.mem_cons_of_mem _ (List.mem_append_left _ (hl h x hx))
  | _ => cases h

theorem listGet_blocks (level : Nat) : ∀ {t v : Tree} {i : Nat}, listGet level t i = .ok v → ∀ x ∈ v.blocks hash, x ∈ t.blocks hash := by
  induction level with
  | zero => intro t v i h; cases h; exact fun _ => id
  | succ level ih =>
    intro t v i h
    cases t with
    | pair l r =>
      simp only [listGet] at h
      split at h
      · exact fun x hx => List.mem_cons_of_mem _ (List.mem_append_left _ (ih h x hx))
      · exact fun x hx => List.mem_cons_of_mem _ (List.mem_append_right _ (ih h x hx))
    | _ => cases h

theorem member_blocks {t v : Tree} {step : ByteArray} (h : t.member hash step = .ok (some v)) : ∀ x ∈ v.blocks hash, x ∈ t.blocks hash := by
  cases t with
  | top k n s root => cases k with
    | map => exact fun x hx => List.mem_cons_of_mem _ (mapGet_blocks h x hx)
    | list =>
      simp only [Tree.member] at h
      split at h
      · split at h
        · obtain ⟨u, hu, e⟩ := map_eq h
          cases e
          exact fun x hx => List.mem_cons_of_mem _ (listGet_blocks _ hu x hx)
        · cases h
      · cases h
    | _ => cases h
  | _ => cases h

/-! ## A byte string can be told from its tree -/

theorem cut_back (n : Nat) : ∀ {a b : ByteArray}, a.size ≤ n * pieceBytes → b.size ≤ n * pieceBytes → cutPieces n a = cutPieces n b → a = b := by
  induction n with
  | zero =>
    intro a b ha hb _
    have : ∀ c : ByteArray, c.size ≤ 0 * pieceBytes → c = ByteArray.empty := fun c h => ByteArray.size_eq_zero_iff.mp (by omega)
    rw [this a ha, this b hb]
  | succ n ih =>
    intro a b ha hb h
    simp only [cutPieces, List.cons.injEq] at h
    have less : ∀ c : ByteArray, c.size ≤ (n + 1) * pieceBytes → (c.extract pieceBytes c.size).size ≤ n * pieceBytes := fun c hc => by
      rw [ByteArray.size_extract, Nat.min_self]
      rw [Nat.succ_mul] at hc
      omega
    have rest := ih (less a ha) (less b hb) h.2
    have whole : ∀ c : ByteArray, c.extract 0 pieceBytes ++ c.extract pieceBytes c.size = c := fun c => by
      by_cases big : pieceBytes ≤ c.size
      · rw [ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right big, ByteArray.extract_zero_size]
      · have : c.extract pieceBytes c.size = ByteArray.empty := ByteArray.size_eq_zero_iff.mp (by rw [ByteArray.size_extract]; omega)
        rw [this, ByteArray.append_empty]
        refine ByteArray.ext ?_
        rw [ByteArray.data_extract]
        exact Array.extract_eq_self_of_le (Nat.le_of_not_le big)
    rw [← whole a, ← whole b, h.1, rest]

theorem pieces_enough (n : Nat) : n ≤ piecesOf n * pieceBytes := by
  simp only [piecesOf, pieceBytes]
  omega

theorem bytesVal_inj {a b : ByteArray} {t : Tree} (ha : treeOf hash (bytesVal a) none = .ok t) (hb : treeOf hash (bytesVal b) none = .ok t) : a = b := by
  have long : ∀ {b : ByteArray} {t : Tree}, treeOf hash (.long .bytes b) none = .ok t →
      t = .top .bytes b.size noSalt (listOf (depth (piecesOf b.size)) ((cutPieces (piecesOf b.size) b).map fun b => .piece none b)) := by
    intro b t h
    simp only [treeOf, longTree] at h
    split at h
    · cases h
    unfold closeTop at h
    split at h <;> cases h
    simp only [Option.map_none, List.length_map, List.length_zipIdx, cutPieces_length, saltOf, Option.getD_none]
    congr 2
    have : ∀ (ps : List ByteArray) (n : Nat), (ps.zipIdx n).map (fun (x : ByteArray × Nat) => Tree.piece none x.1) = ps.map fun b => .piece none b := by
      intro ps
      induction ps with
      | nil => intro _; rfl
      | cons p ps ih => intro n; simp [List.zipIdx_cons, ih]
    exact this _ 0
  unfold bytesVal at ha hb
  split at ha <;> split at hb
  · simp only [treeOf] at ha hb
    cases ha
    have := Tree.value.inj (Except.ok.inj hb)
    exact (head_inj (m := 2) (m' := 2) (by omega) (by omega) (by simp only [pieceBytes] at *; omega) (by simp only [pieceBytes] at *; omega) this.2).2.2.symm
  · have := long hb
    simp only [treeOf] at ha
    cases ha; cases this
  · have := long ha
    simp only [treeOf] at hb
    cases hb; cases this
  · have same := (long ha).symm.trans (long hb)
    injection same with _ size _ root
    rw [size] at root
    have la : (cutPieces (piecesOf b.size) a).length = piecesOf b.size := cutPieces_length _ _
    have lb : (cutPieces (piecesOf b.size) b).length = piecesOf b.size := cutPieces_length _ _
    refine cut_back (piecesOf b.size) (by rw [size]; exact pieces_enough _) (pieces_enough _) (List.ext_getElem (by rw [la, lb]) fun i hx hy => ?_)
    have enough := depth_enough (piecesOf b.size)
    have ga := listOf_get (depth (piecesOf b.size)) (xs := (cutPieces (piecesOf b.size) a).map fun b => .piece none b) (i := i) (by simpa using hx) (by simpa [la] using enough)
    have gb := listOf_get (depth (piecesOf b.size)) (xs := (cutPieces (piecesOf b.size) b).map fun b => .piece none b) (i := i) (by simpa using hy) (by simpa [lb] using enough)
    rw [root, gb] at ga
    simpa using (Except.ok.inj ga).symm

theorem bytesStep_inj {a b : ByteArray} (h : bytesStep a = bytesStep b) : a = b := (split_bytes h rfl).2
theorem textStep_inj {a b : String} (h : textStep a = textStep b) : a = b := String.toByteArray_inj.mp (split_bytes h rfl).2

/-! ## A row and its path -/

/-- What a witness must show for a row: the table's entry has the tree of `value`, or there is none at this key. -/
def showsRow (root : Digest32) (witness : ByteArray) (limits : WitnessLimits) (table : String) (key : ByteArray) (value : Option ByteArray) : Read Tree := do
  let w ← openWitness root witness limits
  match ← w.at blake [textStep table, bytesStep key], value with
  | none, none => return w
  | some shown, some v =>
    let row ← treeOf blake (bytesVal v) none
    if shown.digest blake = row.digest blake then return w else throw (.witness "another row")
  | _, _ => throw (.witness "another row")

/-- The row is in the table with this name, or, if there is no value, nothing is there at its key. -/
def RowIs (tables : Tables) (table : String) (key : ByteArray) : Option ByteArray → Prop
  | some v => ∃ rows, (table, rows) ∈ tables ∧ (key, v) ∈ rows
  | none => ∀ rows, (table, rows) ∈ tables → key ∉ rows.map Prod.fst

/-- The steps of all rows, each hashed for its place in the tree. -/
def stepInputs (tables : Tables) : List (Use × ByteArray) :=
  (tables.flatMap fun (name, rows) => textStep name :: rows.map fun (k, _) => bytesStep k).map (Use.key, ·)
def pathInputs (table : String) (key : ByteArray) : List (Use × ByteArray) := [(.key, textStep table), (.key, bytesStep key)]
def rowInputs : Option ByteArray → List (Use × ByteArray)
  | some v => match treeOf blake (bytesVal v) none with
    | .ok t => t.inputs
    | .error _ => []
  | none => []

/-- **A row a witness shows is a row of the state**, and one it shows to be missing is missing, in all tables whose
    tree has this root. -/
theorem row_sound {root : Digest32} {witness : ByteArray} {limits : WitnessLimits} {table : String} {key : ByteArray} {value : Option ByteArray} {w t : Tree} {tables : Tables}
    (shown : showsRow root witness limits table key value = .ok w) (built : tablesTree tables = .ok t) (rooted : t.digest blake = root)
    (apart : NoCollision (w.inputs ++ t.inputs ++ rowInputs value ++ stepInputs tables ++ pathInputs table key)) : RowIs tables table key value := by
  unfold showsRow at shown
  obtain ⟨w', opened, shown⟩ := bind_eq shown
  obtain ⟨x, read, shown⟩ := bind_eq shown
  have is : w' = w := by
    revert shown
    cases x <;> cases value <;> intro shown
    · cases shown; rfl
    · cases shown
    · cases shown
    · obtain ⟨row, _, shown⟩ := bind_eq shown
      split at shown <;> cases shown
      rfl
  subst is
  obtain ⟨gw, rw_⟩ := opened_ok opened
  obtain ⟨gt, wt⟩ := built_state (fun _ h => by cases h) built
  have sub : ∀ {xs}, (∀ x ∈ xs, x ∈ w'.inputs ++ t.inputs ++ rowInputs value ++ stepInputs tables ++ pathInputs table key) → NoCollision xs := fun s =>
    ⟨fun x hx y hy => apart.apart x (s x hx) y (s y hy), fun x hx => apart.notEmpty x (s x hx)⟩
  obtain ⟨u, hw, ht⟩ := merge w' t .node gw gt (rw_.trans rooted.symm) ((sub fun x hx => by simp only [List.mem_append] at hx ⊢; exact .inl (.inl (.inl hx))).nodes gw gt)
  cases ht.of_whole wt
  -- Two steps with one place are one step
  have step : ∀ {a b : ByteArray}, (Use.key, a) ∈ stepInputs tables → (Use.key, b) ∈ pathInputs table key → blake (.key a) = blake (.key b) → a = b := fun ha hb e =>
    (Prod.mk.inj (apart.apart _ (List.mem_append_left _ (List.mem_append_right _ ha)) _ (List.mem_append_right _ hb) e)).2
  have inTable : ∀ {rows : List (ByteArray × ByteArray)}, (table, rows) ∈ tables → ∀ {k v}, (k, v) ∈ rows → (Use.key, bytesStep k) ∈ stepInputs tables := fun m _ _ r =>
    List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_, m, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, r, rfl⟩)⟩)
  have there := at_shows [textStep table, bytesStep key] hw
  rw [read] at there
  obtain ⟨y, whole, found, _⟩ := there
  -- The table
  obtain ⟨x1, m1, yes1, no1, once1⟩ := member_built blake_size built (textStep table)
  simp only [Tree.at, m1] at whole
  cases x1 with
  | none =>
    cases whole
    cases found
    cases value with
    | some v => cases shown
    | none =>
      intro rows m
      exact absurd rfl (no1 rfl _ _ (List.mem_map_of_mem (f := fun (x : String × List (ByteArray × ByteArray)) => (textStep x.1, tableVal x.2)) m))
  | some tableTree =>
    obtain ⟨k1, v1, mk, hk, hv⟩ := yes1 _ rfl
    obtain ⟨⟨name, rows⟩, hrows, e⟩ := List.mem_map.mp mk
    cases e
    have : name = table := textStep_inj (step (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_, hrows, List.mem_cons_self⟩)) (by simp [pathInputs]) hk)
    subst this
    obtain ⟨x2, m2, yes2, no2, _⟩ := member_built blake_size hv (bytesStep key)
    simp only [m2, bind, Except.bind] at whole
    -- One table has this name, as the tree has one entry at its place
    cases x2 with
    | none =>
      cases whole
      cases found
      cases value with
      | some v => cases shown
      | none =>
        intro rows' m k'
        have one := once_same once1 (List.mem_map_of_mem (f := fun (x : String × List (ByteArray × ByteArray)) => (textStep x.1, tableVal x.2)) m) mk rfl
        obtain ⟨⟨_, v⟩, hr, rfl⟩ := List.mem_map.mp k'
        have := List.mem_map_of_mem (f := fun (x : ByteArray × ByteArray) => (bytesStep x.1, bytesVal x.2)) hr
        rw [Val.map.inj (Prod.mk.inj one).2] at this
        exact absurd rfl (no2 rfl _ _ this)
    | some rowTree =>
      obtain ⟨k2, v2, mk2, hk2, hv2⟩ := yes2 _ rfl
      obtain ⟨⟨k', v'⟩, hrow, e⟩ := List.mem_map.mp mk2
      cases e
      have : k' = key := bytesStep_inj (step (inTable hrows hrow) (by simp [pathInputs]) hk2)
      subst this
      obtain ⟨u', hu', e⟩ := map_eq whole
      subst e
      have whole_ : ∀ {a b : Tree}, a.opened = .ok b → b = a := fun {a b} h => by cases a <;> cases h <;> rfl
      cases whole_ hu'
      obtain ⟨found, _⟩ := id found
      cases found with
      | some part =>
      cases value with
      | none => cases shown
      | some v =>
        obtain ⟨row, hrow', shown⟩ := bind_eq shown
        split at shown
        · rename_i same
          obtain ⟨g1, w1⟩ := built_state (fun _ h => by cases h) hv2
          obtain ⟨g2, w2⟩ := built_state (fun _ h => by cases h) hrow'
          have equal : rowTree = row := by
            refine one_root_one_state g1 g2 w1 w2 (part.digest.symm.trans same) (sub fun x hx => ?_)
            rcases List.mem_append.mp hx with hx | hx
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
              have := List.mem_map_of_mem (f := Block.bytes) (member_blocks m1 y (member_blocks m2 y hy))
              simp only [List.mem_append]
              exact .inl (.inl (.inl (.inr this)))
            · have : x ∈ rowInputs (some v) := by simp only [rowInputs, hrow']; exact hx
              simp only [List.mem_append]
              exact .inl (.inl (.inr this))
          subst equal
          have := bytesVal_inj hv2 hrow'
          subst this
          exact ⟨rows, hrows, hrow⟩
        · cases shown

end ChronologLedger.StateTree

import ChronologLedger.StateTreeSound
import ChronologLedger.TopicTree

/-!
# Rows in a state tree

What a path in the tree of a ledger's topics says of its rows (`RowIs`, `row_sound`), whoever shows it. With that the tree is a
commitment that can be believed (`sound`), which is all that the rules and the disputes ask of it.
-/

namespace ChronologLedger.StateTree

variable {hash : Hash}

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
  obtain ⟨u, hu, h⟩ := bind_eq h
  cases h
  unfold closeTop at hu
  split at hu <;> cases hu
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
  have bare : ∀ {t : Tree}, bareMember hash step t = .ok (some v) → ∀ x ∈ v.blocks hash, x ∈ t.blocks hash := by
    intro t h
    cases t with
    | top k n root => cases k with
      | map => exact fun x hx => List.mem_cons_of_mem _ (mapGet_blocks h x hx)
      | list =>
        simp only [bareMember] at h
        split at h
        · split at h
          · obtain ⟨u, hu, e⟩ := map_eq h
            cases e
            exact fun x hx => List.mem_cons_of_mem _ (listGet_blocks _ hu x hx)
          · cases h
        · cases h
      | _ => cases h
    | _ => cases h
  unfold Tree.member at h
  cases t with
  | blind s t => exact fun x hx => List.mem_cons_of_mem _ (bare h x hx)
  | _ => exact bare h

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
      t = .top .bytes b.size (listOf (depth (piecesOf b.size)) ((cutPieces (piecesOf b.size) b).map Tree.piece)) := by
    intro b t h
    simp only [treeOf] at h
    obtain ⟨u, hu, h⟩ := bind_eq h
    cases h
    unfold longTree at hu
    split at hu
    · cases hu
    unfold closeTop at hu
    simp only [List.length_map, cutPieces_length] at hu
    split at hu <;> cases hu
    rfl
  unfold bytesVal at ha hb
  split at ha <;> split at hb
  · simp only [treeOf, cover] at ha hb
    cases ha
    have := Tree.value.inj (Except.ok.inj hb)
    exact (head_inj (m := 2) (m' := 2) (by omega) (by omega) (by simp only [pieceBytes] at *; omega) (by simp only [pieceBytes] at *; omega) this).2.2.symm
  · have := long hb
    simp only [treeOf, cover] at ha
    cases ha; cases this
  · have := long ha
    simp only [treeOf, cover] at hb
    cases hb; cases this
  · have same := (long ha).symm.trans (long hb)
    injection same with _ size root
    rw [size] at root
    have la : (cutPieces (piecesOf b.size) a).length = piecesOf b.size := cutPieces_length _ _
    have lb : (cutPieces (piecesOf b.size) b).length = piecesOf b.size := cutPieces_length _ _
    refine cut_back (piecesOf b.size) (by rw [size]; exact pieces_enough _) (pieces_enough _) (List.ext_getElem (by rw [la, lb]) fun i hx hy => ?_)
    have enough := depth_enough (piecesOf b.size)
    have ga := listOf_get (depth (piecesOf b.size)) (xs := (cutPieces (piecesOf b.size) a).map Tree.piece) (i := i) (by simpa using hx) (by simpa [la] using enough)
    have gb := listOf_get (depth (piecesOf b.size)) (xs := (cutPieces (piecesOf b.size) b).map Tree.piece) (i := i) (by simpa using hy) (by simpa [lb] using enough)
    rw [root, gb] at ga
    simpa using (Except.ok.inj ga).symm

theorem bytesStep_inj {a b : ByteArray} (h : bytesStep a = bytesStep b) : a = b := (split_bytes h rfl).2
theorem textStep_inj {a b : String} (h : textStep a = textStep b) : a = b := String.toByteArray_inj.mp (split_bytes h rfl).2

/-- What is built of a map has at each entry's place what is built of its value. -/
theorem member_there {kvs : List (ByteArray × Val)} {t : Tree} (h : treeOf blake (.map kvs) none = .ok t) {k : ByteArray} {v : Val} (m : (k, v) ∈ kvs) :
    ∃ u, t.member blake k = .ok (some u) ∧ treeOf blake v none = .ok u := by
  obtain ⟨x, hx, yes, no, once⟩ := member_built blake_size h k
  cases x with
  | none => exact absurd rfl (no rfl k v m)
  | some u =>
    obtain ⟨k', v', m', same, built⟩ := yes u rfl
    cases once_same once m m' same.symm
    exact ⟨u, hx, built⟩

/-! ## Maps of trees that stand already -/

theorem mapM_all {α β : Type} {f : α → Read β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
    (∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y) ∧ ∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y
  | [], ys, h => by simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_eq h
    obtain ⟨rest, hr, h⟩ := bind_eq h
    cases h
    obtain ⟨one, two⟩ := mapM_all hr
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨x, List.mem_cons_self, hy⟩
      · obtain ⟨w, hw, e⟩ := one z hz; exact ⟨w, List.mem_cons_of_mem _ hw, e⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨y, List.mem_cons_self, hy⟩
      · obtain ⟨w, hw, e⟩ := two z hz; exact ⟨w, List.mem_cons_of_mem _ hw, e⟩

theorem lookup_member {α : Type} {p : Digest32} : ∀ {xs : List (Digest32 × α)} {x : α}, lookup p xs = some x → (p, x) ∈ xs
  | [], _, h => by cases h
  | (q, y) :: xs, x, h => by
    simp only [lookup] at h
    split at h
    · rename_i e; cases h; cases e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_member h)

/-- A map of whole trees is one, and at each of its places is what was put there, and nothing anywhere else. -/
theorem mapTree_built {ms : List (ByteArray × Tree)} {t : Tree} (h : mapTree ms = .ok t) (all : ∀ m ∈ ms, Whole false m.2) :
    Whole false t ∧ (∀ m ∈ ms, t.member blake m.1 = .ok (some m.2)) ∧
    ∀ step, ∃ x, t.member blake step = .ok x ∧ ∀ u, x = some u → ∃ k, (k, u) ∈ ms ∧ blake (.key k) = blake (.key step) := by
  unfold mapTree at h
  obtain ⟨root, hr, h⟩ := bind_eq h
  have entries : ∀ e ∈ ms.map (fun (step, t) => (blake (.key step), t)), Entry false [] e := by
    intro e he
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
    exact ⟨blake_size _, agrees_nil _, all m hm⟩
  obtain ⟨part, perm⟩ := mapOf_keeps 256 (turns := []) rfl entries hr
  have whole := closeTop_map (hid := false) (root := root) (by
    cases e : root.isEmpty with
    | false => exact part.1 e
    | true => rw [isEmpty_true e]; rfl) part.2 (by simp [countFits, part.places.2.2, perm.length_eq]) h
  have get : ∀ step, t.member blake step = .ok (lookup (blake (.key step)) (ms.map fun (step, t) => (blake (.key step), t))) := by
    intro step
    unfold closeTop at h
    split at h <;> cases h
    exact mapOf_get 256 (turns := []) rfl entries hr (agrees_nil _)
  have once := mapOf_once _ hr
  refine ⟨whole, fun m hm => ?_, fun step => ⟨_, get step, fun u hu => ?_⟩⟩
  · rw [get]
    have mem := List.mem_map_of_mem (f := fun ((step, t) : ByteArray × Tree) => (blake (.key step), t)) hm
    cases e : lookup (blake (.key m.1)) (ms.map fun (step, t) => (blake (.key step), t)) with
    | none => exact absurd (List.mem_map_of_mem (f := Prod.fst) mem) (lookup_none.mp e)
    | some u => rw [(Prod.mk.inj (once_same once (lookup_member e) mem rfl)).2]
  · obtain ⟨m, hm, e⟩ := List.mem_map.mp (lookup_member hu)
    obtain ⟨p, rfl⟩ := Prod.mk.inj e
    exact ⟨m.1, hm, p⟩

/-! ## Rows, topics and their trees -/

theorem rowTree_whole {v : Row} {t : Tree} (h : rowTree v = .ok t) : Whole false t := by
  cases v with
  | bytes b => exact treeOf_keeps (s := none) blake_size _ h
  | marks rows => exact treeOf_keeps (s := none) blake_size _ h
  | record b =>
    simp only [rowTree] at h
    split at h <;> cases h
    rename_i size
    exact ⟨by simp [Tree.fits, size, Place.open_], rfl⟩

/-- The steps inside a row that is a map. -/
def _root_.ChronologLedger.Row.steps : Row → List ByteArray
  | .marks rows => rows.map fun (k, _) => bytesStep k
  | _ => []

private theorem marks_in {xs ys : List (ByteArray × ByteArray)} {t : Tree} (hx : rowTree (.marks xs) = .ok t) (hy : rowTree (.marks ys) = .ok t)
    (step : ∀ a ∈ Row.steps (.marks xs), ∀ b ∈ Row.steps (.marks ys), blake (.key b) = blake (.key a) → b = a) : ∀ x ∈ xs, x ∈ ys := by
  rintro ⟨k, v⟩ m
  have hx : treeOf blake (.map (xs.map fun (k, v) => (bytesStep k, bytesVal v))) none = .ok t := hx
  have hy : treeOf blake (.map (ys.map fun (k, v) => (bytesStep k, bytesVal v))) none = .ok t := hy
  obtain ⟨u, at_, built⟩ := member_there hx (List.mem_map_of_mem (f := fun (x : ByteArray × ByteArray) => (bytesStep x.1, bytesVal x.2)) m)
  obtain ⟨x, hx, yes, _⟩ := member_built blake_size hy (bytesStep k)
  cases at_.symm.trans hx
  obtain ⟨_, _, entry, same, built'⟩ := yes u rfl
  obtain ⟨⟨k', v'⟩, there, e⟩ := List.mem_map.mp entry
  cases e
  have k_ : k' = k := bytesStep_inj (step (bytesStep k) (List.mem_map.mpr ⟨(k, v), m, rfl⟩) (bytesStep k') (List.mem_map.mpr ⟨(k', v'), there, rfl⟩) same)
  have v_ : v = v' := bytesVal_inj built built'
  rw [v_, ← k_]
  exact there

/-- Rows with one tree say the same. -/
theorem rowTree_same {a b : Row} {t : Tree} (ha : rowTree a = .ok t) (hb : rowTree b = .ok t)
    (step : ∀ x ∈ a.steps, ∀ y ∈ b.steps, blake (.key x) = blake (.key y) → x = y) : a.Same b := by
  have kind : ∀ {b : ByteArray} {t : Tree}, rowTree (.bytes b) = .ok t → (∃ c, t = .value c) ∨ ∃ n r, t = .top .bytes n r := by
    intro b t h
    simp only [rowTree, bytesVal] at h
    split at h <;> simp only [treeOf] at h
    · cases h; exact .inl ⟨_, rfl⟩
    · obtain ⟨u, hu, h⟩ := bind_eq h
      cases h
      unfold longTree at hu
      split at hu
      · cases hu
      unfold closeTop at hu
      split at hu <;> cases hu
      exact .inr ⟨_, _, rfl⟩
  have map : ∀ {xs : List (ByteArray × ByteArray)} {t : Tree}, rowTree (.marks xs) = .ok t → ∃ n r, t = .top .map n r := by
    intro xs t h
    simp only [rowTree, treeOf] at h
    obtain ⟨_, _, h⟩ := bind_eq h
    obtain ⟨_, _, h⟩ := bind_eq h
    obtain ⟨u, hu, h⟩ := bind_eq h
    cases h
    unfold closeTop at hu
    split at hu <;> cases hu
    exact ⟨_, _, rfl⟩
  have rec_ : ∀ {c : ByteArray} {t : Tree}, rowTree (.record c) = .ok t → t = .record c := by
    intro c t h; simp only [rowTree] at h; split at h <;> cases h; rfl
  cases a with
  | bytes x =>
    cases b with
    | bytes y => exact congrArg Row.bytes (bytesVal_inj ha hb)
    | record y => rcases kind ha with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases rec_ hb
    | marks ys => obtain ⟨_, _, e⟩ := map hb; rcases kind ha with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases e
  | record x =>
    cases rec_ ha
    cases b with
    | bytes y => rcases kind hb with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
    | record y => cases rec_ hb; rfl
    | marks ys => obtain ⟨_, _, e⟩ := map hb; cases e
  | marks xs =>
    cases b with
    | bytes y => obtain ⟨_, _, e⟩ := map ha; rcases kind hb with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases e
    | record y => cases rec_ hb; obtain ⟨_, _, e⟩ := map ha; cases e
    | marks ys => exact fun x => ⟨marks_in ha hb (fun a ma b mb e => (step a ma b mb e.symm).symm) x, marks_in hb ha (fun a ma b mb e => step b mb a ma e) x⟩

private theorem topic_built {rows : List (ByteArray × Row)} {t : Tree} (h : topicTree rows = .ok t) :
    Whole false t ∧ (∀ k v, (k, v) ∈ rows → ∃ u, t.member blake (bytesStep k) = .ok (some u) ∧ rowTree v = .ok u) ∧
    ∀ step, ∃ x, t.member blake step = .ok x ∧ ∀ u, x = some u → ∃ k v, (k, v) ∈ rows ∧ blake (.key (bytesStep k)) = blake (.key step) ∧ rowTree v = .ok u := by
  unfold topicTree at h
  obtain ⟨ms, hm, h⟩ := bind_eq h
  obtain ⟨from_, into⟩ := mapM_all hm
  have one : ∀ {x : ByteArray × Row} {y : ByteArray × Tree}, (do return (bytesStep x.1, ← rowTree x.2) : Read (ByteArray × Tree)) = .ok y → y.1 = bytesStep x.1 ∧ rowTree x.2 = .ok y.2 := by
    intro x y h
    obtain ⟨u, hu, h⟩ := bind_eq h
    cases h; exact ⟨rfl, hu⟩
  obtain ⟨whole, there, only_⟩ := mapTree_built h fun m hm => by
    obtain ⟨x, _, e⟩ := from_ m hm; exact rowTree_whole (one e).2
  refine ⟨whole, fun k v m => ?_, fun step => ?_⟩
  · obtain ⟨y, hy, e⟩ := into _ m
    have := one (x := (k, v)) e
    exact ⟨y.2, this.1 ▸ there y hy, this.2⟩
  · obtain ⟨x, hx, yes⟩ := only_ step
    refine ⟨x, hx, fun u hu => ?_⟩
    obtain ⟨k, m, same⟩ := yes u hu
    obtain ⟨z, hz, e⟩ := from_ _ m
    have := one e
    exact ⟨z.1, z.2, hz, by rw [← this.1]; exact same, this.2⟩

private theorem topics_built {tables : Tables} {t : Tree} (h : topicsTree tables = .ok t) :
    Whole false t ∧ (∀ name rows, (name, rows) ∈ tables → rows ≠ [] → ∃ u, t.member blake (textStep name) = .ok (some u) ∧ topicTree rows = .ok u) ∧
    ∀ step, ∃ x, t.member blake step = .ok x ∧ ∀ u, x = some u → ∃ name rows, (name, rows) ∈ tables ∧ blake (.key (textStep name)) = blake (.key step) ∧ topicTree rows = .ok u := by
  unfold topicsTree at h
  obtain ⟨ms, hm, h⟩ := bind_eq h
  obtain ⟨from_, into⟩ := mapM_all hm
  have one : ∀ {x : String × List (ByteArray × Row)} {y : ByteArray × Tree}, (do return (textStep x.1, ← topicTree x.2) : Read (ByteArray × Tree)) = .ok y → y.1 = textStep x.1 ∧ topicTree x.2 = .ok y.2 := by
    intro x y h
    obtain ⟨u, hu, h⟩ := bind_eq h
    cases h; exact ⟨rfl, hu⟩
  obtain ⟨whole, there, only_⟩ := mapTree_built h fun m hm => by
    obtain ⟨x, _, e⟩ := from_ m hm; exact (topic_built (one e).2).1
  refine ⟨whole, fun name rows m some_ => ?_, fun step => ?_⟩
  · obtain ⟨y, hy, e⟩ := into (name, rows) (List.mem_filter.mpr ⟨m, by simpa using some_⟩)
    have := one (x := (name, rows)) e
    exact ⟨y.2, this.1 ▸ there y hy, this.2⟩
  · obtain ⟨x, hx, yes⟩ := only_ step
    refine ⟨x, hx, fun u hu => ?_⟩
    obtain ⟨k, m, same⟩ := yes u hu
    obtain ⟨z, hz, e⟩ := from_ _ m
    have := one e
    exact ⟨z.1, z.2, (List.mem_filter.mp hz).1, by rw [← this.1]; exact same, this.2⟩

/-- **The topics' tree is a state** as the theorems on trees ask for one. -/
theorem topics_state {tables : Tables} {t : Tree} (h : topicsTree tables = .ok t) : t.good = true ∧ t.whole = true :=
  have := (topics_built h).1
  ⟨this.good, this.2⟩

/-! ## A row and its path -/

/-- The steps of all rows, each hashed for its place in the tree. -/
def stepInputs (tables : Tables) : List (Use × ByteArray) :=
  (tables.flatMap fun (name, rows) => textStep name :: rows.flatMap fun (k, v) => bytesStep k :: v.steps).map (Use.key, ·)
def pathInputs (topic : String) (key : ByteArray) : List (Use × ByteArray) := [(.key, textStep topic), (.key, bytesStep key)]
def rowInputs : Option Row → List (Use × ByteArray)
  | some v => v.steps.map (Use.key, ·) ++ match rowTree v with
    | .ok t => t.inputs
    | .error _ => []
  | none => []

theorem NoCollision.step {xs : List (Use × ByteArray)} (apart : NoCollision xs) {a b : ByteArray} (ha : (Use.key, a) ∈ xs) (hb : (Use.key, b) ∈ xs)
    (e : blake (.key a) = blake (.key b)) : a = b := (Prod.mk.inj (apart.apart _ ha _ hb e)).2
theorem NoCollision.less {xs ys : List (Use × ByteArray)} (apart : NoCollision ys) (sub : ∀ x ∈ xs, x ∈ ys) : NoCollision xs :=
  ⟨fun x hx y hy => apart.apart x (sub x hx) y (sub y hy), fun x hx => apart.notEmpty x (sub x hx)⟩

private theorem steps_in {tables : Tables} {name : String} {rows : List (ByteArray × Row)} (m : (name, rows) ∈ tables) :
    (Use.key, textStep name) ∈ stepInputs tables ∧ ∀ {k v}, (k, v) ∈ rows → (Use.key, bytesStep k) ∈ stepInputs tables ∧ ∀ x ∈ Row.steps v, (Use.key, x) ∈ stepInputs tables :=
  ⟨List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_, m, List.mem_cons_self⟩), fun r =>
    ⟨List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_, m, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, r, List.mem_cons_self⟩)⟩), fun _ hx =>
      List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_, m, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, r, List.mem_cons_of_mem _ hx⟩)⟩)⟩⟩

/-- What the tree of topics has at a row's place is that row's tree, and there is nothing only where there is no row. -/
private theorem at_row {tables : Tables} {t : Tree} (built : topicsTree tables = .ok t) {topic : String} {key : ByteArray}
    (apart : NoCollision (stepInputs tables ++ pathInputs topic key)) :
    (t.at blake [textStep topic, bytesStep key] = .ok none ∧ RowIs tables topic key none) ∨
    ∃ rows v u inner, (topic, rows) ∈ tables ∧ (key, v) ∈ rows ∧ rowTree v = .ok u ∧ t.member blake (textStep topic) = .ok (some inner) ∧
      inner.member blake (bytesStep key) = .ok (some u) ∧ t.at blake [textStep topic, bytesStep key] = .ok (some u) := by
  have step : ∀ {a b : ByteArray}, (Use.key, a) ∈ stepInputs tables → (Use.key, b) ∈ pathInputs topic key → blake (.key a) = blake (.key b) → a = b :=
    fun ha hb => apart.step (List.mem_append_left _ ha) (List.mem_append_right _ hb)
  obtain ⟨_, there, found⟩ := topics_built built
  -- A row that is there is on this way
  have way : ∀ rows, (topic, rows) ∈ tables → ∀ v, (key, v) ∈ rows → ∃ inner u, t.member blake (textStep topic) = .ok (some inner) ∧ inner.member blake (bytesStep key) = .ok (some u) := by
    intro rows m v r
    obtain ⟨inner, at_, b⟩ := there topic rows m (List.ne_nil_of_mem r)
    obtain ⟨u, hu, _⟩ := (topic_built b).2.1 key v r
    exact ⟨inner, u, at_, hu⟩
  obtain ⟨x, hx, yes⟩ := found (textStep topic)
  cases x with
  | none =>
    refine .inl ⟨by simp only [Tree.at, hx]; rfl, fun rows m k => ?_⟩
    obtain ⟨⟨_, v⟩, r, rfl⟩ := List.mem_map.mp k
    obtain ⟨_, _, at_, _⟩ := way rows m v r
    cases hx.symm.trans at_
  | some inner =>
    obtain ⟨name, rows, m, same, b⟩ := yes inner rfl
    cases textStep_inj (step (steps_in m).1 (by simp [pathInputs]) same)
    obtain ⟨y, hy, yes⟩ := (topic_built b).2.2 (bytesStep key)
    cases y with
    | none =>
      refine .inl ⟨by simp only [Tree.at, hx, hy, bind, Except.bind], fun rows m k => ?_⟩
      obtain ⟨⟨_, v⟩, r, rfl⟩ := List.mem_map.mp k
      obtain ⟨_, _, at_, below⟩ := way rows m v r
      cases hx.symm.trans at_
      cases hy.symm.trans below
    | some u =>
      obtain ⟨k, v, r, same, hv⟩ := yes u rfl
      cases bytesStep_inj (step ((steps_in m).2 r).1 (by simp [pathInputs]) same)
      refine .inr ⟨rows, v, u, inner, m, r, hv, hx, hy, ?_⟩
      have whole := rowTree_whole hv
      have open_ : u.opened = .ok u := by
        cases u <;> first | rfl | (have := whole.2; simp [Tree.whole] at this)
      simp only [Tree.at, hx, hy, bind, Except.bind, open_, Except.map]

/-- **A row a witness shows is a row of the state**, and one it shows to be missing is missing, in all topics whose
    tree has this root. -/
theorem row_sound {root : Digest32} {witness : ByteArray} {limits : WitnessLimits} {topic : String} {key : ByteArray} {value : Option Row} {w t : Tree} {tables : Tables}
    (shown : showsRow root witness limits topic key value = .ok w) (built : topicsTree tables = .ok t) (rooted : t.digest blake = root)
    (apart : NoCollision (w.inputs ++ t.inputs ++ rowInputs value ++ stepInputs tables ++ pathInputs topic key)) : RowIs tables topic key value := by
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
  obtain ⟨gt, wt⟩ := topics_state built
  obtain ⟨u, hw, ht⟩ := merge_good gw gt (rw_.trans rooted.symm) ((apart.less fun x hx => by simp only [List.mem_append] at hx ⊢; exact .inl (.inl (.inl hx))).nodes gw gt)
  cases ht.of_whole wt
  have there := at_shows [textStep topic, bytesStep key] hw
  rw [read] at there
  obtain ⟨y, whole, found⟩ := there
  rcases at_row built (apart.less fun x hx => by simp only [List.mem_append] at hx ⊢; rcases hx with h | h <;> simp [h]) (topic := topic) (key := key) with
    ⟨no, none_⟩ | ⟨rows, v', u, inner, m, r, hv, m1, m2, at_⟩
  · cases no.symm.trans whole
    obtain ⟨found, _⟩ := found
    cases found
    cases value with
    | some v => cases shown
    | none => exact none_
  · cases at_.symm.trans whole
    obtain ⟨found, _⟩ := found
    cases found with
    | some part =>
    cases value with
    | none => cases shown
    | some v =>
      obtain ⟨row, hrow, shown⟩ := bind_eq shown
      split at shown
      · rename_i same
        have g1 := rowTree_whole hv
        have g2 := rowTree_whole hrow
        have equal : u = row := by
          refine one_root_one_state g1.good g2.good g1.2 g2.2 (part.digest.symm.trans same) (apart.less fun x hx => ?_)
          simp only [List.mem_append] at hx ⊢
          rcases hx with hx | hx
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact .inl (.inl (.inl (.inr (List.mem_map_of_mem (f := Block.bytes) (member_blocks m1 y (member_blocks m2 y hy))))))
          · refine .inl (.inl (.inr ?_))
            simp only [rowInputs, hrow, List.mem_append]; exact .inr hx
        subst equal
        refine ⟨rows, v', m, r, rowTree_same hv hrow fun x hx y hy => apart.step ?_ ?_⟩
        · exact List.mem_append_left _ (List.mem_append_right _ (((steps_in m).2 r).2 x hx))
        · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
          simp only [rowInputs, List.mem_append]; exact .inl (List.mem_map_of_mem hy)
      · cases shown

/-! ## One root, one ledger -/

private theorem row_moves {a b : Tables} {t : Tree} (ha : topicsTree a = .ok t) (hb : topicsTree b = .ok t) (apart : NoCollision (stepInputs a ++ stepInputs b))
    {topic : String} {key : ByteArray} {v : Row} (h : RowIs a topic key (some v)) : RowIs b topic key (some v) := by
  obtain ⟨rows, w, hr, hw, same⟩ := h
  have path : ∀ x ∈ pathInputs topic key, x ∈ stepInputs a := by
    intro x hx
    simp only [pathInputs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (steps_in hr).1
    · exact ((steps_in hr).2 hw).1
  obtain ⟨_, thereA, _⟩ := topics_built ha
  obtain ⟨inner, m1, bi⟩ := thereA topic rows hr (List.ne_nil_of_mem hw)
  obtain ⟨u, m2, hu⟩ := (topic_built bi).2.1 key w hw
  rcases at_row hb (topic := topic) (key := key) (apart.less fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ (path x h)) with ⟨no, _⟩ | ⟨rows', w', u', inner', m, r, hv, m1', m2', _⟩
  · have whole := rowTree_whole hu
    have open_ : u.opened = .ok u := by cases u <;> first | rfl | (have := whole.2; simp [Tree.whole] at this)
    simp only [Tree.at, m1, m2, bind, Except.bind, open_, Except.map] at no
    cases no
  · cases m1.symm.trans m1'
    cases m2.symm.trans m2'
    refine ⟨rows', w', m, r, (rowTree_same hv hu fun x hx y hy => apart.step ?_ ?_).trans same⟩
    · exact List.mem_append_right _ (((steps_in m).2 r).2 x hx)
    · exact List.mem_append_left _ (((steps_in hr).2 hw).2 y hy)

/-- **Topics with one root have the same rows.** -/
theorem one_root_one_ledger {a b : Tables} {t u : Tree} (ha : topicsTree a = .ok t) (hb : topicsTree b = .ok u) (same : t.digest blake = u.digest blake)
    (apart : NoCollision (t.inputs ++ u.inputs ++ stepInputs a ++ stepInputs b)) (topic : String) (key : ByteArray) (value : Option Row) :
    RowIs a topic key value ↔ RowIs b topic key value := by
  obtain ⟨g, w⟩ := topics_state ha
  obtain ⟨g', w'⟩ := topics_state hb
  cases one_root_one_state g g' w w' same (apart.less fun x hx => List.mem_append_left _ (List.mem_append_left _ hx))
  have ab := fun {v} => @row_moves a b t ha hb (apart.less fun x hx => by simp only [List.mem_append] at hx ⊢; rcases hx with h | h <;> simp [h]) topic key v
  have ba := fun {v} => @row_moves b a t hb ha (apart.less fun x hx => by simp only [List.mem_append] at hx ⊢; rcases hx with h | h <;> simp [h]) topic key v
  have gone : ∀ {a b : Tables}, (∀ {v}, RowIs b topic key (some v) → RowIs a topic key (some v)) → RowIs a topic key none → RowIs b topic key none := fun back no rows hr hk => by
    obtain ⟨⟨_, v⟩, hv, rfl⟩ := List.mem_map.mp hk
    obtain ⟨rows', w, hr', hw, _⟩ := back ⟨rows, v, hr, hv, .refl v⟩
    exact no rows' hr' (List.mem_map.mpr ⟨_, hw, rfl⟩)
  cases value with
  | some v => exact ⟨ab, ba⟩
  | none => exact ⟨gone ba, gone ab⟩

/-! ## The commitment -/

/-- All that is hashed when a witness is checked for a row, and for the tree of the topics. -/
def rowHashed (limits : WitnessLimits) (tables : Tables) (root : Digest32) (topic : String) (key : ByteArray) (value : Option Row) (witness : ByteArray) : List (Use × ByteArray) :=
  (match showsRow root witness limits topic key value with
    | .ok w => w.inputs
    | .error _ => []) ++
  (match topicsTree tables with
    | .ok t => t.inputs
    | .error _ => []) ++ rowInputs value ++ stepInputs tables ++ pathInputs topic key

/-- **The state tree is a commitment that can be believed**: what its check accepts is so in every state with that root, unless two
    of the things hashed for them have one hash. -/
def sound (limits : WitnessLimits) : (commitment limits).Sound where
  Apart tables root topic key value witness := NoCollision (rowHashed limits tables root topic key value witness)
  sound {tables root topic key value witness} h is apart := by
    simp only [commitment] at h is
    cases shown : showsRow root witness limits topic key value with
    | error => rw [shown] at h; cases h
    | ok w =>
      cases built : topicsTree tables with
      | error => rw [built] at is; cases is
      | ok t =>
        rw [built] at is
        refine row_sound shown built (Except.ok.inj is) ?_
        simpa only [rowHashed, shown, built] using apart

end ChronologLedger.StateTree

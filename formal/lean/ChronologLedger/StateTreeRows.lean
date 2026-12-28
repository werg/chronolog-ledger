import ChronologLedger.StateTreeSound
import ChronologLedger.Tables

/-!
# Rows in a state tree

What a path in the tree of a ledger's rows says of them (`RowIs`, `row_sound`), whoever shows it. With that the tree is a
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

theorem long_tree {kind : Kind} {b : ByteArray} {t : Tree} (h : treeOf hash (.long kind b) none = .ok t) :
    t = .top kind b.size (listOf (depth (piecesOf b.size)) ((cutPieces (piecesOf b.size) b).map Tree.piece)) := by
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

theorem long_inj {kind kind' : Kind} {a b : ByteArray} {t : Tree} (ha : treeOf hash (.long kind a) none = .ok t) (hb : treeOf hash (.long kind' b) none = .ok t) : kind = kind' ∧ a = b := by
  have same := (long_tree ha).symm.trans (long_tree hb)
  injection same with k size root
  refine ⟨k, ?_⟩
  rw [size] at root
  have la : (cutPieces (piecesOf b.size) a).length = piecesOf b.size := cutPieces_length _ _
  have lb : (cutPieces (piecesOf b.size) b).length = piecesOf b.size := cutPieces_length _ _
  refine cut_back (piecesOf b.size) (by rw [size]; exact pieces_enough _) (pieces_enough _) (List.ext_getElem (by rw [la, lb]) fun i hx hy => ?_)
  have enough := depth_enough (piecesOf b.size)
  have ga := listOf_get (depth (piecesOf b.size)) (xs := (cutPieces (piecesOf b.size) a).map Tree.piece) (i := i) (by simpa using hx) (by simpa [la] using enough)
  have gb := listOf_get (depth (piecesOf b.size)) (xs := (cutPieces (piecesOf b.size) b).map Tree.piece) (i := i) (by simpa using hy) (by simpa [lb] using enough)
  rw [root, gb] at ga
  simpa using (Except.ok.inj ga).symm

/-! ## A row can be told from its value -/

private theorem head_size (m n : Nat) : (headBytes m n).size = if n < 24 then 1 else if n < 256 then 2 else if n < 65536 then 3 else if n < 2^32 then 5 else 9 := by
  have two : ∀ (x : UInt8) (w : Nat), (ByteArray.empty.push x ++ bigEndian w n).size = 1 + w := fun x w => by
    rw [ByteArray.size_append, bigEndian_size]; rfl
  unfold headBytes
  by_cases h0 : n < 24
  · simp only [h0, ↓reduceIte]; rfl
  by_cases h1 : n < 256
  · simp only [h0, h1, ↓reduceIte, two]
  by_cases h2 : n < 65536
  · simp only [h0, h1, h2, ↓reduceIte, two]
  by_cases h3 : n < 2^32 <;> simp only [h0, h1, h2, h3, ↓reduceIte, two]

theorem numberBytes_inj {a b : Nat} (h : numberBytes a = numberBytes b) : a = b := by
  have cons (m n : Nat) : headBytes m n = headBytes m n ++ ByteArray.empty := (ByteArray.append_empty).symm
  unfold numberBytes at h
  split at h <;> split at h
  · rename_i ha hb
    rw [cons 0 a, cons 0 b] at h
    exact (head_inj (by decide) (by decide) ha hb h).2.1
  · rename_i ha _
    rw [cons 0 a] at h
    exact absurd (head_inj (by decide) (by decide) ha (by decide) h).1 (by decide)
  · rename_i _ hb
    rw [cons 0 b] at h
    exact absurd (head_inj (by decide) (by decide) (by decide) hb h).1 (by decide)
  · have rest := (head_inj (by decide) (by decide) (by decide) (by decide) h).2.2
    generalize wa : a.log2 / 8 + 1 = w at rest
    generalize wb : b.log2 / 8 + 1 = w' at rest
    have size := congrArg ByteArray.size rest
    simp only [ByteArray.size_append, head_size, bigEndian_size] at size
    have e : w = w' := by
      repeat' split at size
      all_goals omega
    subst e
    have digits := congrArg fromBigEndian (split_bytes rest rfl).2
    have fits : ∀ n : Nat, n.log2 / 8 + 1 = w → n < 256 ^ w := fun n hn => by
      have := Nat.lt_log2_self (n := n)
      refine Nat.lt_of_lt_of_le this ?_
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rwa [fromBigEndian_bigEndian, fromBigEndian_bigEndian, Nat.mod_eq_of_lt (fits a wa), Nat.mod_eq_of_lt (fits b wb)] at digits

private theorem number_no_bytes {n : Nat} {b : ByteArray} (small : b.size ≤ pieceBytes) : numberBytes n ≠ headBytes 2 b.size ++ b := by
  intro h
  have lt : b.size < 2 ^ 64 := by simp only [pieceBytes] at small; omega
  unfold numberBytes at h
  split at h
  · rename_i hn
    rw [← ByteArray.append_empty (b := headBytes 0 n)] at h
    exact absurd (head_inj (by decide) (by decide) hn lt h).1 (by decide)
  · exact absurd (head_inj (by decide) (by decide) (by decide) lt h).1 (by decide)

theorem _root_.ChronologLedger.Cell.val_inj {a b : Cell} (h : a.val = b.val) : a = b := by
  have plain : ∀ {x y : ByteArray}, x.size ≤ pieceBytes → y.size ≤ pieceBytes → headBytes 2 x.size ++ x = headBytes 2 y.size ++ y → x = y := fun hx hy h =>
    (head_inj (m := 2) (m' := 2) (by decide) (by decide) (by simp only [pieceBytes] at hx; omega) (by simp only [pieceBytes] at hy; omega) h).2.2
  cases a with
  | bytes x => cases b with
    | bytes y =>
      unfold Cell.val at h
      simp only at h
      split at h <;> split at h
      · rename_i hx hy; rw [plain hx hy (Val.plain.inj h)]
      · cases h
      · cases h
      · rw [(Val.long.inj h).2]
    | amount n =>
      unfold Cell.val at h
      simp only at h
      split at h
      · rename_i hx; exact absurd (Val.plain.inj h).symm (number_no_bytes hx)
      · cases h
  | amount m => cases b with
    | bytes y =>
      unfold Cell.val at h
      simp only at h
      split at h
      · rename_i hy; exact absurd (Val.plain.inj h) (number_no_bytes hy)
      · cases h
    | amount n => rw [numberBytes_inj (Val.plain.inj h)]

theorem _root_.ChronologLedger.Cell.val_leaf (c : Cell) : (∃ b, c.val = .plain b) ∨ ∃ b, c.val = .long .bytes b := by
  cases c with
  | bytes b =>
    unfold Cell.val
    simp only
    split
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  | amount n => exact .inl ⟨_, rfl⟩

/-- Whatever has the tree of a row is that row. -/
theorem cell_told {c : Cell} {v : Val} {t : Tree} (hv : treeOf hash v none = .ok t) (hc : treeOf hash c.val none = .ok t) : v = c.val := by
  have top : ∀ {kind : Kind} {n : Nat} {root t : Tree}, closeTop kind n root = .ok t → t = .top kind n root := fun h => by
    unfold closeTop at h; split at h <;> cases h; rfl
  have inside : ∀ {t : Tree}, (∃ xs, treeOf hash (.list xs) none = .ok t) ∨ (∃ kvs, treeOf hash (.map kvs) none = .ok t) →
      ∃ kind n root, t = .top kind n root ∧ kind ≠ .bytes := by
    rintro t (⟨xs, h⟩ | ⟨kvs, h⟩)
    · simp only [treeOf] at h
      obtain ⟨_, _, h⟩ := bind_eq h
      obtain ⟨u, hu, h⟩ := bind_eq h
      cases h; exact ⟨_, _, _, top hu, by decide⟩
    · simp only [treeOf] at h
      obtain ⟨_, _, h⟩ := bind_eq h
      obtain ⟨_, _, h⟩ := bind_eq h
      obtain ⟨u, hu, h⟩ := bind_eq h
      cases h; exact ⟨_, _, _, top hu, by decide⟩
  rcases c.val_leaf with ⟨b, e⟩ | ⟨b, e⟩ <;> rw [e] at hc ⊢
  · simp only [treeOf, cover] at hc
    cases hc
    cases v with
    | plain a => simp only [treeOf, cover] at hv; rw [Tree.value.inj (Except.ok.inj hv)]
    | long k a => cases long_tree hv
    | list xs => obtain ⟨_, _, _, e, _⟩ := inside (.inl ⟨xs, hv⟩); cases e
    | map kvs => obtain ⟨_, _, _, e, _⟩ := inside (.inr ⟨kvs, hv⟩); cases e
  · cases v with
    | plain a => simp only [treeOf, cover] at hv; cases hv; cases long_tree hc
    | long k a => obtain ⟨rfl, rfl⟩ := long_inj hv hc; rfl
    | list xs => obtain ⟨_, _, _, e, no⟩ := inside (.inl ⟨xs, hv⟩); cases e.symm.trans (long_tree hc); exact absurd rfl no
    | map kvs => obtain ⟨_, _, _, e, no⟩ := inside (.inr ⟨kvs, hv⟩); cases e.symm.trans (long_tree hc); exact absurd rfl no

/-! ## What stands at a path of a value -/

/-- What a value has one step on. -/
def Val.member (step : ByteArray) : Val → Option Val
  | .map kvs => lookup step kvs
  | .list xs => (stepIndex step).bind (xs[·]?)
  | _ => none
def Val.at : Val → List ByteArray → Option Val
  | v, [] => some v
  | v, step :: rest => (v.member step).bind (·.at rest)

mutual
/-- The steps of all maps in a value. -/
def Val.steps : Val → List ByteArray
  | .plain _ | .long _ _ => []
  | .list xs => itemSteps xs
  | .map kvs => memberSteps kvs
def itemSteps : List Val → List ByteArray
  | [] => []
  | v :: vs => v.steps ++ itemSteps vs
def memberSteps : List (ByteArray × Val) → List ByteArray
  | [] => []
  | (k, v) :: kvs => k :: (v.steps ++ memberSteps kvs)
end

theorem memberSteps_in {k : ByteArray} {v : Val} : ∀ {kvs : List (ByteArray × Val)}, (k, v) ∈ kvs → k ∈ memberSteps kvs ∧ ∀ x ∈ v.steps, x ∈ memberSteps kvs
  | (k', v') :: kvs, m => by
    simp only [memberSteps, List.mem_cons, List.mem_append]
    rcases List.mem_cons.mp m with e | m
    · cases e; exact ⟨.inl rfl, fun x hx => .inr (.inl hx)⟩
    · have := memberSteps_in m
      exact ⟨.inr (.inr this.1), fun x hx => .inr (.inr (this.2 x hx))⟩
theorem itemSteps_in {v : Val} : ∀ {xs : List Val}, v ∈ xs → ∀ x ∈ v.steps, x ∈ itemSteps xs
  | v' :: xs, m, x, hx => by
    simp only [itemSteps, List.mem_append]
    rcases List.mem_cons.mp m with rfl | m
    · exact .inl hx
    · exact .inr (itemSteps_in m x hx)

theorem lookup_member {α : Type} {p : ByteArray} : ∀ {xs : List (ByteArray × α)} {x : α}, lookup p xs = some x → (p, x) ∈ xs
  | [], _, h => by cases h
  | (q, y) :: xs, x, h => by
    simp only [lookup] at h
    split at h
    · rename_i e; cases h; cases e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_member h)

theorem Val.member_steps {v w : Val} {step : ByteArray} (h : v.member step = some w) : ∀ x ∈ w.steps, x ∈ v.steps := by
  cases v with
  | map kvs => exact (memberSteps_in (lookup_member h)).2
  | list xs =>
    simp only [Val.member] at h
    obtain ⟨i, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact itemSteps_in (List.mem_of_getElem? h)
  | _ => cases h

theorem itemsOf_get {xs : List Val} : ∀ {i : Nat} {ts : List Tree}, itemsOf hash xs i none = .ok ts →
    ts.length = xs.length ∧ ∀ (j : Nat) (hj : j < xs.length) (hj' : j < ts.length), treeOf hash xs[j] none = .ok ts[j] := by
  induction xs with
  | nil => intro i ts h; simp only [itemsOf] at h; cases h; exact ⟨rfl, fun j hj => absurd hj (by simp)⟩
  | cons v vs ih =>
    intro i ts h
    simp only [itemsOf] at h
    obtain ⟨t, ht, h⟩ := bind_eq h
    obtain ⟨rest, hr, h⟩ := bind_eq h
    cases h
    obtain ⟨len, all⟩ := ih hr
    refine ⟨by simp [len], fun j hj hj' => ?_⟩
    cases j with
    | zero => exact ht
    | succ j => simpa using all j (by simpa using hj) (by simpa using hj')

/-- What is built of a value has at a step just what is built of what the value has there. -/
theorem member_of_value (wide : ∀ b, (hash b).size = 32) {v : Val} {t : Tree} (h : treeOf hash v none = .ok t) (step : ByteArray)
    (apart : ∀ k ∈ v.steps, hash (.key k) = hash (.key step) → k = step) :
    (v.member step = none ∧ t.member hash step = .ok none) ∨
    ∃ w u, v.member step = some w ∧ t.member hash step = .ok (some u) ∧ treeOf hash w none = .ok u := by
  cases v with
  | plain b => simp only [treeOf, cover] at h; cases h; exact .inl ⟨rfl, rfl⟩
  | long k b =>
    have := long_tree h
    subst this
    refine .inl ⟨rfl, ?_⟩
    have : k = .text ∨ k = .bytes := by
      simp only [treeOf] at h
      obtain ⟨u, hu, _⟩ := bind_eq h
      unfold longTree at hu
      split at hu
      · cases hu
      · rename_i no; exact Classical.not_not.mp fun k => no (.inl k)
    rcases this with rfl | rfl <;> rfl
  | list xs =>
    simp only [treeOf] at h
    obtain ⟨items, hi, h⟩ := bind_eq h
    obtain ⟨u, hu, h⟩ := bind_eq h
    cases h
    unfold closeTop at hu
    split at hu <;> cases hu
    obtain ⟨len, all⟩ := itemsOf_get hi
    simp only [Tree.member, Tree.bare, bareMember, Val.member]
    cases stepIndex step with
    | none => exact .inl ⟨rfl, rfl⟩
    | some i =>
      by_cases inside : i < items.length
      · have inside' : i < xs.length := len ▸ inside
        refine .inr ⟨xs[i], items[i], by simp [inside'], ?_, all i inside' inside⟩
        simp only [inside, ↓reduceIte, listOf_get (depth items.length) inside (depth_enough _), Except.map]
      · exact .inl ⟨by simp; omega, by simp only [inside, ↓reduceIte]⟩
  | map kvs =>
    obtain ⟨x, hx, yes, no, once⟩ := member_built wide h step
    cases x with
    | none =>
      refine .inl ⟨lookup_none.mpr fun m => ?_, hx⟩
      obtain ⟨⟨k, w⟩, there, rfl⟩ := List.mem_map.mp m
      exact no rfl k w there rfl
    | some u =>
      obtain ⟨k, w, m, same, built⟩ := yes u rfl
      have is := apart k (memberSteps_in m).1 same
      subst is
      refine .inr ⟨w, u, ?_, hx, built⟩
      show lookup k kvs = some w
      cases e : lookup k kvs with
      | none => exact absurd (List.mem_map_of_mem (f := Prod.fst) m) (lookup_none.mp e)
      | some w' =>
        have := once_same once (lookup_member e) m rfl
        cases this; rfl

theorem whole_opened {t : Tree} (h : t.whole = true) : t.opened = .ok t := by
  cases t <;> first | rfl | (simp [Tree.whole] at h)

/-- **What is built of a value has at each path what is built of what the value has there**, and nothing where that has nothing. -/
theorem at_built (wide : ∀ b, (hash b).size = 32) (path : List ByteArray) : ∀ {v : Val} {t : Tree}, treeOf hash v none = .ok t →
    (∀ k ∈ v.steps, ∀ step ∈ path, hash (.key k) = hash (.key step) → k = step) →
    (v.at path = none ∧ t.at hash path = .ok none) ∨ ∃ w u, v.at path = some w ∧ t.at hash path = .ok (some u) ∧ treeOf hash w none = .ok u := by
  induction path with
  | nil =>
    intro v t h _
    exact .inr ⟨v, t, rfl, by simp only [Tree.at, whole_opened (treeOf_keeps wide v h).2, Except.map], h⟩
  | cons step rest ih =>
    intro v t h apart
    rcases member_of_value wide h step (fun k hk => apart k hk step List.mem_cons_self) with ⟨a, b⟩ | ⟨w, u, a, b, built⟩
    · exact .inl ⟨by simp only [Val.at, a, Option.bind_none], by simp only [Tree.at, b, bind, Except.bind]⟩
    · have := ih built fun k hk s hs => apart k (Val.member_steps a k hk) s (List.mem_cons_of_mem _ hs)
      simpa only [Val.at, a, Option.bind_some, Tree.at, b, bind, Except.bind] using this

theorem at_blocks : ∀ {path : List ByteArray} {t u : Tree}, t.at hash path = .ok (some u) → ∀ x ∈ u.blocks hash, x ∈ t.blocks hash
  | [], t, u, h => by
    simp only [Tree.at] at h
    obtain ⟨w, hw, e⟩ := map_eq h
    cases e
    have : t = u := by cases t <;> cases hw <;> rfl
    exact this ▸ fun _ => id
  | step :: rest, t, u, h => by
    simp only [Tree.at] at h
    obtain ⟨x, hx, h⟩ := bind_eq h
    cases x with
    | none => cases h
    | some next => exact fun x hx' => member_blocks hx x (at_blocks h x hx')

/-! ## Rows and the value they make -/

theorem mem_below {rows : StateRows} {step : ByteArray} {rest : List ByteArray} {c : Cell} : (rest, c) ∈ rowsBelow step rows ↔ (step :: rest, c) ∈ rows := by
  unfold rowsBelow
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨path, cell⟩, m, h⟩
    cases path with
    | nil => cases h
    | cons first more =>
      simp only at h
      split at h
      · rename_i e; cases h; subst e; exact m
      · cases h
  · intro m; exact ⟨_, m, by simp⟩

theorem lookup_each {α : Type} (g : ByteArray → α) (step : ByteArray) (xs : List ByteArray) : lookup step (xs.map fun x => (x, g x)) = if step ∈ xs then some (g step) else none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, lookup, ih, List.mem_cons]
    by_cases e : x = step
    · simp [e]
    · simp [e, Ne.symm e]

/-- At the path of a row is that row and at any other none, however many steps the paths have. -/
theorem nest_at (depth : Nat) : ∀ {rows : StateRows}, (∀ r ∈ rows, r.1 ≠ [] ∧ r.1.length ≤ depth) → (∀ r ∈ rows, ∀ q ∈ rows, r.1 <+: q.1 → r = q) →
    ∀ {path : List ByteArray}, path ≠ [] → ∀ c : Cell, (nest depth rows).at path = some c.val ↔ (path, c) ∈ rows := by
  have leaf : ∀ (c : Cell) (s : ByteArray), c.val.member s = none := fun c s => by
    rcases c.val_leaf with ⟨b, e⟩ | ⟨b, e⟩ <;> rw [e] <;> rfl
  have map : ∀ d rows, ∃ kvs, nest d rows = .map kvs := fun d rows => by cases d <;> exact ⟨_, rfl⟩
  induction depth with
  | zero =>
    intro rows steps _ path some_ c
    have : (path, c) ∉ rows := fun m => by
      have := steps _ m
      exact this.1 (List.length_eq_zero_iff.mp (Nat.le_zero.mp this.2))
    cases path with
    | nil => exact absurd rfl some_
    | cons s rest => simp [nest, Val.at, Val.member, lookup, this]
  | succ depth ih =>
    intro rows steps apart path some_ c
    cases path with
    | nil => exact absurd rfl some_
    | cons s rest =>
    simp only [nest, Val.at, Val.member, lookup_each, List.mem_eraseDups]
    rcases Decidable.em (s ∈ rows.filterMap (·.1.head?)) with there | there
    rotate_left
    · simp only [there, ↓reduceIte, Option.bind_none, reduceCtorEq, false_iff]
      exact fun m => there (List.mem_filterMap.mpr ⟨_, m, rfl⟩)
    simp only [there, ↓reduceIte, Option.bind_some]
    cases e : ends (rowsBelow s rows) with
    | some cell =>
      obtain ⟨⟨p, cell'⟩, found, same⟩ := Option.map_eq_some_iff.mp e
      cases same
      have empty := List.find?_some found
      have mem := List.mem_of_find?_eq_some found
      cases p with
      | cons => simp at empty
      | nil =>
      have mem := mem_below.mp mem
      cases rest with
      | nil =>
        simp only [Val.at, Option.some.injEq]
        constructor
        · intro h; rw [← Cell.val_inj h]; exact mem
        · intro m; cases apart _ mem _ m (List.prefix_refl _); rfl
      | cons t rest =>
        simp only [Val.at, leaf, Option.bind_none, reduceCtorEq, false_iff]
        intro m
        have := apart _ mem _ m (by simp)
        cases this
    | none =>
      have none_ : ∀ c, ([], c) ∉ rowsBelow s rows := fun c m => by
        have := List.find?_eq_none.mp (Option.map_eq_none_iff.mp e) _ m
        simp at this
      cases rest with
      | nil =>
        obtain ⟨kvs, e⟩ := map depth (rowsBelow s rows)
        simp only [Val.at, e, Option.some.injEq]
        constructor
        · intro h; rcases c.val_leaf with ⟨b, e⟩ | ⟨b, e⟩ <;> rw [e] at h <;> cases h
        · intro m; exact absurd (mem_below.mpr m) (none_ c)
      | cons t rest =>
        refine (ih (rows := rowsBelow s rows) (fun r m => ?_) (fun r m q n pre => ?_) (by simp) c).trans mem_below
        · obtain ⟨p, d⟩ := r
          have := (steps _ (mem_below.mp m)).2
          refine ⟨fun e => ?_, by simpa using this⟩
          simp only at e
          subst e
          exact none_ d m
        · obtain ⟨p, d⟩ := r; obtain ⟨p', d'⟩ := q
          have := apart _ (mem_below.mp m) _ (mem_below.mp n) (by simpa using pre)
          cases this; rfl

theorem row_at {rows : StateRows} (laid : Laid rows) {path : List ByteArray} (some_ : path ≠ []) {value : Option Cell} (h : (stateOf rows).at path = value.map Cell.val) : RowIs rows path value := by
  cases value with
  | some c => exact (nest_at maxRowDepth laid.steps laid.apart some_ c).mp h
  | none =>
    intro m
    obtain ⟨⟨_, c⟩, there, rfl⟩ := List.mem_map.mp m
    cases ((nest_at maxRowDepth laid.steps laid.apart some_ c).mpr there).symm.trans h

/-! ## A row and its path -/

/-- What a witness must show for a row: at its path is the tree of `value`, or there is nothing. -/
def showsRow (root : Digest32) (witness : ByteArray) (limits : WitnessLimits) (path : List ByteArray) (value : Option Cell) : Read Tree := do
  let w ← openWitness root witness limits
  match ← w.at blake path, value with
  | none, none => return w
  | some shown, some c =>
    if shown.digest blake = (← treeOf blake c.val none).digest blake then return w else throw (.witness "another row")
  | _, _ => throw (.witness "another row")

/-- Steps, each hashed for its place in the tree. -/
def stepInputs (steps : List ByteArray) : List (Use × ByteArray) := steps.map (Use.key, ·)
def rowInputs : Option Cell → List (Use × ByteArray)
  | some c => match treeOf blake c.val none with
    | .ok t => t.inputs
    | .error _ => []
  | none => []

theorem NoCollision.less {xs ys : List (Use × ByteArray)} (apart : NoCollision ys) (sub : ∀ x ∈ xs, x ∈ ys) : NoCollision xs :=
  ⟨fun x hx y hy => apart.apart x (sub x hx) y (sub y hy), fun x hx => apart.notEmpty x (sub x hx)⟩
theorem NoCollision.step {steps : List ByteArray} (apart : NoCollision (stepInputs steps)) {a b : ByteArray} (ha : a ∈ steps) (hb : b ∈ steps)
    (e : blake (.key a) = blake (.key b)) : a = b := (Prod.mk.inj (apart.apart _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) e)).2

/-- What a witness shows at a path is what every state with this root has there. -/
theorem value_sound {root : Digest32} {witness : ByteArray} {limits : WitnessLimits} {path : List ByteArray} {value : Option Cell} {w t : Tree} {v : Val}
    (shown : showsRow root witness limits path value = .ok w) (built : treeOf blake v none = .ok t) (rooted : t.digest blake = root)
    (apart : NoCollision (w.inputs ++ t.inputs ++ rowInputs value ++ stepInputs (v.steps ++ path))) : v.at path = value.map Cell.val := by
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
  have whole := treeOf_keeps (s := none) blake_size v built
  obtain ⟨u, hw, ht⟩ := merge_good gw whole.good (rw_.trans rooted.symm) ((apart.less fun x hx => by simp only [List.mem_append] at hx ⊢; exact .inl (.inl hx)).nodes gw whole.good)
  cases ht.of_whole whole.2
  have there := at_shows path hw
  rw [read] at there
  obtain ⟨y, have_, found⟩ := there
  have steps : NoCollision (stepInputs (v.steps ++ path)) := apart.less fun x hx => List.mem_append_right _ hx
  rcases at_built blake_size path built (fun k hk s hs => steps.step (List.mem_append_left _ hk) (List.mem_append_right _ hs)) with ⟨no, at_⟩ | ⟨v', u, is, at_, hv⟩
  · cases at_.symm.trans have_
    obtain ⟨found, _⟩ := found
    cases found
    cases value with
    | some v => cases shown
    | none => exact no
  · cases at_.symm.trans have_
    obtain ⟨found, _⟩ := found
    cases found with
    | some part =>
    cases value with
    | none => cases shown
    | some c =>
      obtain ⟨row, hrow, shown⟩ := bind_eq shown
      split at shown
      · rename_i same
        have g1 := treeOf_keeps (s := none) blake_size _ hv
        have g2 := treeOf_keeps (s := none) blake_size _ hrow
        have equal : u = row := by
          refine one_root_one_state g1.good g2.good g1.2 g2.2 (part.digest.symm.trans same) (apart.less fun x hx => ?_)
          simp only [List.mem_append] at hx ⊢
          rcases hx with hx | hx
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact .inl (.inl (.inr (List.mem_map_of_mem (f := Block.bytes) (at_blocks at_ y hy))))
          · refine .inl (.inr ?_)
            simp only [rowInputs, hrow]; exact hx
        subst equal
        rw [is, cell_told hv hrow]; rfl
      · cases shown

/-- **A row a witness shows is a row of the state**, and one it shows to be missing is missing, in all states of rows with this root. -/
theorem row_sound {root : Digest32} {witness : ByteArray} {limits : WitnessLimits} {path : List ByteArray} {value : Option Cell} {w t : Tree} {rows : StateRows} (laid : Laid rows) (some_ : path ≠ [])
    (shown : showsRow root witness limits path value = .ok w) (built : treeOf blake (stateOf rows) none = .ok t) (rooted : t.digest blake = root)
    (apart : NoCollision (w.inputs ++ t.inputs ++ rowInputs value ++ stepInputs ((stateOf rows).steps ++ path))) : RowIs rows path value :=
  row_at laid some_ (value_sound shown built rooted apart)

/-! ## One root, one ledger -/

/-- **States with one root have the same rows.** -/
theorem one_root_one_ledger {a b : StateRows} (la : Laid a) (lb : Laid b) {t u : Tree} (ha : treeOf blake (stateOf a) none = .ok t) (hb : treeOf blake (stateOf b) none = .ok u)
    (same : t.digest blake = u.digest blake) {path : List ByteArray} (some_ : path ≠ []) (apart : NoCollision (t.inputs ++ u.inputs ++ stepInputs ((stateOf a).steps ++ (stateOf b).steps ++ path)))
    (value : Option Cell) : RowIs a path value ↔ RowIs b path value := by
  have ga := treeOf_keeps (s := none) blake_size _ ha
  have gb := treeOf_keeps (s := none) blake_size _ hb
  cases one_root_one_state ga.good gb.good ga.2 gb.2 same (apart.less fun x hx => List.mem_append_left _ hx)
  have steps : NoCollision (stepInputs ((stateOf a).steps ++ (stateOf b).steps ++ path)) := apart.less fun x hx => List.mem_append_right _ hx
  have moves : ∀ {a b : StateRows}, Laid a → Laid b → treeOf blake (stateOf a) none = .ok t → treeOf blake (stateOf b) none = .ok t →
      NoCollision (stepInputs ((stateOf a).steps ++ path)) → NoCollision (stepInputs ((stateOf b).steps ++ path)) → ∀ c, (path, c) ∈ a → (path, c) ∈ b := by
    intro a b la lb ha hb na nb c m
    have there := (nest_at maxRowDepth la.steps la.apart some_ c).mpr m
    refine (nest_at maxRowDepth lb.steps lb.apart some_ c).mp ?_
    rcases at_built blake_size path ha (fun k hk s hs => na.step (List.mem_append_left _ hk) (List.mem_append_right _ hs)) with ⟨no, _⟩ | ⟨v, u, is, at_, hv⟩
    · cases there.symm.trans no
    cases there.symm.trans is
    rcases at_built blake_size path hb (fun k hk s hs => nb.step (List.mem_append_left _ hk) (List.mem_append_right _ hs)) with ⟨_, no⟩ | ⟨v, u', is', at', hv'⟩
    · cases at_.symm.trans no
    cases at_.symm.trans at'
    exact is'.trans (congrArg some (cell_told hv' hv))
  have na : NoCollision (stepInputs ((stateOf a).steps ++ path)) := steps.less fun x hx => by
    simp only [stepInputs, List.map_append, List.mem_append] at hx ⊢; rcases hx with h | h <;> simp [h]
  have nb : NoCollision (stepInputs ((stateOf b).steps ++ path)) := steps.less fun x hx => by
    simp only [stepInputs, List.map_append, List.mem_append] at hx ⊢; rcases hx with h | h <;> simp [h]
  have ab := moves la lb ha hb na nb
  have ba := moves lb la hb ha nb na
  cases value with
  | some c => exact ⟨ab c, ba c⟩
  | none =>
    refine ⟨fun no m => ?_, fun no m => ?_⟩ <;> obtain ⟨⟨_, c⟩, there, rfl⟩ := List.mem_map.mp m
    · exact no (List.mem_map_of_mem (f := Prod.fst) (ba c there))
    · exact no (List.mem_map_of_mem (f := Prod.fst) (ab c there))

/-! ## The commitment -/

/-- What a reader's refusal is called where only that it refused matters. -/
def Err.text : Err → String
  | .missing _ => "tree:missing"
  | .witness _ => "tree:witness"
  | .edit _ => "tree:edit"
  | .value _ => "tree:value"

/-- The state tree of the rows, for witnesses within `limits`. -/
def commitment (limits : WitnessLimits) : Commitment where
  rootOf rows := if Laid rows then ((treeOf blake (stateOf rows) none).map (·.digest blake)).mapError Err.text else .error "state:places"
  shows root path value witness := ((showsRow root witness limits path value).map fun _ => ()).mapError Err.text

/-- All that is hashed when a witness is checked for a row, and for the tree of the rows. -/
def rowHashed (limits : WitnessLimits) (rows : StateRows) (root : Digest32) (path : List ByteArray) (value : Option Cell) (witness : ByteArray) : List (Use × ByteArray) :=
  (match showsRow root witness limits path value with
    | .ok w => w.inputs
    | .error _ => []) ++
  (match treeOf blake (stateOf rows) none with
    | .ok t => t.inputs
    | .error _ => []) ++ rowInputs value ++ stepInputs ((stateOf rows).steps ++ path)

/-- **The state tree is a commitment that can be believed**: what its check accepts is so in every state with that root, unless two
    of the things hashed for them have one hash. -/
def sound (limits : WitnessLimits) : (commitment limits).Sound where
  Apart rows root path value witness := NoCollision (rowHashed limits rows root path value witness)
  sound {rows root path value witness} some_ h is apart := by
    simp only [commitment] at h is
    by_cases laid : Laid rows
    case neg => rw [ite_eq_right laid] at is; cases is
    rw [ite_eq_left laid] at is
    cases shown : showsRow root witness limits path value with
    | error => rw [shown] at h; cases h
    | ok w =>
      cases built : treeOf blake (stateOf rows) none with
      | error => rw [built] at is; cases is
      | ok t =>
        rw [built] at is
        refine row_sound laid some_ shown built (Except.ok.inj is) ?_
        simpa only [rowHashed, shown, built] using apart

end ChronologLedger.StateTree

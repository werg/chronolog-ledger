import ChronologLedger.StateTreeSound

/-!
# A private state is the public one with blinds

`Tree.veiled` puts a blind over each place of a public state. To edit the private state is the same as to edit the
public one and then put the blinds on (`veiled_edited`): the same root, or a refusal for the same reason. So all that
is proved of public states carries over. It holds for any secrets, however they were made, as long as those the edit
was given are the state's at every place. Without them the edit is refused (`other_secret_refused`).
-/

namespace ChronologLedger.StateTree

variable {hash : Hash}

/-! ## Something done to each entry, and to each item -/

/-- A map's part with its values changed one by one. -/
def Tree.mapVals (f : Digest32 → Tree → Tree) : Tree → Tree
  | .leaf p v => .leaf p (f p v)
  | .inner l r => .inner (l.mapVals f) (r.mapVals f)
  | t => t
/-- A list's part, so many levels high, whose first item has the number `start`, with its items changed one by one. -/
def Tree.listVals (f : Nat → Tree → Tree) : Nat → Nat → Tree → Tree
  | 0, start, t => f start t
  | _ + 1, _, .blank n => .blank n
  | level + 1, start, .pair l r => .pair (l.listVals f level start) (r.listVals f level (start + 2 ^ level))
  | _ + 1, _, t => t

section
variable (f : Digest32 → Tree → Tree)

abbrev onEntry (e : Digest32 × Tree) : Digest32 × Tree := (e.1, f e.1 e.2)
abbrev onChange (c : Change) : Change := (c.1, c.2.map (f c.1))

theorem mapGet_vals (p : Digest32) (t : Tree) : ∀ d, mapGet p d (t.mapVals f) = (mapGet p d t).map (Option.map (f p)) := by
  induction t with
  | leaf q v =>
    intro d
    simp only [Tree.mapVals, mapGet, Except.map]
    split
    · subst q; rfl
    · rfl
  | inner l r hl hr =>
    intro d
    simp only [Tree.mapVals, mapGet]
    split
    · exact hr _
    · exact hl _
  | _ => intro _; rfl

theorem join_vals (l r : Tree) : join (l.mapVals f) (r.mapVals f) = (join l r).map (Tree.mapVals f) := by
  cases l <;> cases r <;> rfl

theorem bind_map {α β γ : Type} (x : Read α) (g : α → β) (k : β → Read γ) : (x.map g >>= k) = x >>= fun a => k (g a) := by cases x <;> rfl
theorem map_bind {α β γ : Type} (x : Read α) (k : α → Read β) (g : β → γ) : (x >>= k).map g = x >>= fun a => (k a).map g := by cases x <;> rfl

theorem filter_onEntry (keep : Digest32 → Bool) (es : List (Digest32 × Tree)) : (es.map (onEntry f)).filter (fun e => keep e.1) = (es.filter fun e => keep e.1).map (onEntry f) := by
  rw [List.filter_map]; rfl
theorem filter_onChange (keep : Digest32 → Bool) (cs : List Change) : (cs.map (onChange f)).filter (fun e => keep e.1) = (cs.filter fun e => keep e.1).map (onChange f) := by
  rw [List.filter_map]; rfl

theorem mapOf_vals (room : Nat) : ∀ (d : Nat) (es : List (Digest32 × Tree)), mapOf room d (es.map (onEntry f)) = (mapOf room d es).map (Tree.mapVals f) := by
  induction room with
  | zero =>
    intro d es
    match es with
    | [] | [_] | _ :: _ :: _ => rfl
  | succ room ih =>
    intro d es
    match es with
    | [] | [_] => rfl
    | x :: y :: rest =>
      have two : (x :: y :: rest).map (onEntry f) = onEntry f x :: onEntry f y :: rest.map (onEntry f) := rfl
      rw [two]
      simp only [mapOf]
      rw [← two, filter_onEntry f (fun p => !turn p d), filter_onEntry f (fun p => turn p d), ih, ih]
      simp only [bind_map, map_bind, join_vals]

theorem setOnes_vals (cs : List Change) : setOnes (cs.map (onChange f)) = (setOnes cs).map (onEntry f) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨p, x⟩ := c
    unfold setOnes at *
    cases x <;> simp [ih]

theorem places_onChange (cs : List Change) : (cs.map (onChange f)).map Prod.fst = cs.map Prod.fst := by simp

theorem mapWith_vals (t : Tree) : ∀ (d : Nat) (cs : List Change), mapWith d (t.mapVals f) (cs.map (onChange f)) = (mapWith d t cs).map (Tree.mapVals f) := by
  induction t with
  | leaf p v =>
    intro d cs
    cases cs with
    | nil => rfl
    | cons c cs =>
      have := setOnes_vals f (c :: cs)
      have same := places_onChange f (c :: cs)
      simp only [List.map_cons] at this same
      simp only [Tree.mapVals, List.map_cons, mapWith, this, same]
      split
      · exact mapOf_vals f _ _ _
      · exact mapOf_vals f _ _ ((p, v) :: setOnes (c :: cs))
  | inner l r hl hr =>
    intro d cs
    cases cs with
    | nil => rfl
    | cons c cs =>
      have one : (c :: cs).map (onChange f) = onChange f c :: cs.map (onChange f) := rfl
      rw [one]
      simp only [Tree.mapVals, mapWith]
      rw [← one, filter_onChange f (fun p => !turn p d), filter_onChange f (fun p => turn p d), hl, hr]
      simp only [bind_map, map_bind, join_vals]
  | empty =>
    intro d cs
    cases cs with
    | nil => rfl
    | cons c cs =>
      have := setOnes_vals f (c :: cs)
      simp only [List.map_cons] at this
      simp only [Tree.mapVals, List.map_cons, mapWith, this]
      exact mapOf_vals f _ _ _
  | _ => intro d cs; cases cs <;> rfl

theorem countWith_vals (t : Tree) (cs : List Change) : ∀ n, countWith (t.mapVals f) n (cs.map (onChange f)) = countWith t n cs := by
  induction cs with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro n
    simp only [List.map_cons, countWith, mapGet_vals, bind_map, Option.isSome_map, ih]
end

section
variable (f : Nat → Tree → Tree)

/-- Items in a row, each with its number. -/
def mapFrom (f : Nat → Tree → Tree) : Nat → List Tree → List Tree
  | _, [] => []
  | i, t :: ts => f i t :: mapFrom f (i + 1) ts
theorem mapFrom_length : ∀ (i : Nat) (ts : List Tree), (mapFrom f i ts).length = ts.length
  | _, [] => rfl
  | i, _ :: ts => by simp [mapFrom, mapFrom_length (i + 1) ts]
theorem mapFrom_get : ∀ (ts : List Tree) (i j : Nat), (mapFrom f i ts)[j]? = ts[j]?.map (f (i + j))
  | [], _, _ => by simp [mapFrom]
  | t :: ts, i, 0 => rfl
  | t :: ts, i, j + 1 => by
    simp only [mapFrom, List.getElem?_cons_succ, mapFrom_get ts (i + 1) j]
    rw [Nat.add_assoc, Nat.add_comm 1 j]
theorem mapFrom_take (i n : Nat) (ts : List Tree) : (mapFrom f i ts).take n = mapFrom f i (ts.take n) := by
  refine List.ext_getElem? fun j => ?_
  rw [mapFrom_get, List.getElem?_take, List.getElem?_take, mapFrom_get]
  split <;> rfl
theorem mapFrom_drop (i n : Nat) (ts : List Tree) : (mapFrom f i ts).drop n = mapFrom f (i + n) (ts.drop n) := by
  refine List.ext_getElem? fun j => ?_
  rw [mapFrom_get, List.getElem?_drop, List.getElem?_drop, mapFrom_get, Nat.add_assoc]

theorem listGet_vals (level : Nat) : ∀ (t : Tree) (start i : Nat), i < 2 ^ level → listGet level (t.listVals f level start) i = (listGet level t i).map (f (start + i)) := by
  induction level with
  | zero => intro t start i lt; rw [show i = 0 by simpa using lt]; rfl
  | succ level ih =>
    intro t start i lt
    have two := two_pow level
    cases t with
    | pair l r =>
      simp only [Tree.listVals, listGet]
      split
      · exact ih _ _ _ ‹_›
      · rw [ih _ _ _ (by omega)]
        congr 2; omega
    | _ => rfl

/-- What an empty place is left as. -/
def Leaves (f : Nat → Tree → Tree) : Prop := ∀ i n, f i (.blank n) = .blank n

variable {f}

theorem blank_vals (hf : Leaves f) (level start n : Nat) : (Tree.blank n).listVals f level start = .blank n := by
  cases level with
  | zero => exact hf _ _
  | succ => rfl

theorem listOf_vals (hf : Leaves f) (level : Nat) : ∀ (ts : List Tree) (start : Nat), ts.length ≤ 2 ^ level → listOf level (mapFrom f start ts) = (listOf level ts).listVals f level start := by
  induction level with
  | zero =>
    intro ts start most
    match ts, most with
    | [], _ => exact (hf _ _).symm
    | [t], _ => rfl
    | _ :: _ :: _, h => simp at h
  | succ level ih =>
    intro ts start most
    have two := two_pow level
    cases ts with
    | nil => rfl
    | cons t ts =>
      rw [listOf_succ level (xs := t :: ts) (by simp), listOf_succ level (by simp [mapFrom]), mapFrom_take, mapFrom_drop,
        ih _ _ (by rw [List.length_take]; omega), ih _ _ (by rw [List.length_drop]; omega)]
      rfl

abbrev onItem (f : Nat → Tree → Tree) (start : Nat) (c : Nat × Tree) : Nat × Tree := (c.1, f (start + c.1) c.2)

theorem listSet_vals (hf : Leaves f) (level : Nat) : ∀ (t : Tree) (start : Nat) (cs : List (Nat × Tree)), (∀ c ∈ cs, c.1 < 2 ^ level) →
    listSet level (t.listVals f level start) (cs.map (onItem f start)) = (listSet level t cs).map (Tree.listVals f level start) := by
  induction level with
  | zero =>
    intro t start cs low
    cases cs with
    | nil => rfl
    | cons c cs =>
      have : c.1 = 0 := by simpa using low c List.mem_cons_self
      simp only [List.map_cons, listSet, Except.map, Tree.listVals, this, Nat.add_zero]
  | succ level ih =>
    intro t start cs low
    have two := two_pow level
    cases e : cs with
    | nil => simp only [List.map_nil, listSet]; rfl
    | cons c rest =>
      rw [← e]
      have ne : cs ≠ [] := by simp [e]
      have ne' : cs.map (onItem f start) ≠ [] := by simp [e]
      have left : (cs.map (onItem f start)).filter (·.1 < 2 ^ level) = (cs.filter (·.1 < 2 ^ level)).map (onItem f start) := by rw [List.filter_map]; rfl
      have right : ((cs.map (onItem f start)).filter (2 ^ level ≤ ·.1)).map (fun c => (c.1 - 2 ^ level, c.2)) =
          ((cs.filter (2 ^ level ≤ ·.1)).map fun c => (c.1 - 2 ^ level, c.2)).map (onItem f (start + 2 ^ level)) := by
        rw [List.filter_map, List.map_map, List.map_map]
        refine List.map_congr_left fun c hc => ?_
        have : 2 ^ level ≤ c.1 := by simpa using (List.mem_filter.mp hc).2
        simp only [Function.comp]
        congr 2; omega
      have low1 : ∀ c ∈ cs.filter (·.1 < 2 ^ level), c.1 < 2 ^ level := fun c hc => by simpa using (List.mem_filter.mp hc).2
      have low2 : ∀ c ∈ (cs.filter (2 ^ level ≤ ·.1)).map fun c => (c.1 - 2 ^ level, c.2), c.1 < 2 ^ level := fun c hc => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
        have := low d (List.mem_filter.mp hd).1
        have := Nat.two_pow_pos level
        show d.1 - 2 ^ level < 2 ^ level
        omega
      cases t with
      | pair l r =>
        rw [listSet_pair _ ne, Tree.listVals, listSet_pair _ ne', left, right, ih _ _ _ low1, ih _ _ _ low2]
        simp only [bind_map, map_bind]
        rfl
      | blank n =>
        have both := fun start => blank_vals hf level start level
        rw [listSet_blank _ _ ne, Tree.listVals, listSet_blank _ _ ne', left, right]
        have a := ih (.blank level) start _ low1
        have b := ih (.blank level) (start + 2 ^ level) _ low2
        rw [both] at a b
        rw [a, b]
        simp only [bind_map, map_bind]
        rfl
      | _ => rw [e]; rfl

theorem listCut_vals (hf : Leaves f) (level : Nat) : ∀ (t : Tree) (start count : Nat), listCut level (t.listVals f level start) count = (listCut level t count).map (Tree.listVals f level start) := by
  induction level with
  | zero => intro _ _ _; rfl
  | succ level ih =>
    intro t start count
    unfold listCut
    split
    · rfl
    · cases t with
      | pair l r =>
        simp only [Tree.listVals]
        split
        · rw [ih]
          simp only [bind_map, map_bind]
          refine congrArg _ (funext fun _ => ?_)
          show _ = Except.ok (Tree.pair _ _)
          rw [blank_vals hf]
          rfl
        · rw [ih]
          simp only [bind_map, map_bind]
          rfl
      | _ => rfl

theorem listLower_vals (level n : Nat) : ∀ (t : Tree) (start : Nat), listLower n (t.listVals f (level + n) start) = (listLower n t).map (Tree.listVals f level start) := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro t start
    cases t with
    | pair l r => exact ih l start
    | _ => rfl

theorem listHigher_vals (hf : Leaves f) (level n : Nat) (t : Tree) (start : Nat) : listHigher level n (t.listVals f level start) = (listHigher level n t).listVals f (level + n) start := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc]
    simp only [listHigher, Tree.listVals, ih, blank_vals hf]

theorem listWith_vals (hf : Leaves f) (t : Tree) (before count : Nat) (cs : List (Nat × Tree)) :
    listWith (t.listVals f (depth before) 0) before count (cs.map (onItem f 0)) = (listWith t before count cs).map (Tree.listVals f (depth count) 0) := by
  unfold listWith
  have e1 : (cs.map (onItem f 0)).all (fun x => decide (x.1 < count)) = cs.all (fun x => decide (x.1 < count)) := by rw [List.all_map]; rfl
  have e2 : (cs.map (onItem f 0)).map Prod.fst = cs.map Prod.fst := by simp
  have e3 : ((cs.map (onItem f 0)).filter (before ≤ ·.1)).length = (cs.filter (before ≤ ·.1)).length := by rw [List.filter_map, List.length_map]; rfl
  simp only [e1, e2, e3]
  have need : ∀ {c : Prop} [Decidable c] {e : Err} {x : PUnit → Read Tree} {y : PUnit → Read Tree} {g : Tree → Tree}, (c → x ⟨⟩ = (y ⟨⟩).map g) →
      (if c then x ⟨⟩ else throw e >>= x) = (if c then y ⟨⟩ else throw e >>= y).map g := by
    intro c _ e x y g h
    split
    · exact h ‹_›
    · rfl
  refine need fun inside => need fun _ => need fun _ => ?_
  have low : ∀ c ∈ cs, c.1 < 2 ^ depth count := fun c hc => by
    have := List.all_eq_true.mp inside c hc
    have := depth_enough count
    simp only [decide_eq_true_eq] at *
    omega
  split
  · rename_i z
    subst z
    exact congrArg _ (hf _ _).symm
  · split
    · rename_i shorter
      obtain ⟨n, hn⟩ : ∃ n, depth before = depth count + n := ⟨depth before - depth count, by have := depth_mono (Nat.le_of_lt shorter); omega⟩
      rw [hn, Nat.add_sub_cancel_left, listLower_vals]
      simp only [bind_map, map_bind, listCut_vals hf, listSet_vals hf _ _ _ _ low]
    · obtain ⟨n, hn⟩ : ∃ n, depth count = depth before + n := ⟨depth count - depth before, by have := depth_mono (m := before) (n := count) (by omega); omega⟩
      rw [hn] at low ⊢
      rw [Nat.add_sub_cancel_left, listHigher_vals hf]
      exact listSet_vals hf _ _ _ _ low
end

/-! ## The blinds -/

/-- A secret for every place there could be. -/
abbrev AllSecrets := List Digest32 → Digest32
def AllSecrets.member (s : AllSecrets) (place : Digest32) : AllSecrets := fun way => s (place :: way)
def AllSecrets.item (s : AllSecrets) (index : Nat) : AllSecrets := s.member (itemPlace index)
/-- To an edit they are secrets like any. -/
def AllSecrets.given (s : AllSecrets) : Option Secrets := some fun way => some (s way)

theorem given_member (s : AllSecrets) (p : Digest32) : s.given.map (·.member p) = (s.member p).given := rfl
theorem given_item (s : AllSecrets) (i : Nat) : s.given.map (·.item i) = (s.item i).given := rfl

variable (hash)

/-- A blind over what stands at a place. -/
def over (s : AllSecrets) (t : Tree) : Tree := .blind (hash (.salt (s []) (t.digest hash))) t
theorem cover_over (s : AllSecrets) (t : Tree) : cover hash t s.given = .ok (over hash s t) := rfl

/-- Where one is in a state: at a place, in a map, or in a list so many levels up whose first item has this number. -/
inductive Spot where
  | place
  | map
  | list (level start : Nat)

/-- A part of a public state as it is in the private one with these secrets. -/
def Tree.veil : Tree → AllSecrets → Spot → Tree
  | .blank n, _, _ => .blank n
  | t, s, .list 0 start => t.veil (s.item start) .place
  | .pair l r, s, .list (level + 1) start => .pair (l.veil s (.list level start)) (r.veil s (.list level (start + 2 ^ level)))
  | .leaf p v, s, .map => .leaf p (v.veil (s.member p) .place)
  | .inner l r, s, .map => .inner (l.veil s .map) (r.veil s .map)
  | .top .map n root, s, .place => over hash s (.top .map n (root.veil s .map))
  | .top .list n root, s, .place => over hash s (.top .list n (root.veil s (.list (depth n) 0)))
  | .top k n root, s, .place => over hash s (.top k n root)
  | .value b, s, .place => over hash s (.value b)
  | .record b, s, .place => over hash s (.record b)
  | t, _, _ => t
termination_by t _ spot => (sizeOf t, match spot with | .list 0 _ => 1 | _ => 0)

/-- **The private form of a public state**, with these secrets: a blind over each place. -/
def Tree.veiled (t : Tree) (s : AllSecrets) : Tree := t.veil hash s .place

abbrev veilEntry (s : AllSecrets) (p : Digest32) (v : Tree) : Tree := v.veiled hash (s.member p)
abbrev veilItem (s : AllSecrets) (i : Nat) (v : Tree) : Tree := v.veiled hash (s.item i)

theorem veil_leaves (s : AllSecrets) : Leaves (veilItem hash s) := fun i n => by simp only [veilItem, Tree.veiled, Tree.veil]

theorem veil_map (s : AllSecrets) (t : Tree) : t.veil hash s .map = t.mapVals (veilEntry hash s) := by
  induction t with
  | leaf => simp only [Tree.veil, Tree.mapVals]; rfl
  | inner l r hl hr => simp only [Tree.veil, Tree.mapVals, hl, hr]
  | _ => simp only [Tree.veil, Tree.mapVals]

theorem veil_list (s : AllSecrets) (level : Nat) : ∀ (t : Tree) (start : Nat), t.veil hash s (.list level start) = t.listVals (veilItem hash s) level start := by
  induction level with
  | zero => intro t start; cases t <;> simp only [Tree.listVals, Tree.veil, veilItem, Tree.veiled]
  | succ level ih =>
    intro t start
    cases t with
    | pair l r => simp only [Tree.veil, Tree.listVals, ih]
    | _ => simp only [Tree.veil, Tree.listVals]

theorem veiled_map (s : AllSecrets) (n : Nat) (root : Tree) : (Tree.top .map n root).veiled hash s = over hash s (.top .map n (root.mapVals (veilEntry hash s))) := by
  simp only [Tree.veiled, Tree.veil, veil_map]
theorem veiled_list (s : AllSecrets) (n : Nat) (root : Tree) : (Tree.top .list n root).veiled hash s = over hash s (.top .list n (root.listVals (veilItem hash s) (depth n) 0)) := by
  simp only [Tree.veiled, Tree.veil, veil_list]
theorem veiled_long (s : AllSecrets) {k : Kind} (n : Nat) (root : Tree) (long : k = .text ∨ k = .bytes) : (Tree.top k n root).veiled hash s = over hash s (.top k n root) := by
  rcases long with rfl | rfl <;> simp only [Tree.veiled, Tree.veil]

variable {hash}

theorem closeTop_vals (k : Kind) (n : Nat) (g : Tree → Tree) (root : Tree) : closeTop k n (g root) = (closeTop k n root).map fun
    | .top k n root => .top k n (g root)
    | t => t := by
  unfold closeTop
  split <;> rfl

theorem close_map (s : AllSecrets) (n : Nat) (root : Tree) : (closeTop .map n (root.mapVals (veilEntry hash s)) >>= fun t => cover hash t s.given) =
    (closeTop .map n root >>= fun t => cover hash t none).map (·.veiled hash s) := by
  unfold closeTop
  split
  · exact congrArg _ (veiled_map hash s n root).symm
  · rfl
theorem close_list (s : AllSecrets) (n : Nat) (root : Tree) : (closeTop .list n (root.listVals (veilItem hash s) (depth n) 0) >>= fun t => cover hash t s.given) =
    (closeTop .list n root >>= fun t => cover hash t none).map (·.veiled hash s) := by
  unfold closeTop
  split
  · exact congrArg _ (veiled_list hash s n root).symm
  · rfl

/-! ## Building -/

mutual
/-- **The private state of a value** is the public one with the blinds on. -/
theorem treeOf_veiled : ∀ (v : Val) (s : AllSecrets), treeOf hash v s.given = (treeOf hash v none).map (·.veiled hash s)
  | .plain b, s => by simp only [treeOf, cover_over]; exact congrArg _ (by simp only [Tree.veiled, Tree.veil])
  | .long kind b, s => by
    simp only [treeOf]
    unfold longTree
    split
    · rfl
    · rename_i long
      have kinds : kind = .text ∨ kind = .bytes := Decidable.byContradiction fun h => long (.inl h)
      unfold closeTop
      simp only
      split
      · exact congrArg _ (veiled_long hash s _ _ kinds).symm
      · rfl
  | .list xs, s => by
    simp only [treeOf, itemsOf_veiled xs 0 s, bind_map, map_bind, mapFrom_length]
    refine congrArg _ (funext fun items => ?_)
    rw [listOf_vals (veil_leaves hash s) _ _ _ (depth_enough _)]
    exact (close_list s _ _).trans (map_bind _ _ _)
  | .map kvs, s => by
    simp only [treeOf, entriesOf_veiled kvs s, bind_map, map_bind, List.length_map, mapOf_vals]
    exact congrArg _ (funext fun entries => congrArg _ (funext fun root => (close_map s _ _).trans (map_bind _ _ _)))
theorem itemsOf_veiled : ∀ (xs : List Val) (i : Nat) (s : AllSecrets), itemsOf hash xs i s.given = (itemsOf hash xs i none).map (mapFrom (veilItem hash s) i)
  | [], i, s => rfl
  | x :: xs, i, s => by
    simp only [itemsOf, given_item, treeOf_veiled x (s.item i), itemsOf_veiled xs (i + 1) s, bind_map, map_bind, Option.map_none]
    rfl
theorem entriesOf_veiled : ∀ (kvs : List (ByteArray × Val)) (s : AllSecrets), entriesOf hash kvs s.given = (entriesOf hash kvs none).map (List.map (onEntry (veilEntry hash s)))
  | [], s => rfl
  | (k, v) :: kvs, s => by
    simp only [entriesOf, given_member, treeOf_veiled v (s.member _), entriesOf_veiled kvs s, bind_map, map_bind, Option.map_none]
    rfl
end

/-! ## Editing -/

theorem public_kinds {t : Tree} (h : Whole false t) : (∃ b, t = .value b) ∨ (∃ b, t = .record b) ∨ ∃ k n root, t = .top k n root := by
  obtain ⟨fits, whole⟩ := h
  cases t with
  | value b => exact .inl ⟨b, rfl⟩
  | record b => exact .inr (.inl ⟨b, rfl⟩)
  | top k n root => exact .inr (.inr ⟨k, n, root, rfl⟩)
  | stub => cases whole
  | _ => simp [Tree.fits, Place.takesBlind] at fits

/-- What a public state has at a place, its private form has under the blind of that place. -/
theorem veiled_over {t : Tree} (h : Whole false t) (s : AllSecrets) : ∃ u, t.veiled hash s = over hash s u := by
  rcases public_kinds h with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨k, n, root, rfl⟩
  · exact ⟨_, by simp only [Tree.veiled, Tree.veil]; rfl⟩
  · exact ⟨_, by simp only [Tree.veiled, Tree.veil]; rfl⟩
  · cases k
    · exact ⟨_, veiled_map ..⟩
    · exact ⟨_, veiled_list ..⟩
    · exact ⟨_, veiled_long hash s _ _ (.inl rfl)⟩
    · exact ⟨_, veiled_long hash s _ _ (.inr rfl)⟩

theorem allowed_over (s : AllSecrets) (t : Tree) : allowed hash (over hash s t) s.given = .ok () := by simp [allowed, over, AllSecrets.given, Secrets.here]
theorem allowed_public {t : Tree} (h : Whole false t) : allowed hash t none = .ok () := by
  rcases public_kinds h with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨k, n, root, rfl⟩ <;> rfl

/-- An edit at a place does the same in the private state. -/
def Veils (hash : Hash) (e : Edits) : Prop := ∀ (old : Option Tree) (s : AllSecrets), (∀ o, old = some o → Whole false o) →
  edited hash (old.map (·.veiled hash s)) e s.given = (edited hash old e none).map (·.veiled hash s)

theorem mapGet_whole {root : Tree} (fits : root.fits (.map false []) = true) (whole : root.whole = true) {p : Digest32} {was : Option Tree} (h : mapGet p 0 root = .ok was) :
    ∀ o, was = some o → Whole false o := by
  rintro o rfl
  have clear := mapGet_clear p 0 (t := root) (turns := []) fun _ => fits
  rw [h] at clear
  exact ⟨clear o rfl, (whole_mapGet _ whole 0).2 o h⟩

theorem membersEdited_veiled {steps : List (ByteArray × Edits)} (ih : ∀ p ∈ steps, Veils hash p.2) {root : Tree} (fits : root.fits (.map false []) = true) (whole : root.whole = true)
    (s : AllSecrets) : membersEdited hash (root.mapVals (veilEntry hash s)) steps s.given = (membersEdited hash root steps none).map (List.map (onChange (veilEntry hash s))) := by
  induction steps with
  | nil => simp only [membersEdited]; rfl
  | cons p rest tail =>
    obtain ⟨step, e⟩ := p
    have rest_ := tail fun p m => ih p (List.mem_cons_of_mem _ m)
    have done : ∀ {x y : Read (Option Tree)}, x = y.map (Option.map (veilEntry hash s (hash (.key step)))) →
        (do return (hash (.key step), ← x) :: (← membersEdited hash (root.mapVals (veilEntry hash s)) rest s.given) : Read (List Change)) =
          (do return (hash (.key step), ← y) :: (← membersEdited hash root rest none) : Read (List Change)).map (List.map (onChange (veilEntry hash s))) := by
      rintro x y rfl
      rw [rest_]
      simp only [bind_map, map_bind]
      rfl
    cases e with
    | gone => simp only [membersEdited]; exact done rfl
    | set v =>
      simp only [membersEdited, given_member, treeOf_veiled, Option.map_none]
      exact done (by cases treeOf hash v none <;> rfl)
    | _ =>
      simp only [membersEdited, given_member, mapGet_vals]
      have went : ∀ {was : Option Tree}, (∀ o, was = some o → Whole false o) → ∀ {e : Edits}, Veils hash e →
          ((edited hash (was.map (veilEntry hash s (hash (.key step)))) e (s.member (hash (.key step))).given).map some : Read (Option Tree)) =
            ((edited hash was e none).map some).map (Option.map (veilEntry hash s (hash (.key step)))) := by
        intro was old e h
        have := h was (s.member (hash (.key step))) old
        rw [this]
        cases edited hash was e none <;> rfl
      refine done ?_
      have old := fun was => mapGet_whole fits whole (p := hash (.key step)) (was := was)
      revert old
      cases mapGet (hash (.key step)) 0 root with
      | error => intro _; rfl
      | ok was =>
        intro old
        exact went (old was rfl) (ih _ List.mem_cons_self)

theorem itemsEdited_veiled {steps : List (ByteArray × Edits)} (ih : ∀ p ∈ steps, Veils hash p.2) {root : Tree} {n : Nat} (fits : root.fits (.list (.places false) (depth n) n) = true)
    (whole : root.whole = true) (s : AllSecrets) : itemsEdited hash (root.listVals (veilItem hash s) (depth n) 0) n steps s.given =
      (itemsEdited hash root n steps none).map (List.map fun c => (c.1, c.2.map (veilItem hash s c.1))) := by
  induction steps with
  | nil => simp only [itemsEdited]; rfl
  | cons p rest tail =>
    obtain ⟨step, e⟩ := p
    have rest_ := tail fun p m => ih p (List.mem_cons_of_mem _ m)
    have done : ∀ {x y : Read (Option Tree)} (i : Nat), x = y.map (Option.map (veilItem hash s i)) →
        (do return (i, ← x) :: (← itemsEdited hash (root.listVals (veilItem hash s) (depth n) 0) n rest s.given) : Read (List (Nat × Option Tree))) =
          (do return (i, ← y) :: (← itemsEdited hash root n rest none) : Read (List (Nat × Option Tree))).map (List.map fun c => (c.1, c.2.map (veilItem hash s c.1))) := by
      rintro x y i rfl
      rw [rest_]
      simp only [bind_map, map_bind]
      rfl
    cases e with
    | gone =>
      simp only [itemsEdited]
      split
      · exact done _ rfl
      · rfl
    | set v =>
      simp only [itemsEdited, given_item, treeOf_veiled, Option.map_none]
      split
      · exact done _ (by cases treeOf hash v none <;> rfl)
      · rfl
    | _ =>
      simp only [itemsEdited, given_item]
      split
      · rename_i i _
        refine done _ ?_
        have went : ∀ {was : Option Tree}, (∀ o, was = some o → Whole false o) → ∀ {e : Edits}, Veils hash e →
            ((edited hash (was.map (veilItem hash s i)) e (s.item i).given).map some : Read (Option Tree)) = ((edited hash was e none).map some).map (Option.map (veilItem hash s i)) := by
          intro was old e h
          have := h was (s.item i) old
          rw [this]
          cases edited hash was e none <;> rfl
        split
        · rename_i lt
          rw [listGet_vals _ _ _ _ _ (Nat.lt_of_lt_of_le lt (depth_enough n)), Nat.zero_add]
          have clear := listGet_clear _ fits lt (depth_enough n)
          have all := (whole_listGet (depth n) whole i).2
          revert clear all
          cases listGet (depth n) root i with
          | error => intro _ _; rfl
          | ok v => intro clear all; exact went (was := some v) (fun o e => by cases e; exact ⟨item_node clear, all v rfl⟩) (ih _ List.mem_cons_self)
        · exact went (was := none) (fun _ e => by cases e) (ih _ List.mem_cons_self)
      · rfl

theorem ok_bind {α β : Type} (a : α) (k : α → Read β) : ((.ok a : Read α) >>= k) = k a := rfl
theorem need_map {α β : Type} {c : Prop} [Decidable c] {e : Err} {x : PUnit → Read β} {y : PUnit → Read α} {g : α → β} (h : c → x ⟨⟩ = (y ⟨⟩).map g) :
    (if c then x ⟨⟩ else throw e >>= x) = (if c then y ⟨⟩ else throw e >>= y).map g := by
  split
  · exact h ‹_›
  · rfl

/-- What an item becomes under changes, each with its number. -/
abbrev onItemChange (f : Nat → Tree → Tree) (c : Nat × Option Tree) : Nat × Option Tree := (c.1, c.2.map (f c.1))
theorem set_items (f : Nat → Tree → Tree) (cs : List (Nat × Option Tree)) :
    (cs.map (onItemChange f)).filterMap (fun c => c.2.map (c.1, ·)) = (cs.filterMap fun c => c.2.map (c.1, ·)).map (onItem f 0) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨i, x⟩ := c
    cases x <;> simp [ih, onItem, onItemChange]
theorem gone_items (f : Nat → Tree → Tree) (cs : List (Nat × Option Tree)) :
    ((cs.map (onItemChange f)).filter (·.2.isNone)).map Prod.fst = (cs.filter (·.2.isNone)).map Prod.fst := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨i, x⟩ := c
    cases x <;> simp [ih, onItemChange]
theorem high_items (f : Nat → Tree → Tree) (cs : List (Nat × Tree)) : ∀ n, (cs.map (onItem f 0)).foldl (fun n c => max n (c.1 + 1)) n = cs.foldl (fun n c => max n (c.1 + 1)) n := by
  induction cs with
  | nil => intro _; rfl
  | cons c cs ih => intro n; simp only [List.map_cons, List.foldl_cons, ih]

theorem edited_veiled : ∀ (e : Edits), Veils hash e
  | .gone, old, s, _ => by simp only [edited]; rfl
  | .set v, old, s, _ => by simp only [edited]; exact treeOf_veiled v s
  | .record b, old, s, _ => by
    simp only [edited]
    split
    · rw [cover_over]
      simp only [cover, Except.map, Tree.veiled, Tree.veil]
    · rfl
  | .inside steps, none, s, _ => by simp only [Option.map_none, edited]; rfl
  | .inside steps, some t, s, whole => by
    have below : ∀ p ∈ steps, Veils hash p.2 := fun p m => edited_veiled p.2
    have whole := whole t rfl
    have let_ : allowed hash (t.veiled hash s) s.given = .ok () := by
      obtain ⟨u, e⟩ := veiled_over (hash := hash) whole s
      rw [e]; exact allowed_over s u
    simp only [Option.map_some, edited]
    rw [let_, allowed_public whole]
    simp only [ok_bind]
    rcases public_kinds whole with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨k, n, root, rfl⟩
    · simp only [Tree.veiled, Tree.veil]; rfl
    · simp only [Tree.veiled, Tree.veil]; rfl
    · obtain ⟨fits, whole⟩ := whole
      cases k with
      | map =>
        simp only [Tree.fits, Place.open_, Bool.and_eq_true] at fits
        rw [veiled_map]
        simp only [over, Tree.bare]
        rw [membersEdited_veiled below fits.2.1 whole]
        simp only [bind_map, map_bind]
        refine congrArg _ (funext fun cs => ?_)
        simp only [places_onChange]
        refine need_map fun _ => ?_
        simp only [countWith_vals, mapWith_vals, bind_map, map_bind]
        exact congrArg _ (funext fun n => congrArg _ (funext fun root => (close_map s _ _).trans (map_bind _ _ _)))
      | list =>
        simp only [Tree.fits, Place.open_, Bool.and_eq_true] at fits
        rw [veiled_list]
        simp only [over, Tree.bare]
        rw [itemsEdited_veiled below fits.2 whole]
        simp only [bind_map, map_bind]
        refine congrArg _ (funext fun cs => ?_)
        simp only [set_items, gone_items, high_items]
        refine need_map fun _ => ?_
        simp only [listWith_vals (veil_leaves hash s), bind_map, map_bind]
        exact congrArg _ (funext fun root => (close_list s _ _).trans (map_bind _ _ _))
      | _ => simp only [Tree.veiled, Tree.veil]; rfl
termination_by e => sizeOf e
decreasing_by
  have := List.sizeOf_lt_of_mem m
  obtain ⟨_, _⟩ := p
  simp only [Prod.mk.sizeOf_spec, Edits.inside.sizeOf_spec] at *
  omega

/-- **To edit the private state is to edit the public one and put the blinds on**: the same state comes out, or a
    refusal for the same reason. -/
theorem veiled_edited {t : Tree} (whole : Whole false t) (edits : List (List ByteArray × Edits)) (s : AllSecrets) :
    (t.veiled hash s).edited hash edits s.given = (t.edited hash edits none).map (·.veiled hash s) := by
  unfold Tree.edited
  rw [map_bind]
  refine congrArg _ (funext fun all => ?_)
  cases all with
  | none => rfl
  | some e =>
    obtain ⟨u, over_⟩ := veiled_over (hash := hash) whole s
    have := edited_veiled (hash := hash) e (some t) s fun _ e => by cases e; exact whole
    simp only [Option.map_some] at this
    simp only
    rw [this, over_, allowed_over, allowed_public whole]
    rfl

/-! ## The private form is a state, and shows which one -/

/-- A state without its blinds. -/
def Tree.strip : Tree → Tree
  | .blind _ t => t.strip
  | .top k n root => .top k n root.strip
  | .leaf p v => .leaf p v.strip
  | .inner l r => .inner l.strip r.strip
  | .pair l r => .pair l.strip r.strip
  | t => t

theorem strip_pieces (level : Nat) : ∀ {t : Tree} {count : Nat}, t.fits (.list .pieces level count) = true → t.whole = true → t.strip = t := by
  induction level with
  | zero =>
    intro t count fits whole
    cases t with
    | piece | blank => rfl
    | stub => cases whole
    | _ => simp [Tree.fits, Place.open_, Place.takesBlind] at fits
  | succ level ih =>
    intro t count fits whole
    cases t with
    | pair l r =>
      obtain ⟨_, _, _, e, _, fl, fr⟩ := pair_fits fits
      cases e
      simp only [Tree.whole, Bool.and_eq_true] at whole
      simp only [Tree.strip, ih fl whole.1, ih fr whole.2]
    | blank => rfl
    | stub => cases whole
    | _ => simp [Tree.fits, Place.open_, Place.takesBlind] at fits

/-- What `veil_all` says of a part. -/
structure VeilsAll (hash : Hash) (t : Tree) : Prop where
  place : ∀ s : AllSecrets, Whole false t → Whole true (t.veiled hash s) ∧ (t.veiled hash s).strip = t
  map : ∀ (s : AllSecrets) (turns : List Bool), Part false t turns → Part true (t.mapVals (veilEntry hash s)) turns ∧ (t.mapVals (veilEntry hash s)).strip = t
  list : ∀ (s : AllSecrets) (level count start : Nat), t.fits (.list (.places false) level count) = true → t.whole = true →
    (t.listVals (veilItem hash s) level start).fits (.list (.places true) level count) = true ∧ (t.listVals (veilItem hash s) level start).whole = true ∧ (t.listVals (veilItem hash s) level start).strip = t

theorem mapVals_shape (f : Digest32 → Tree → Tree) (t : Tree) : (t.mapVals f).isEmpty = t.isEmpty ∧ (t.mapVals f).isInner = t.isInner ∧ (t.mapVals f).entries = t.entries := by
  induction t with
  | inner l r hl hr => exact ⟨rfl, rfl, by simp only [Tree.mapVals, Tree.entries, hl.2.2, hr.2.2]⟩
  | _ => exact ⟨rfl, rfl, rfl⟩

theorem veil_all (wide : ∀ b, (hash b).size = 32) (t : Tree) : VeilsAll hash t := by
  -- At the bottom of a list stands what is at a place
  have bottom : ∀ {t : Tree}, (∀ s : AllSecrets, Whole false t → Whole true (t.veiled hash s) ∧ (t.veiled hash s).strip = t) → ∀ (s : AllSecrets) (count start : Nat),
      t.fits (.list (.places false) 0 count) = true → t.whole = true →
      (t.listVals (veilItem hash s) 0 start).fits (.list (.places true) 0 count) = true ∧ (t.listVals (veilItem hash s) 0 start).whole = true ∧ (t.listVals (veilItem hash s) 0 start).strip = t := by
    intro t h s count start fits whole
    have one : t = .blank 0 ∧ count = 0 ∨ count = 1 := by
      match count with
      | 0 =>
        cases t with
        | blank n => simp only [Tree.fits, Bool.and_eq_true, beq_iff_eq] at fits; rw [fits.2]; exact .inl ⟨rfl, rfl⟩
        | stub => cases whole
        | _ => simp [Tree.fits, Place.open_, Place.takesBlind] at fits
      | 1 => exact .inr rfl
      | n + 2 =>
        cases t with
        | stub => cases whole
        | _ => simp [Tree.fits, Place.open_, Place.takesBlind] at fits
    rcases one with ⟨rfl, rfl⟩ | rfl
    · simp only [Tree.listVals, veil_leaves hash s start 0]
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨a, b⟩ := h (s.item start) ⟨item_node fits, whole⟩
      have := good_item a.1 a.2
      exact ⟨this.1, this.2, b⟩
  have shut : ∀ {s : AllSecrets} {u t : Tree}, u.fits .under = true → u.whole = true → u.strip = t → Whole true (over hash s u) ∧ (over hash s u).strip = t := fun a b c =>
    ⟨⟨by simp only [over, Tree.fits, Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨wide _, rfl⟩, a⟩, b⟩, c⟩
  -- What is no part of a list above its bottom, and no part of a map
  have other : ∀ {t : Tree}, (∀ s : AllSecrets, Whole false t → Whole true (t.veiled hash s) ∧ (t.veiled hash s).strip = t) →
      (∀ p turns, t.isEmpty = false → t.fits (.map p turns) = false) → t.isEmpty = false → (∀ items level count, t.whole = true → t.fits (.list items (level + 1) count) = false) → VeilsAll hash t := by
    intro t h no some_ none_
    refine ⟨h, fun s turns part => ?_, fun s level count start fits whole => ?_⟩
    · have := part.1 some_
      rw [no _ _ some_] at this
      cases this
    · cases level with
      | zero => exact bottom h s count start fits whole
      | succ level => rw [none_ _ _ _ whole] at fits; cases fits
  induction t with
  | stub => exact ⟨fun _ h => (by cases h.2), fun _ _ h => (by cases h.2), fun _ _ _ _ _ h => (by cases h)⟩
  | value b =>
    exact other (fun s _ => by simp only [Tree.veiled, Tree.veil]; exact shut rfl rfl rfl) (fun _ _ _ => rfl) rfl fun _ _ _ _ => by simp [Tree.fits, Place.open_]
  | record b =>
    refine other (fun s h => ?_) (fun _ _ _ => by simp [Tree.fits, Place.open_]) rfl fun _ _ _ _ => by simp [Tree.fits, Place.open_]
    simp only [Tree.veiled, Tree.veil]
    have := h.1
    exact shut (by simpa [Tree.fits, Place.open_] using this) rfl rfl
  | piece => exact other (fun s h => by have := h.1; simp [Tree.fits] at this) (fun _ _ _ => by simp [Tree.fits]) rfl fun items _ _ _ => by cases items <;> simp [Tree.fits]
  | blind => exact other (fun s h => by have := h.1; simp [Tree.fits, Place.takesBlind] at this) (fun _ _ _ => by simp [Tree.fits, Place.takesBlind]) rfl fun _ _ _ _ => by simp [Tree.fits, Place.takesBlind]
  | top k n root ih =>
    refine other (fun s h => ?_) (fun _ _ _ => by simp [Tree.fits, Place.open_]) rfl fun _ _ _ _ => by simp [Tree.fits, Place.open_]
    obtain ⟨fits, whole⟩ := h
    cases k <;> simp only [Tree.fits, Place.open_, Bool.and_eq_true] at fits
    · obtain ⟨part, back⟩ := ih.map s [] ⟨fun _ => fits.2.1, whole⟩
      obtain ⟨se, _, sc⟩ := mapVals_shape (veilEntry hash s) root
      rw [veiled_map]
      refine shut ?_ part.2 (by simp only [Tree.strip, back])
      simp only [Tree.fits, Place.open_, Bool.and_eq_true]
      refine ⟨fits.1, ?_, by simp only [countFits, sc]; exact fits.2.2⟩
      cases e : root.isEmpty with
      | false => exact part.1 (by rw [se, e])
      | true => rw [isEmpty_true e]; rfl
    · obtain ⟨a, b, c⟩ := ih.list s (depth n) n 0 fits.2 whole
      rw [veiled_list]
      refine shut ?_ b (by simp only [Tree.strip, c])
      simp only [Tree.fits, Place.open_, Bool.and_eq_true]
      exact ⟨fits.1, a⟩
    · rw [veiled_long hash s _ _ (.inl rfl)]
      exact shut (by simp only [Tree.fits, Place.open_, Bool.and_eq_true]; exact fits) whole (by simp only [Tree.strip, strip_pieces _ fits.2.2 whole])
    · rw [veiled_long hash s _ _ (.inr rfl)]
      exact shut (by simp only [Tree.fits, Place.open_, Bool.and_eq_true]; exact fits) whole (by simp only [Tree.strip, strip_pieces _ fits.2.2 whole])
  | empty =>
    refine ⟨fun _ h => ?_, fun _ _ h => ⟨.empty _, rfl⟩, fun _ _ _ _ h _ => ?_⟩
    · have := h.1; simp [Tree.fits] at this
    · simp [Tree.fits] at h
  | leaf p v ih =>
    refine ⟨fun _ h => ?_, fun s turns h => ?_, fun _ _ _ _ h _ => ?_⟩
    · have := h.1; simp [Tree.fits] at this
    · obtain ⟨a, b, c, d⟩ := h.of_leaf
      obtain ⟨x, y⟩ := ih.place (s.member p) d
      exact ⟨.leaf a b c x.1 x.2, by simp only [Tree.mapVals, Tree.strip, y]⟩
    · simp [Tree.fits] at h
  | inner l r hl hr =>
    refine ⟨fun _ h => ?_, fun s turns h => ?_, fun _ _ _ _ h _ => ?_⟩
    · have := h.1; simp [Tree.fits] at this
    · obtain ⟨few, pl, pr⟩ := h.of_inner
      obtain ⟨_, _, e, _, _, _, il, ir⟩ := inner_fits (h.1 rfl)
      obtain ⟨a, b⟩ := hl.map s _ pl
      obtain ⟨c, d⟩ := hr.map s _ pr
      obtain ⟨el, nl, _⟩ := mapVals_shape (veilEntry hash s) l
      obtain ⟨er, nr, _⟩ := mapVals_shape (veilEntry hash s) r
      refine ⟨⟨fun _ => ?_, by simp only [Tree.mapVals, Tree.whole, a.2, c.2, Bool.and_self]⟩, by simp only [Tree.mapVals, Tree.strip, b, d]⟩
      simp only [Tree.mapVals, Tree.fits, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨few, ?_⟩, ?_⟩
      · split
        · rename_i e; rw [nr]; exact il (el ▸ e)
        · rename_i e; exact a.1 (by simpa using e)
      · split
        · rename_i e; rw [nl]; exact ir (er ▸ e)
        · rename_i e; exact c.1 (by simpa using e)
    · simp [Tree.fits] at h
  | blank n =>
    refine ⟨fun _ h => ?_, fun _ _ h => ?_, fun s level count start h _ => ?_⟩
    · have := h.1; simp [Tree.fits] at this
    · have := h.1 rfl; simp [Tree.fits] at this
    · rw [blank_vals (veil_leaves hash s)]
      exact ⟨by simpa [Tree.fits] using h, rfl, rfl⟩
  | pair l r hl hr =>
    refine ⟨fun _ h => ?_, fun _ _ h => ?_, fun s level count start h whole => ?_⟩
    · have := h.1; simp [Tree.fits] at this
    · have := h.1 rfl; simp [Tree.fits] at this
    · obtain ⟨_, level, _, e, pos, fl, fr⟩ := pair_fits h
      cases e
      simp only [Tree.whole, Bool.and_eq_true] at whole
      obtain ⟨a, b, c⟩ := hl.list s level _ start fl whole.1
      obtain ⟨d, e, f⟩ := hr.list s level _ (start + 2 ^ level) fr whole.2
      simp only [Tree.listVals, Tree.fits, Tree.whole, Tree.strip, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨pos, a⟩, d⟩, ⟨b, e⟩, by rw [c, f]⟩

/-- The private form of a public state is a private state with nothing missing. -/
theorem veiled_whole (wide : ∀ b, (hash b).size = 32) {t : Tree} (whole : Whole false t) (s : AllSecrets) : Whole true (t.veiled hash s) := ((veil_all wide t).place s whole).1
/-- And no other public state has the same one, under these secrets or any others. -/
theorem veiled_inj (wide : ∀ b, (hash b).size = 32) {a b : Tree} (wa : Whole false a) (wb : Whole false b) {s s' : AllSecrets} (same : a.veiled hash s = b.veiled hash s') : a = b := by
  rw [← ((veil_all wide a).place s wa).2, ← ((veil_all wide b).place s' wb).2, same]

/-! ## With other secrets, or fewer -/

theorem put_error (e : Edits) : ∀ (path : List ByteArray) (all : Option Edits) {x : Err}, e.put path all = .error x → ∃ why, x = .edit why := by
  intro path
  induction path with
  | nil =>
    intro all x h
    cases all <;> simp only [Edits.put] at h <;> cases h
    exact ⟨_, rfl⟩
  | cons step rest ih =>
    intro all x h
    have below : ∀ {old : Option Edits} {k : Edits → Edits}, (do let new ← e.put rest old; return k new : Read Edits) = .error x → ∃ why, x = .edit why := by
      intro old k h
      cases p : e.put rest old with
      | ok => rw [p] at h; cases h
      | error y => rw [p] at h; cases h; exact ih _ p
    cases all with
    | none => exact below h
    | some e' => cases e' with
      | inside => exact below h
      | _ => simp only [Edits.put] at h; cases h; exact ⟨_, rfl⟩

/-- The changes put together: refused only as an edit, and nothing only if there are none. -/
theorem put_all (edits : List (List ByteArray × Edits)) : ∀ (all : Option Edits),
    (∃ why, edits.foldlM (fun all (path, e) => (e.put path all).map some) all = .error (.edit why)) ∨
      ∃ e, edits.foldlM (fun all (path, e) => (e.put path all).map some) all = .ok e ∧ (e = none → edits = [] ∧ all = none) := by
  induction edits with
  | nil => intro all; exact .inr ⟨all, rfl, fun h => ⟨rfl, h⟩⟩
  | cons x rest ih =>
    intro all
    simp only [List.foldlM_cons]
    cases p : x.2.put x.1 all with
    | error y =>
      obtain ⟨why, rfl⟩ := put_error _ _ _ p
      exact .inl ⟨why, rfl⟩
    | ok e =>
      rcases ih (some e) with h | ⟨e', h, no⟩
      · exact .inl h
      · exact .inr ⟨e', h, fun z => by have := (no z).2; cases this⟩

/-- What the root does not let through is refused, whatever is to be changed. -/
theorem not_allowed {t : Tree} {s : Option Secrets} {why : String} (no : allowed hash t s = .error (.edit why)) {edits : List (List ByteArray × Edits)} (some_ : edits ≠ []) :
    ∃ why, t.edited hash edits s = .error (.edit why) := by
  unfold Tree.edited
  rcases put_all (edits.mergeSort fun a b => pathLE a.1 b.1) none with ⟨why, h⟩ | ⟨e, h, none_⟩
  · exact ⟨why, by rw [h]; rfl⟩
  · rw [h]
    cases e with
    | none => exact absurd (List.Perm.nil_eq ((none_ rfl).1 ▸ List.mergeSort_perm edits _)).symm some_
    | some e => exact ⟨why, by simp only [ok_bind, no]; rfl⟩

/-- **A private state is changed with its own secret only.** With another one, or none, every change is refused. -/
theorem other_secret_refused {t : Tree} (whole : Whole false t) (s : AllSecrets) {given : Option Secrets}
    (other : ∀ f secret u, given = some f → f.here = some secret → t.veiled hash s = over hash s u → hash (.salt secret (u.digest hash)) ≠ hash (.salt (s []) (u.digest hash)))
    {edits : List (List ByteArray × Edits)} (some_ : edits ≠ []) : ∃ why, (t.veiled hash s).edited hash edits given = .error (.edit why) := by
  obtain ⟨u, e⟩ := veiled_over (hash := hash) whole s
  have : ∃ why, allowed hash (t.veiled hash s) given = .error (.edit why) := by
    rw [e]
    cases given with
    | none => exact ⟨_, rfl⟩
    | some f =>
      simp only [allowed, over]
      split
      · rw [ite_eq_right (other f _ u rfl ‹_› e)]; exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  exact not_allowed this.choose_spec some_

/-- And a public one with none. -/
theorem needless_secret_refused {t : Tree} (whole : Whole false t) (f : Secrets) {edits : List (List ByteArray × Edits)} (some_ : edits ≠ []) :
    ∃ why, t.edited hash edits (some f) = .error (.edit why) := by
  refine not_allowed (why := "a public state has no secret") ?_ some_
  rcases public_kinds whole with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨k, n, root, rfl⟩ <;> rfl

/-- `p` has no other secrets than `q`, and maybe fewer. -/
def Fewer : Option Secrets → Option Secrets → Prop
  | none, none => True
  | some p, some q => ∀ way secret, p way = some secret → q way = some secret
  | _, _ => False
theorem Fewer.member {p q : Option Secrets} (h : Fewer p q) (place : Digest32) : Fewer (p.map (·.member place)) (q.map (·.member place)) := by
  cases p <;> cases q <;> first | exact h | exact fun way => h (place :: way)
theorem Fewer.item {p q : Option Secrets} (h : Fewer p q) (i : Nat) : Fewer (p.map (·.item i)) (q.map (·.item i)) := h.member _

/-- What comes out of one comes out of the other. -/
def Gives {α : Type} (x y : Read α) : Prop := ∀ a, x = .ok a → y = .ok a
theorem Gives.refl {α : Type} (x : Read α) : Gives x x := fun _ h => h
theorem Gives.bind {α β : Type} {x y : Read α} {f g : α → Read β} (h : Gives x y) (k : ∀ a, Gives (f a) (g a)) : Gives (x >>= f) (y >>= g) := by
  intro b e
  obtain ⟨a, ha, e⟩ := bind_eq e
  rw [h a ha]
  exact k a b e
theorem Gives.map {α β : Type} {x y : Read α} (f : α → β) (h : Gives x y) : Gives (x.map f) (y.map f) := by
  intro b e
  obtain ⟨a, ha, rfl⟩ := map_eq e
  rw [h a ha]; rfl

theorem cover_fewer {p q : Option Secrets} (h : Fewer p q) (t : Tree) : Gives (cover hash t p) (cover hash t q) := by
  intro u e
  cases p <;> cases q <;> first | exact e | cases h | skip
  simp only [cover] at e ⊢
  split at e <;> cases e
  rename_i secret here
  have : Secrets.here _ = some secret := h [] secret here
  rw [this]
theorem allowed_fewer {p q : Option Secrets} (h : Fewer p q) (t : Tree) : Gives (allowed hash t p) (allowed hash t q) := by
  intro u e
  cases p <;> cases q <;> first | exact e | cases h | skip
  cases t <;> first | exact e | skip
  simp only [allowed] at e ⊢
  split at e
  · rename_i secret here
    have : Secrets.here _ = some secret := h [] secret here
    rw [this]; exact e
  · cases e

mutual
theorem treeOf_fewer : ∀ (v : Val) {p q : Option Secrets}, Fewer p q → Gives (treeOf hash v p) (treeOf hash v q)
  | .plain b, p, q, h => by simp only [treeOf]; exact cover_fewer h _
  | .long kind b, p, q, h => by simp only [treeOf]; exact (Gives.refl _).bind fun _ => cover_fewer h _
  | .list xs, p, q, h => by simp only [treeOf]; exact (itemsOf_fewer xs 0 h).bind fun _ => (Gives.refl _).bind fun _ => cover_fewer h _
  | .map kvs, p, q, h => by simp only [treeOf]; exact (entriesOf_fewer kvs h).bind fun _ => (Gives.refl _).bind fun _ => (Gives.refl _).bind fun _ => cover_fewer h _
theorem itemsOf_fewer : ∀ (xs : List Val) (i : Nat) {p q : Option Secrets}, Fewer p q → Gives (itemsOf hash xs i p) (itemsOf hash xs i q)
  | [], i, p, q, _ => .refl _
  | x :: xs, i, p, q, h => by simp only [itemsOf]; exact (treeOf_fewer x (h.item i)).bind fun _ => (itemsOf_fewer xs (i + 1) h).bind fun _ => .refl _
theorem entriesOf_fewer : ∀ (kvs : List (ByteArray × Val)) {p q : Option Secrets}, Fewer p q → Gives (entriesOf hash kvs p) (entriesOf hash kvs q)
  | [], p, q, _ => .refl _
  | (k, v) :: kvs, p, q, h => by simp only [entriesOf]; exact (treeOf_fewer v (h.member _)).bind fun _ => (entriesOf_fewer kvs h).bind fun _ => .refl _
end

theorem membersEdited_fewer {steps : List (ByteArray × Edits)} (ih : ∀ e ∈ steps, ∀ (old : Option Tree) {p q : Option Secrets}, Fewer p q → Gives (edited hash old e.2 p) (edited hash old e.2 q))
    (root : Tree) {p q : Option Secrets} (h : Fewer p q) : Gives (membersEdited hash root steps p) (membersEdited hash root steps q) := by
  induction steps with
  | nil => exact .refl _
  | cons x rest tail =>
    obtain ⟨step, e⟩ := x
    have rest_ := tail fun e m => ih e (List.mem_cons_of_mem _ m)
    have at_ := ih _ List.mem_cons_self
    cases e with
    | gone => simp only [membersEdited]; exact (Gives.refl _).bind fun _ => rest_.bind fun _ => .refl _
    | set v => simp only [membersEdited]; exact ((treeOf_fewer v (h.member _)).map _).bind fun _ => rest_.bind fun _ => .refl _
    | _ => simp only [membersEdited]; exact ((Gives.refl _).bind fun _ => (at_ _ (h.member _)).map _).bind fun _ => rest_.bind fun _ => .refl _
theorem itemsEdited_fewer {steps : List (ByteArray × Edits)} (ih : ∀ e ∈ steps, ∀ (old : Option Tree) {p q : Option Secrets}, Fewer p q → Gives (edited hash old e.2 p) (edited hash old e.2 q))
    (root : Tree) (n : Nat) {p q : Option Secrets} (h : Fewer p q) : Gives (itemsEdited hash root n steps p) (itemsEdited hash root n steps q) := by
  induction steps with
  | nil => exact .refl _
  | cons x rest tail =>
    obtain ⟨step, e⟩ := x
    have rest_ := tail fun e m => ih e (List.mem_cons_of_mem _ m)
    have at_ := ih _ List.mem_cons_self
    cases e with
    | gone =>
      simp only [itemsEdited]
      split
      · exact (Gives.refl _).bind fun _ => rest_.bind fun _ => .refl _
      · exact .refl _
    | set v =>
      simp only [itemsEdited]
      split
      · exact ((treeOf_fewer v (h.item _)).map _).bind fun _ => rest_.bind fun _ => .refl _
      · exact .refl _
    | _ =>
      simp only [itemsEdited]
      split
      · refine Gives.bind ?_ fun _ => rest_.bind fun _ => .refl _
        split <;> exact (Gives.refl _).bind fun _ => (at_ _ (h.item _)).map _
      · exact .refl _

theorem edited_fewer : ∀ (e : Edits) (old : Option Tree) {p q : Option Secrets}, Fewer p q → Gives (edited hash old e p) (edited hash old e q)
  | .gone, old, p, q, _ => by simp only [edited]; exact .refl _
  | .set v, old, p, q, h => by simp only [edited]; exact treeOf_fewer v h
  | .record b, old, p, q, h => by
    simp only [edited]
    split
    · exact cover_fewer h _
    · exact .refl _
  | .inside steps, none, p, q, _ => by simp only [edited]; exact .refl _
  | .inside steps, some t, p, q, h => by
    have below : ∀ e ∈ steps, ∀ (old : Option Tree) {p q : Option Secrets}, Fewer p q → Gives (edited hash old e.2 p) (edited hash old e.2 q) := fun e m old _ _ h => edited_fewer e.2 old h
    have need : ∀ {α : Type} {c : Prop} [Decidable c] {e : Err} {x y : PUnit → Read α}, Gives (x ⟨⟩) (y ⟨⟩) → Gives (if c then x ⟨⟩ else throw e >>= x) (if c then y ⟨⟩ else throw e >>= y) := by
      intro α c _ e x y h
      split
      · exact h
      · exact .refl _
    simp only [edited]
    refine (allowed_fewer h t).bind fun _ => ?_
    split
    · exact .refl _
    · exact (membersEdited_fewer below _ h).bind fun _ => need ((Gives.refl _).bind fun _ => (Gives.refl _).bind fun _ => (Gives.refl _).bind fun _ => cover_fewer h _)
    · exact (itemsEdited_fewer below _ _ h).bind fun _ => need ((Gives.refl _).bind fun _ => (Gives.refl _).bind fun _ => cover_fewer h _)
    · exact .refl _
termination_by e => sizeOf e
decreasing_by
  have := List.sizeOf_lt_of_mem m
  obtain ⟨_, _⟩ := e
  simp only [Prod.mk.sizeOf_spec, Edits.inside.sizeOf_spec] at *
  omega

/-- **Fewer secrets give the same state or none.** So whoever has only those an edit needs, each the right one, gets what
    a reader of everything gets. -/
theorem fewer_secrets {t t' : Tree} {edits : List (List ByteArray × Edits)} {p q : Option Secrets} (h : Fewer p q) (some_ : t.edited hash edits p = .ok t') : t.edited hash edits q = .ok t' := by
  refine (Gives.refl _).bind (fun all => ?_) t' some_
  cases all with
  | none => exact .refl _
  | some e => exact (allowed_fewer h t).bind fun _ => edited_fewer e _ h

/-! ## With BLAKE3 -/

/-- One root, one content in private states too: with the same root, the public states are the same. -/
theorem one_private_state {a b : Tree} (wa : Whole false a) (wb : Whole false b) {s s' : AllSecrets} (same : (a.veiled blake s).digest blake = (b.veiled blake s').digest blake)
    (apart : NoCollision ((a.veiled blake s).inputs ++ (b.veiled blake s').inputs)) : a = b := by
  have ha := veiled_whole blake_size wa s
  have hb := veiled_whole blake_size wb s'
  exact veiled_inj blake_size wa wb (one_root_one_state ha.good hb.good ha.2 hb.2 same apart)

/-- **A step that somebody runs with the keys they were given**: if each of them is the state's, the root that comes out is
    the one of the public edit under the state's blinds. -/
theorem private_edit_sound {root : Digest32} {b : ByteArray} {limits : WitnessLimits} {w w' t : Tree} {edits : List (List ByteArray × Edits)} {s : AllSecrets} {given : Secrets}
    (opened : openWitness root b limits = .ok w) (state : Whole false t) (rooted : (t.veiled blake s).digest blake = root) (right : Fewer (some given) s.given)
    (apart : NoCollision (w.inputs ++ (t.veiled blake s).inputs)) (edited : w.edited blake edits (some given) = .ok w') :
    ∃ t', t.edited blake edits none = .ok t' ∧ (t'.veiled blake s).digest blake = w'.digest blake := by
  have ht := veiled_whole blake_size state s
  obtain ⟨u, hu, same⟩ := edit_sound opened ht.good ht.2 rooted apart edited
  have := fewer_secrets right hu
  rw [veiled_edited state] at this
  obtain ⟨t', h, rfl⟩ := map_eq this
  exact ⟨t', h, same⟩

end ChronologLedger.StateTree

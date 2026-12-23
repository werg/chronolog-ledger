import ChronologLedger.StateTreeLayout
import ChronologLedger.StateTreeContent
import ChronologLedger.Canonical

/-!
# The state tree is sound

What a witness says of a state is true of it, and what it lets one change comes out as on the whole. The one
thing assumed is about BLAKE3 and a finite list: `NoCollision`. That every node has bytes of its own is proved.
-/

namespace ChronologLedger.StateTree

/-! ## Every node has bytes of its own -/

/-- What `Block.bytes` counts on: digests and salts of 32 bytes, and counts of 8. -/
def Block.sized : Block → Prop
  | .value _ | .piece _ | .record _ | .key _ | .secret _ | .inside _ => True
  | .top _ n root => n < 2 ^ 64 ∧ root.size = 32
  | .leaf l r | .inner l r | .pair l r | .salt l r | .blind l r => l.size = 32 ∧ r.size = 32

theorem littleEndian_size (w n : Nat) : (littleEndian w n).size = w := by simp [littleEndian, ByteArray.size]
theorem zeros_size (n : Nat) : (zeros n).size = n := by simp only [zeros, ByteArray.size, Array.size_replicate]

theorem fromLittleEndian_lit (w : Nat) : ∀ n, n < 256 ^ w → fromLittleEndian (littleEndian w n) = n := by
  have : ∀ (w n : Nat), n < 256 ^ w → ((List.range w).map fun i => (n >>> (8 * i)).toUInt8).foldr (fun x n => x.toNat + 256 * n) 0 = n := by
    intro w
    induction w with
    | zero => intro n h; simp at h; simp [h]
    | succ w ih =>
      intro n h
      rw [List.range_succ_eq_map, List.map_cons, List.foldr_cons, List.map_map]
      have e : ((fun i => (n >>> (8 * i)).toUInt8) ∘ Nat.succ) = fun i => ((n / 256) >>> (8 * i)).toUInt8 := by
        funext i
        simp only [Function.comp, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.succ_eq_add_one, Nat.mul_add, Nat.pow_add]
        rw [Nat.mul_comm]
      rw [e, ih (n / 256) (by rw [Nat.pow_succ] at h; omega)]
      simp only [Nat.mul_zero, Nat.shiftRight_zero]
      rw [show n.toUInt8.toNat = n % 2 ^ 8 from UInt8.toNat_ofNat' ..]
      omega
  intro n h
  simp only [fromLittleEndian, littleEndian, List.toList_toArray]
  exact this w n h

theorem Block.bytes_inj {a b : Block} (ha : a.sized) (hb : b.sized) (h : a.bytes = b.bytes) : a = b := by
  cases a <;> cases b <;> simp only [Block.bytes, Prod.mk.injEq, reduceCtorEq, false_and, true_and] at h
  case value.value | piece.piece | record.record | key.key | secret.secret | inside.inside => rw [h]
  case leaf.leaf | inner.inner | pair.pair | salt.salt | blind.blind =>
    obtain ⟨rfl, rfl⟩ := split_bytes h (by rw [ha.1, hb.1])
    rfl
  case top.top k n root k' n' root' =>
  obtain ⟨rfl, r⟩ := split_bytes h (by rw [ha.2, hb.2])
  obtain ⟨e, r⟩ := split_bytes r (by simp [ByteArray.size_push])
  obtain ⟨c, _⟩ := split_bytes r (by rw [littleEndian_size, littleEndian_size])
  have ek : k = k' := by
    have : k.byte = k'.byte := Option.some.inj (congrArg (fun b : ByteArray => b.data.toList.head?) e)
    cases k <;> cases k' <;> first | rfl | (simp [Kind.byte] at this)
  have en := congrArg fromLittleEndian c
  rw [fromLittleEndian_lit 8 n (by have := ha.1; omega), fromLittleEndian_lit 8 n' (by have := hb.1; omega)] at en
  rw [ek, en]

theorem blake_size (b : Block) : (blake b).size = 32 := Blake3.keyedHash_size ..

theorem blank_size (n : Nat) : (blankDigest blake n).size = 32 := by
  cases n with
  | zero => exact zeros_size 32
  | succ => exact blake_size _
theorem blankBlocks_sized (n : Nat) : ∀ x ∈ blankBlocks blake n, x.sized := by
  induction n with
  | zero => simp [blankBlocks]
  | succ n ih =>
    intro x hx
    simp only [blankBlocks, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨blank_size n, blank_size n⟩
    · exact ih x hx

/-- What fits somewhere has a digest of 32 bytes, and so has all that is hashed for it. -/
theorem fits_sized {t : Tree} : ∀ {place : Place}, t.fits place = true → (t.digest blake).size = 32 ∧ ∀ x ∈ t.blocks blake, x.sized := by
  induction t with
  | stub d =>
    intro place h
    simp only [Tree.fits, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, by simp [Tree.blocks]⟩
  | value b => intro place h; exact ⟨blake_size _, by simp [Tree.blocks, Block.sized]⟩
  | piece b => intro place h; exact ⟨blake_size _, by simp [Tree.blocks, Block.sized]⟩
  | record b => intro place h; exact ⟨blake_size _, by simp [Tree.blocks, Block.sized]⟩
  | empty => intro place h; exact ⟨zeros_size 32, by simp [Tree.blocks]⟩
  | blank n => intro place h; exact ⟨blank_size n, blankBlocks_sized n⟩
  | top k n root ih =>
    intro place h
    refine ⟨blake_size _, ?_⟩
    simp only [Tree.fits, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨few, h⟩ := h
    have below : (root.digest blake).size = 32 ∧ ∀ x ∈ root.blocks blake, x.sized := by
      cases o : place.open_ with
      | none => rw [o] at h; cases h
      | some hid =>
        cases k <;> simp only [o, Bool.and_eq_true] at h
        · exact ih h.1
        · exact ih h
        · exact ih h.2
        · exact ih h.2
    intro x hx
    simp only [Tree.blocks, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨by omega, below.1⟩
    · exact below.2 x hx
  | blind salt t ih =>
    intro place h
    refine ⟨blake_size _, ?_⟩
    simp only [Tree.fits, Bool.and_eq_true, beq_iff_eq] at h
    have below := ih h.2
    intro x hx
    simp only [Tree.blocks, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨h.1.1, below.1⟩
    · exact below.2 x hx
  | leaf p v ih =>
    intro place h
    refine ⟨blake_size _, ?_⟩
    cases place <;> simp only [Tree.fits, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    have below := ih h.2
    intro x hx
    simp only [Tree.blocks, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨h.1.1.1, below.1⟩
    · exact below.2 x hx
  | inner l r hl hr =>
    intro place h
    refine ⟨blake_size _, ?_⟩
    obtain ⟨_, _, _, _, fl, fr, _⟩ := inner_fits h
    have part : ∀ {t : Tree} {p : Bool} {ts : List Bool}, (∀ {place : Place}, t.fits place = true → (t.digest blake).size = 32 ∧ ∀ x ∈ t.blocks blake, x.sized) →
        (t.isEmpty = false → t.fits (.map p ts) = true) → (t.digest blake).size = 32 ∧ ∀ x ∈ t.blocks blake, x.sized := by
      intro t p ts ih f
      cases e : t.isEmpty with
      | false => exact ih (f e)
      | true => cases isEmpty_true e; exact ⟨zeros_size 32, by simp [Tree.blocks]⟩
    have bl := part hl fl
    have br := part hr fr
    intro x hx
    simp only [Tree.blocks, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact ⟨bl.1, br.1⟩
    · exact bl.2 x hx
    · exact br.2 x hx
  | pair l r hl hr =>
    intro place h
    refine ⟨blake_size _, ?_⟩
    obtain ⟨_, _, _, _, _, fl, fr⟩ := pair_fits h
    have bl := hl fl
    have br := hr fr
    intro x hx
    simp only [Tree.blocks, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact ⟨bl.1, br.1⟩
    · exact bl.2 x hx
    · exact br.2 x hx

/-! ## The assumption -/

/-- What is hashed to get a tree's digest: for each node the use, which has a key of its own, and the bytes. -/
def Tree.inputs (t : Tree) : List (Use × ByteArray) := (t.blocks blake).map Block.bytes

/-- BLAKE3 has no collision among these inputs, and none of them hashes to 32 zero bytes, which stand for an empty part. -/
structure NoCollision (inputs : List (Use × ByteArray)) : Prop where
  apart : ∀ x ∈ inputs, ∀ y ∈ inputs, Blake3.keyedHash x.1.hashKey x.2 = Blake3.keyedHash y.1.hashKey y.2 → x = y
  notEmpty : ∀ x ∈ inputs, Blake3.keyedHash x.1.hashKey x.2 ≠ emptyDigest

/-- So no two nodes of such trees have one digest. -/
theorem NoCollision.nodes {a b : Tree} (h : NoCollision (a.inputs ++ b.inputs)) (ga : a.good = true) (gb : b.good = true) :
    Apart blake (a.blocks blake ++ b.blocks blake) := by
  have sized : ∀ x ∈ a.blocks blake ++ b.blocks blake, x.sized := fun x hx =>
    (List.mem_append.mp hx).elim ((fits_sized ga).2 x) ((fits_sized gb).2 x)
  have mem : ∀ x ∈ a.blocks blake ++ b.blocks blake, x.bytes ∈ a.inputs ++ b.inputs := fun x hx => by
    simp only [Tree.inputs, ← List.map_append]
    exact List.mem_map_of_mem hx
  exact ⟨fun x hx y hy e => Block.bytes_inj (sized x hx) (sized y hy) (h.apart _ (mem x hx) _ (mem y hy) e), fun x hx => h.notEmpty _ (mem x hx)⟩

/-! ## 1. Reading -/

/-- What a reader is told of a path. -/
inductive Answer where
  | nothing
  | value (digest : Digest32) (bytes : ByteArray)
  | record (digest : Digest32) (bytes : ByteArray)
  | container (digest : Digest32) (kind : Kind) (count : Nat)

/-- The answer for what is there, in a private state under its blind. -/
def Tree.says (t : Tree) : Read Answer := match t.bare with
  | .value b => .ok (.value (t.digest blake) b)
  | .record b => .ok (.record (t.digest blake) b)
  | .top k n _ => .ok (.container (t.digest blake) k n)
  | .stub d => .error (.missing d)
  | _ => .error (.edit "not a node")

/-- The answer at a path. `missing` is an error, so it is neither `nothing` nor any other answer. Nothing lies more
    than 256 steps down, so there one need not look. -/
def Tree.answer (t : Tree) (path : List ByteArray) : Read Answer := if maxDepth < path.length then .ok .nothing else do
  match ← t.at blake path with
  | none => return .nothing
  | some t => t.says

theorem opened_ok {root : Digest32} {b : ByteArray} {limits : WitnessLimits} {w : Tree} (h : openWitness root b limits = .ok w) :
    w.good = true ∧ w.digest blake = root := by
  unfold openWitness at h
  cases e : readWitness b limits with
  | error => rw [e] at h; cases h
  | ok t =>
    rw [e] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · split at h <;> cases h
      exact ⟨Bool.eq_true_of_ne_false ‹_›, ‹_›⟩

theorem says_shows {w t : Tree} (h : Opens blake w t) (seen : w.isStub = false) : Shows Eq w.says t.says := by
  unfold Tree.says
  rw [h.digest]
  cases h with
  | stub => cases seen
  | blind _ h => cases h <;> first | exact .error | exact .ok rfl | trivial
  | _ => first | exact .error | exact .ok rfl

theorem answer_shows (path : List ByteArray) {w t : Tree} (h : Opens blake w t) : Shows Eq (w.answer path) (t.answer path) := by
  unfold Tree.answer
  split
  · exact .ok rfl
  refine (at_shows path h).bind fun a b r => ?_
  obtain ⟨r, seen⟩ := r
  cases r with
  | none => exact .pure rfl
  | some h => exact says_shows h (seen _ rfl)

/-- What is at a place has something to say. -/
theorem says_ok {t : Tree} (good : t.good = true) (seen : t.isStub = false) : ∃ x, t.says = .ok x := by
  unfold Tree.good at good
  cases t with
  | blind s t =>
    simp only [Tree.fits, Bool.and_eq_true] at good
    have := good.2
    cases t <;> first | exact ⟨_, rfl⟩ | (simp [Tree.fits, Place.takesBlind] at this)
  | stub => cases seen
  | value | record | top => exact ⟨_, rfl⟩
  | _ => simp [Tree.fits] at good

theorem answer_clear (path : List ByteArray) {t : Tree} (good : t.good = true) : Clear (fun _ => True) (t.answer path) := by
  unfold Tree.answer
  split
  · trivial
  have := at_clear (hash := blake) path good
  revert this
  cases t.at blake path with
  | error e => cases e <;> exact id
  | ok x => cases x with
    | none => exact fun _ => trivial
    | some v =>
      intro h
      obtain ⟨g, s⟩ := h v rfl
      obtain ⟨x, e⟩ := says_ok g s
      show Clear _ v.says
      rw [e]
      trivial

/-- Two witnesses for one root never give different answers, "not there" included. No state with that root is
    assumed to exist: the root may be anybody's. -/
theorem one_answer {root : Digest32} {a b : ByteArray} {la lb : WitnessLimits} {v w : Tree} {path : List ByteArray} {x y : Answer}
    (first : openWitness root a la = .ok v) (second : openWitness root b lb = .ok w) (apart : NoCollision (v.inputs ++ w.inputs))
    (one : v.answer path = .ok x) (other : w.answer path = .ok y) : x = y := by
  obtain ⟨gv, rv⟩ := opened_ok first
  obtain ⟨gw, rw_⟩ := opened_ok second
  obtain ⟨u, hv, hw⟩ := merge_good gv gw (rv.trans rw_.symm) (apart.nodes gv gw)
  have a := answer_shows path hv
  have b := answer_shows path hw
  rw [one] at a
  rw [other] at b
  obtain ⟨_, e, rfl⟩ := a
  obtain ⟨_, e', rfl⟩ := b
  exact Except.ok.inj (e.symm.trans e')

/-- What a witness answers, the whole state with that root answers. -/
theorem read_sound {root : Digest32} {b : ByteArray} {limits : WitnessLimits} {w t : Tree} {path : List ByteArray} {x : Answer}
    (opened : openWitness root b limits = .ok w) (state : t.good = true) (rooted : t.digest blake = root) (apart : NoCollision (w.inputs ++ t.inputs))
    (whole : t.whole = true) (read : w.answer path = .ok x) : t.answer path = .ok x := by
  obtain ⟨gw, rw_⟩ := opened_ok opened
  obtain ⟨u, hw, ht⟩ := merge_good gw state (rw_.trans rooted.symm) (apart.nodes gw state)
  cases ht.of_whole whole
  have a := answer_shows path hw
  rw [read] at a
  obtain ⟨_, e, rfl⟩ := a
  exact e

/-- The only other thing a witness can say is that a part is missing. -/
theorem answer_or_missing {root : Digest32} {b : ByteArray} {limits : WitnessLimits} {w : Tree} (opened : openWitness root b limits = .ok w)
    (path : List ByteArray) : (∃ x, w.answer path = .ok x) ∨ ∃ d, w.answer path = .error (.missing d) := by
  have := answer_clear path (opened_ok opened).1
  revert this
  cases w.answer path with
  | ok x => exact fun _ => .inl ⟨x, rfl⟩
  | error e => cases e with
    | missing d => exact fun _ => .inr ⟨d, rfl⟩
    | _ => exact False.elim

/-- The whole state always answers. -/
theorem whole_answers {t : Tree} (state : t.good = true) (whole : t.whole = true) (path : List ByteArray) : ∃ x, t.answer path = .ok x := by
  have clear := answer_clear path state
  have none_ := whole_at (hash := blake) path whole
  revert clear
  cases e : t.answer path with
  | ok x => exact fun _ => ⟨x, rfl⟩
  | error e' => cases e' with
    | missing d =>
      intro _
      unfold Tree.answer at e
      split at e
      · cases e
      have c := at_clear (hash := blake) path state
      cases h : t.at blake path with
      | error f =>
        rw [h] at e
        cases e
        exact absurd h (none_ d)
      | ok x =>
        rw [h] at e c
        cases x with
        | none => cases e
        | some v =>
          obtain ⟨x, e'⟩ := says_ok (c v rfl).1 (c v rfl).2
          exact absurd (e'.symm.trans e) (by simp)
    | _ => exact False.elim

/-! ## 2. Changing -/

/-- An edit that a witness lets through gives the root that the same edit gives on the whole state. -/
theorem edit_sound {root : Digest32} {b : ByteArray} {limits : WitnessLimits} {w w' t : Tree} {edits : List (List ByteArray × Edits)} {s : Option Secrets}
    (opened : openWitness root b limits = .ok w) (state : t.good = true) (whole : t.whole = true) (rooted : t.digest blake = root)
    (apart : NoCollision (w.inputs ++ t.inputs)) (edited : w.edited blake edits s = .ok w') :
    ∃ t', t.edited blake edits s = .ok t' ∧ t'.digest blake = w'.digest blake := by
  obtain ⟨gw, rw_⟩ := opened_ok opened
  obtain ⟨u, hw, ht⟩ := merge_good gw state (rw_.trans rooted.symm) (apart.nodes gw state)
  cases ht.of_whole whole
  have a := treeEdited_shows hw edits s
  rw [edited] at a
  obtain ⟨t', e, o⟩ := a
  exact ⟨t', e, o.digest.symm⟩

/-- An edit that a witness refuses for any other reason than a missing part, the whole state refuses for the same. -/
theorem refusal_sound {root : Digest32} {b : ByteArray} {limits : WitnessLimits} {w t : Tree} {edits : List (List ByteArray × Edits)} {s : Option Secrets} {e : Err}
    (opened : openWitness root b limits = .ok w) (state : t.good = true) (whole : t.whole = true) (rooted : t.digest blake = root)
    (apart : NoCollision (w.inputs ++ t.inputs)) (refused : w.edited blake edits s = .error e) (shown : ∀ d, e ≠ .missing d) :
    t.edited blake edits s = .error e := by
  obtain ⟨gw, rw_⟩ := opened_ok opened
  obtain ⟨u, hw, ht⟩ := merge_good gw state (rw_.trans rooted.symm) (apart.nodes gw state)
  cases ht.of_whole whole
  have a := treeEdited_shows hw edits s
  rw [refused] at a
  cases e with
  | missing d => exact absurd rfl (shown d)
  | _ => exact a

/-- Two witnesses for one root never lead to different roots, whoever made that root. -/
theorem one_next {root : Digest32} {a b : ByteArray} {la lb : WitnessLimits} {v w v' w' : Tree} {edits : List (List ByteArray × Edits)} {s : Option Secrets}
    (first : openWitness root a la = .ok v) (second : openWitness root b lb = .ok w) (apart : NoCollision (v.inputs ++ w.inputs))
    (one : v.edited blake edits s = .ok v') (other : w.edited blake edits s = .ok w') : v'.digest blake = w'.digest blake := by
  obtain ⟨gv, rv⟩ := opened_ok first
  obtain ⟨gw, rw_⟩ := opened_ok second
  obtain ⟨u, hv, hw⟩ := merge_good gv gw (rv.trans rw_.symm) (apart.nodes gv gw)
  have a := treeEdited_shows hv edits s
  have b := treeEdited_shows hw edits s
  rw [one] at a
  rw [other] at b
  obtain ⟨_, e, o⟩ := a
  obtain ⟨_, e', o'⟩ := b
  cases Except.ok.inj (e.symm.trans e')
  exact o.digest.trans o'.digest.symm

/-! ## 3. Many steps

`edit_sound` asks for a state with nothing missing. Building one gives one, and so does editing one, so both
theorems hold for a run of any length. -/

theorem built_state {v : Val} {s : Option Secrets} {t : Tree} (built : treeOf blake v s = .ok t) : t.good = true ∧ t.whole = true :=
  have := treeOf_keeps blake_size v built
  ⟨this.good, this.2⟩

theorem edited_state {t t' : Tree} {edits : List (List ByteArray × Edits)} {s : Option Secrets} (state : t.good = true) (whole : t.whole = true)
    (edited : t.edited blake edits s = .ok t') : t'.good = true ∧ t'.whole = true :=
  have := treeEdited_keeps (hid := t.isBlind) blake_size ⟨state, whole⟩ edited
  ⟨this.good, this.2⟩

/-- One root, one content: two whole states with one root are the same. -/
theorem one_root_one_state {a b : Tree} (ga : a.good = true) (gb : b.good = true) (wa : a.whole = true) (wb : b.whole = true)
    (same : a.digest blake = b.digest blake) (apart : NoCollision (a.inputs ++ b.inputs)) : a = b :=
  one_state ga gb wa wb same (apart.nodes ga gb)

/-- One content, one root: two whole states that say the same at every place have one root, however they were made. -/
theorem one_content_one_root {a b : Tree} (ga : a.good = true) (gb : b.good = true) (wa : a.whole = true) (wb : b.whole = true)
    (same : ∀ ways, a.look ways = b.look ways) : a.digest blake = b.digest blake := by
  -- What is open at the root shows which kind of state it is
  have kind : a.isBlind = b.isBlind := by
    have face := same []
    simp only [Tree.look] at face
    cases a <;> cases b <;> first | rfl | (simp [Tree.face] at face; done) | cases wa | cases wb | (simp [Tree.good, Tree.fits] at ga gb; done)
  unfold Tree.good at ga gb
  rw [← kind] at gb
  rw [same_content (.item _) (good_item ga wa).1 wa (good_item gb wb).1 wb same]

end ChronologLedger.StateTree

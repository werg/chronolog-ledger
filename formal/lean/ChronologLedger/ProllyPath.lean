import ChronologLedger.Canonical
import ChronologLedger.Objects
import ChronologLedger.Prolly
import ChronologLedger.Order

/-!
# A path into a prolly tree

What Chronolog's `verifyProllyProof` checks for the ledger's tables: that an entry is in the tree with a
root, or that no entry has a key, from the hashes beside the way down to one entry or two. `checkProof`
transcribes it and `readProof` the decoder of its input; `conformance/prolly-parity.test.ts` runs both on
the same proofs, real and tampered with.

`proof_sound`: if the root is that of a tree over `entries`, what an accepted path says is true of
`entries`. The one assumption is that among the strings hashed in this check and in building this tree,
no two different ones have the same SHA-256.
-/

namespace ChronologLedger.Prolly

/-! ## The check -/

/-- A subtree beside the way down: how many entries it has, and its hash. -/
structure Step where
  left : Bool
  count : Nat
  hash : Digest32
structure EntryPath where
  key : ByteArray
  valueHash : Digest32
  /-- From the leaf up; within each node from the entry up. -/
  levels : List (List Step)
inductive Path where
  | present (value : ByteArray) (e : EntryPath)
  | empty
  | belowMin (right : EntryPath)
  | aboveMax (left : EntryPath)
  | between (left right : EntryPath)
/-- What Chronolog calls a prolly proof: the header the root is the hash of, a key, and the way down. -/
structure Proof where
  header : Header
  key : ByteArray
  path : Path

/-- Where a check has come to: a subtree's hash, how many entries it has, how many are before the one
    looked for, and every string hashed so far. -/
structure Reached where
  hash : Digest32
  count : Nat
  before : Nat
  hashed : List ByteArray

def climb (total : Nat) (a : Reached) (s : Step) : Result Reached := do
  require (1 ≤ s.count ∧ s.hash.size = 32 ∧ a.count + s.count ≤ total) "prolly:bad_step"
  let string ← if s.left then innerString s.count s.hash a.count a.hash else innerString a.count a.hash s.count s.hash
  return ⟨sha256 string, if s.left then s.count + a.count else a.count + s.count, if s.left then a.before + s.count else a.before, string :: a.hashed⟩
def climbNode (total level : Nat) (a : Reached) (ss : List Step) : Result Reached := do
  let top ← steps (climb total) a ss
  let string ← nodeString level top.count top.hash
  return ⟨sha256 string, top.count, top.before, string :: top.hashed⟩
def climbTree (total : Nat) : Nat → Reached → List (List Step) → Result Reached
  | _, a, [] => .ok a
  | level, a, ss :: rest => do climbTree total (level + 1) (← climbNode total level a ss) rest

/-- The entry `p` ends at is in the tree `h` is the header of; its place there. -/
def follow (h : Header) (p : EntryPath) : Result Reached := do
  require (p.levels.length = h.height + 1) "prolly:levels"
  let string ← entryString p.key p.valueHash
  let a ← climbTree h.count 0 ⟨sha256 string, 1, 0, [string]⟩ p.levels
  require (a.count = h.count ∧ a.hash = h.merkleRoot ∧ a.before < h.count) "prolly:merkle_root"
  return a

/-- The entry of `key` is `value`, or there is none. Returns every string hashed. -/
def checkProof (root : Digest32) (key : ByteArray) (value : Option ByteArray) (p : Proof) : Result (List ByteArray) := do
  let string ← p.header.string
  require (sha256 string = root ∧ p.key = key) "prolly:root"
  match value, p.path with
  | some v, .present w e => do
    let held ← casString v []
    require (w = v ∧ e.key = key ∧ sha256 held = e.valueHash) "prolly:entry"
    let at_ ← follow p.header e
    return string :: held :: at_.hashed
  | none, .empty => do
    require (p.header.count = 0 ∧ p.header.merkleRoot = emptyMerkleRoot) "prolly:not_empty"
    return [string]
  | none, .belowMin r => do
    let at_ ← follow p.header r
    require (at_.before = 0 ∧ bytesLT key r.key) "prolly:not_below"
    return string :: at_.hashed
  | none, .aboveMax l => do
    let at_ ← follow p.header l
    require (at_.before + 1 = p.header.count ∧ bytesLT l.key key) "prolly:not_above"
    return string :: at_.hashed
  | none, .between l r => do
    let a ← follow p.header l
    let b ← follow p.header r
    require (b.before = a.before + 1 ∧ bytesLT l.key key ∧ bytesLT key r.key) "prolly:not_between"
    return string :: (a.hashed ++ b.hashed)
  | _, _ => .error "prolly:kind"

/-- `chronolog-prolly-proof/v1`, of an order-keyed tree in the tables' domain. -/
def readProof (raw : ByteArray) : Result Proof := do
  let v ← decodeLedgerCbor raw
  let safe := Read.upTo (2^53 - 1)
  let field := fun (name : String) => match v.field? name with
    | some x => Except.ok x
    | none => .error Read.invalid
  let step := fun
    | .array [side, count, hash] => do return Step.mk ((← Read.upTo 1 side) == 0) (← safe count) (← Read.digest hash)
    | _ => .error Read.invalid
  let entry := fun
    | .array [key, valueHash, levels] => do return EntryPath.mk (← Read.bytes key) (← Read.digest valueHash) (← Read.list (Read.list step) levels)
    | _ => .error Read.invalid
  let .array [mode, dom, .array [target, min, max], count, height, merkleRoot, node] ← field "rootHeader" | throw Read.invalid
  let h : Header := ⟨(← safe target, ← safe min, ← safe max), ← safe count, ← safe height, ← Read.digest merkleRoot, ← Read.bytes node⟩
  require ((← Read.text (← field "format")) = "chronolog-prolly-proof/v1" ∧ (← Read.text mode) = "order-keyed" ∧ (← Read.text dom) = domain) Read.invalid
  require (2 ≤ h.chunker.2.1 ∧ h.chunker.2.1 ≤ h.chunker.1 ∧ h.chunker.1 ≤ h.chunker.2.2) Read.invalid
  require (if h.count = 0 then h.height = 0 ∧ h.node.size = 0 else h.node.size = 32) Read.invalid
  let key ← Read.bytes (← field "key")
  if (← Read.text (← field "kind")) == "inclusion" then return ⟨h, key, .present (← Read.bytes (← field "value")) (← entry (← field "entry"))⟩
  require ((← Read.text (← field "kind")) = "absence") Read.invalid
  match ← Read.text (← field "reason"), v.field? "left", v.field? "right" with
  | "empty", none, none => return ⟨h, key, .empty⟩
  | "below-min", none, some r => return ⟨h, key, .belowMin (← entry r)⟩
  | "above-max", some l, none => return ⟨h, key, .aboveMax (← entry l)⟩
  | "between", some l, some r => return ⟨h, key, .between (← entry l) (← entry r)⟩
  | _, _, _ => throw Read.invalid

/-! ## What building the tree hashes, of what a check hashes too -/

def made (string : Result ByteArray) : List ByteArray := match string with
  | .ok b => [b]
  | .error _ => []

def binaryHashed : Nat → List (Nat × Digest32) → List ByteArray
  | _, [] => []
  | _, [_] => []
  | 0, _ => []
  | fuel+1, xs =>
    let k := splitPoint xs.length
    binaryHashed fuel (xs.take k) ++ (binaryHashed fuel (xs.drop k) ++ match binaryRoot fuel (xs.take k), binaryRoot fuel (xs.drop k) with
      | .ok l, .ok r => made (innerString l.1 l.2 r.1 r.2)
      | _, _ => [])
def nodeHashed (level : Nat) (items : List (Nat × Digest32)) : List ByteArray :=
  binaryHashed items.length items ++ match binaryRoot items.length items with
    | .ok (c, r) => made (nodeString level c r)
    | .error _ => []
def leafItem (p : ByteArray × Digest32) : Result (Nat × Digest32) := do return (1, ← entryHash p.1 p.2)
def leafHashed (entries : List (ByteArray × Digest32)) : List ByteArray :=
  entries.flatMap (fun p => made (entryString p.1 p.2)) ++ match entries.mapM leafItem with
    | .ok items => nodeHashed 0 items
    | .error _ => []
def branchHashed (level : Nat) (children : List Child) : List ByteArray := nodeHashed level (children.map fun c => (c.count, c.merkleHash))
def levelsHashed : Nat → Nat → List Child → List ByteArray
  | _, _, [] => []
  | _, _, [_] => []
  | 0, _, _ => []
  | fuel+1, height, children => (chunk children (·.maxKey) (height + 1)).flatMap (branchHashed (height + 1)) ++
    match (chunk children (·.maxKey) (height + 1)).mapM (branch (height + 1)) with
      | .ok next => levelsHashed fuel (height + 1) next
      | .error _ => []
/-- The values, the entries and the hashes over them, and the header. -/
def treeHashed (entries : List (ByteArray × ByteArray)) : List ByteArray :=
  (sortedEntries entries).flatMap (fun p => made (casString p.2 [])) ++ ((match (sortedEntries entries).mapM hashValue with
    | .ok hashed => (chunk hashed Prod.fst 0).flatMap leafHashed ++ match (chunk hashed Prod.fst 0).mapM leaf with
      | .ok leaves => levelsHashed leaves.length 0 leaves
      | .error _ => []
    | .error _ => []) ++ match header entries with
      | .ok h => made h.string
      | .error _ => [])

/-- No two different strings among these have the same hash. -/
def NoCollision (strings : List ByteArray) : Prop := ∀ a ∈ strings, ∀ b ∈ strings, sha256 a = sha256 b → a = b

/-! ## The tree, by its hashes -/

/-- `h` is the hash of the string `m`, one of `S`. -/
def Hashes (S : ByteArray → Prop) (m : Result ByteArray) (h : Digest32) : Prop := ∃ b, m = .ok b ∧ S b ∧ h = sha256 b

abbrev Leaf := ByteArray × Digest32

/-- A binary tree of hashes over items `P` holds for: how many entries, the hash at its top, the entries. -/
inductive Bin (S : ByteArray → Prop) (P : Nat → Digest32 → List Leaf → Prop) : Nat → Digest32 → List Leaf → Prop
  | item {c : Nat} {h : Digest32} {es : List Leaf} (is : P c h es) : Bin S P c h es
  | inner {lc rc : Nat} {lh rh h : Digest32} {ls rs : List Leaf} (left : Bin S P lc lh ls) (right : Bin S P rc rh rs)
      (top : Hashes S (innerString lc lh rc rh) h) : Bin S P (lc + rc) h (ls ++ rs)

def Entry (S : ByteArray → Prop) (c : Nat) (h : Digest32) (es : List Leaf) : Prop := c = 1 ∧ ∃ e : Leaf, es = [e] ∧ Hashes S (entryString e.1 e.2) h
def Node (S : ByteArray → Prop) : Nat → Nat → Digest32 → List Leaf → Prop
  | 0, c, h, es => ∃ r, Bin S (Entry S) c r es ∧ Hashes S (nodeString 0 c r) h
  | l+1, c, h, es => ∃ r, Bin S (Node S l) c r es ∧ Hashes S (nodeString (l+1) c r) h

theorem bin_count {S : ByteArray → Prop} {P : Nat → Digest32 → List Leaf → Prop} (each : ∀ c h es, P c h es → c = es.length) {c : Nat} {h : Digest32} {es : List Leaf}
    (b : Bin S P c h es) : c = es.length := by
  induction b with
  | item is => exact each _ _ _ is
  | inner _ _ _ l r => simp [← l, ← r]
theorem node_count {S : ByteArray → Prop} : ∀ {l c : Nat} {h : Digest32} {es : List Leaf}, Node S l c h es → c = es.length
  | 0, _, _, _, ⟨_, b, _⟩ => bin_count (by rintro c h es ⟨rfl, e, rfl, _⟩; rfl) b
  | _+1, _, _, _, ⟨_, b, _⟩ => bin_count (fun _ _ _ n => node_count n) b

/-! ## Strings are read one way -/

theorem tagged_ok {tag : String} {v : CborVal} {s : ByteArray} : tagged tag v = .ok s ↔ ∃ b, encodeLedgerCbor v = .ok b ∧ s = tag.toUTF8 ++ b := by
  unfold tagged
  cases encodeLedgerCbor v <;> simp [Except.map, eq_comm]

theorem tagged_inj {tag : String} {v w : CborVal} {s : ByteArray} (pv : Plain v) (pw : Plain w) (hv : tagged tag v = .ok s) (hw : tagged tag w = .ok s) : v = w := by
  obtain ⟨a, ha, rfl⟩ := tagged_ok.mp hv
  obtain ⟨b, hb, e⟩ := tagged_ok.mp hw
  obtain ⟨_, rfl⟩ := split_bytes e rfl
  exact plain_inj pv pw ha hb

theorem flat {xs : List CborVal} (h : ∀ x ∈ xs, Plain x) : Plain (.array xs) := .array h
macro "plain" : tactic => `(tactic| (refine flat fun x hx => ?_; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> constructor))

theorem entry_inj {k k' : ByteArray} {v v' : Digest32} {s : ByteArray} (h : entryString k v = .ok s) (h' : entryString k' v' = .ok s) : k = k' ∧ v = v' := by
  have := tagged_inj (flat (by simp; exact ⟨.bytes _, .bytes _⟩)) (flat (by simp; exact ⟨.bytes _, .bytes _⟩)) h h'
  simpa using this
theorem inner_inj {a b a' b' : Nat} {x y x' y' : Digest32} {s : ByteArray} (h : innerString a x b y = .ok s) (h' : innerString a' x' b' y' = .ok s) :
    a = a' ∧ x = x' ∧ b = b' ∧ y = y' := by
  have := tagged_inj (flat (by simp; exact ⟨.uint _, .bytes _, .uint _, .bytes _⟩)) (flat (by simp; exact ⟨.uint _, .bytes _, .uint _, .bytes _⟩)) h h'
  simpa using this
theorem node_inj {l c l' c' : Nat} {r r' : Digest32} {s : ByteArray} (h : nodeString l c r = .ok s) (h' : nodeString l' c' r' = .ok s) : l = l' ∧ c = c' ∧ r = r' := by
  have := tagged_inj (flat (by simp; exact ⟨.uint _, .uint _, .bytes _⟩)) (flat (by simp; exact ⟨.uint _, .uint _, .bytes _⟩)) h h'
  simpa using this

/-- The letter in which the tags differ. -/
theorem tag_letter {tag : String} {v : CborVal} {s : ByteArray} (h : tagged tag v = .ok s) (long : 17 < tag.toUTF8.data.toList.length) :
    s.data.toList[17]? = tag.toUTF8.data.toList[17]? := by
  obtain ⟨b, _, rfl⟩ := tagged_ok.mp h
  rw [ByteArray.data_append, Array.toList_append, List.getElem?_append_left long]
theorem entry_not_inner {k : ByteArray} {v : Digest32} {a b : Nat} {x y : Digest32} {s : ByteArray} (h : entryString k v = .ok s) (h' : innerString a x b y = .ok s) : False := by
  have e := (tag_letter h (by decide)).symm.trans (tag_letter h' (by decide))
  exact absurd e (by decide)
theorem node_not_inner {l c : Nat} {r : Digest32} {a b : Nat} {x y : Digest32} {s : ByteArray} (h : nodeString l c r = .ok s) (h' : innerString a x b y = .ok s) : False := by
  have e := (tag_letter h (by decide)).symm.trans (tag_letter h' (by decide))
  exact absurd e (by decide)

/-! ## An accepted path follows the tree -/

theorem climb_ok {total : Nat} {a b : Reached} {s : Step} (h : climb total a s = .ok b) :
    ∃ string, (if s.left then innerString s.count s.hash a.count a.hash else innerString a.count a.hash s.count s.hash) = .ok string ∧
      b = ⟨sha256 string, if s.left then s.count + a.count else a.count + s.count, if s.left then a.before + s.count else a.before, string :: a.hashed⟩ := by
  simp only [climb, bind_ok, require_ok] at h
  obtain ⟨_, _, h⟩ := h
  split at h <;> simp only [bind_ok, pure_ok, Except.ok.injEq] at h <;> obtain ⟨string, hs, rfl⟩ := h <;> rename_i side <;>
    exact ⟨string, by simpa only [side, Bool.false_eq_true, ↓reduceIte] using hs, by simp only [side, Bool.false_eq_true, ↓reduceIte]⟩
theorem climbNode_ok {total level : Nat} {a b : Reached} {ss : List Step} (h : climbNode total level a ss = .ok b) :
    ∃ top string, steps (climb total) a ss = .ok top ∧ nodeString level top.count top.hash = .ok string ∧ b = ⟨sha256 string, top.count, top.before, string :: top.hashed⟩ := by
  simp only [climbNode, bind_ok, pure_ok, Except.ok.injEq] at h
  obtain ⟨top, h1, string, h2, rfl⟩ := h
  exact ⟨top, string, h1, h2, rfl⟩
theorem climbTree_append {total : Nat} {ss : List Step} : ∀ {xs : List (List Step)} {level : Nat} {a b : Reached}, climbTree total level a (xs ++ [ss]) = .ok b →
    ∃ m, climbTree total level a xs = .ok m ∧ climbNode total (level + xs.length) m ss = .ok b
  | [], level, a, b, h => by
    simp only [List.nil_append, climbTree, bind_ok, Except.ok.injEq] at h
    obtain ⟨m, h, rfl⟩ := h
    exact ⟨a, rfl, h⟩
  | x :: xs, level, a, b, h => by
    simp only [List.cons_append, climbTree, bind_ok] at h
    obtain ⟨m, h1, h2⟩ := h
    obtain ⟨m', h3, h4⟩ := climbTree_append h2
    refine ⟨m', by simp only [climbTree, bind_ok]; exact ⟨m, h1, h3⟩, ?_⟩
    rw [List.length_cons, show level + (xs.length + 1) = level + 1 + xs.length by omega]
    exact h4

theorem steps_hashed {total : Nat} : ∀ {ss : List Step} {a b : Reached}, steps (climb total) a ss = .ok b → ∀ x ∈ a.hashed, x ∈ b.hashed
  | [], a, b, h => by simp only [steps, Except.ok.injEq] at h; subst h; exact fun _ h => h
  | s :: ss, a, b, h => by
    simp only [steps, bind_ok] at h
    obtain ⟨m, h1, h2⟩ := h
    obtain ⟨_, _, rfl⟩ := climb_ok h1
    exact fun x hx => steps_hashed h2 x (List.mem_cons_of_mem _ hx)
theorem climbNode_hashed {total level : Nat} {a b : Reached} {ss : List Step} (h : climbNode total level a ss = .ok b) : ∀ x ∈ a.hashed, x ∈ b.hashed := by
  obtain ⟨_, _, h1, _, rfl⟩ := climbNode_ok h
  exact fun x hx => List.mem_cons_of_mem _ (steps_hashed h1 x hx)
theorem climbTree_hashed {total : Nat} : ∀ {xs : List (List Step)} {level : Nat} {a b : Reached}, climbTree total level a xs = .ok b → ∀ x ∈ a.hashed, x ∈ b.hashed
  | [], _, a, b, h => by simp only [climbTree, Except.ok.injEq] at h; subst h; exact fun _ h => h
  | x :: xs, _, a, b, h => by
    simp only [climbTree, bind_ok] at h
    obtain ⟨_, h1, h2⟩ := h
    exact fun x hx => climbTree_hashed h2 x (climbNode_hashed h1 x hx)

section walk
variable {S : ByteArray → Prop} (apart : ∀ a b, S a → S b → sha256 a = sha256 b → a = b)
include apart

/-- What is not the hash of two neighbours. -/
def Bottom (S : ByteArray → Prop) (h : Digest32) : Prop := ∀ a x b y s, innerString a x b y = .ok s → S s → h ≠ sha256 s

theorem entry_bottom {k : ByteArray} {v : Digest32} {h : Digest32} (is : Hashes S (entryString k v) h) : Bottom S h := by
  obtain ⟨s, hs, inS, rfl⟩ := is
  exact fun a x b y s' hs' inS' e => entry_not_inner hs (apart _ _ inS inS' e ▸ hs')
theorem node_bottom {l c : Nat} {r : Digest32} {h : Digest32} (is : Hashes S (nodeString l c r) h) : Bottom S h := by
  obtain ⟨s, hs, inS, rfl⟩ := is
  exact fun a x b y s' hs' inS' e => node_not_inner hs (apart _ _ inS inS' e ▸ hs')

/-- Steps that end at the top of a binary tree began at one of its items. -/
theorem steps_in {total : Nat} {P : Nat → Digest32 → List Leaf → Prop} (bottoms : ∀ c h es, P c h es → Bottom S h)
    (sizes : ∀ c h es, P c h es → c = es.length) {c : Nat} {h : Digest32} {es : List Leaf} (tree : Bin S P c h es) :
    ∀ {ss : List Step} {a b : Reached}, steps (climb total) a ss = .ok b → b.hash = h → b.count = c → (∀ x ∈ b.hashed, S x) → Bottom S a.hash →
      ∃ pre mid post, es = pre ++ mid ++ post ∧ b.before = a.before + pre.length ∧ P a.count a.hash mid := by
  induction tree with
  | @item c h es is =>
    intro ss a b run top size inS bottom
    rcases List.eq_nil_or_concat ss with rfl | ⟨init, s, rfl⟩
    · simp only [steps, Except.ok.injEq] at run
      subst run
      exact ⟨[], es, [], by simp, by simp, top ▸ size ▸ is⟩
    · rw [List.concat_eq_append] at run
      obtain ⟨m, _, last⟩ := steps_append.mp run
      simp only [steps, bind_ok, Except.ok.injEq] at last
      obtain ⟨_, last, rfl⟩ := last
      obtain ⟨string, hs, rfl⟩ := climb_ok last
      have here := inS string List.mem_cons_self
      split at hs
      · exact absurd top.symm (bottoms _ _ _ is _ _ _ _ _ hs here)
      · exact absurd top.symm (bottoms _ _ _ is _ _ _ _ _ hs here)
  | @inner lc rc lh rh h ls rs left right two il ir =>
    intro ss a b run top size inS bottom
    obtain ⟨t, ht, inT, rfl⟩ := two
    rcases List.eq_nil_or_concat ss with rfl | ⟨init, s, rfl⟩
    · simp only [steps, Except.ok.injEq] at run
      subst run
      exact absurd top (bottom _ _ _ _ _ ht inT)
    · rw [List.concat_eq_append] at run
      obtain ⟨m, first, last⟩ := steps_append.mp run
      simp only [steps, bind_ok, Except.ok.injEq] at last
      obtain ⟨_, last, rfl⟩ := last
      obtain ⟨string, hs, rfl⟩ := climb_ok last
      have same := apart _ _ (inS string List.mem_cons_self) inT top
      subst same
      have inS' : ∀ x ∈ m.hashed, S x := fun x hx => inS x (List.mem_cons_of_mem _ hx)
      split at hs
      · rename_i side
        obtain ⟨el, _, ec, eh⟩ := inner_inj hs ht
        obtain ⟨pre, mid, post, rfl, before, is⟩ := ir first eh ec inS' bottom
        exact ⟨ls ++ pre, mid, post, by simp, by
          have := bin_count sizes left
          simp only [side, ↓reduceIte, before, List.length_append]; omega, is⟩
      · rename_i side
        obtain ⟨ec, eh, _, _⟩ := inner_inj hs ht
        obtain ⟨pre, mid, post, rfl, before, is⟩ := il first eh ec inS' bottom
        exact ⟨pre, mid, post ++ rs, by simp, by simp [side, before], is⟩

/-- **A path that ends at a tree's top began at the entry with its number.** -/
theorem path_in {total : Nat} {k : ByteArray} {v : Digest32} {string : ByteArray} (start : entryString k v = .ok string) :
    ∀ (level : Nat) {levels : List (List Step)} {b : Reached} {es : List Leaf}, climbTree total 0 ⟨sha256 string, 1, 0, [string]⟩ levels = .ok b → levels.length = level + 1 →
      Node S level b.count b.hash es → (∀ x ∈ b.hashed, S x) → es[b.before]? = some (k, v) := by
  intro level
  induction level with
  | zero =>
    intro levels b es run len node inS
    match levels, len with
    | [ss], _ =>
      simp only [climbTree, bind_ok, Except.ok.injEq] at run
      obtain ⟨_, run, rfl⟩ := run
      have first : S string := inS _ (climbNode_hashed run _ List.mem_cons_self)
      obtain ⟨top, s, up, hs, rfl⟩ := climbNode_ok run
      obtain ⟨r, tree, t, ht, inT, e⟩ := node
      have same := apart _ _ (inS s List.mem_cons_self) inT e
      subst same
      obtain ⟨_, _, er⟩ := node_inj hs ht
      have hashes : Hashes S (entryString k v) (sha256 string) := ⟨string, start, first, rfl⟩
      obtain ⟨pre, mid, post, rfl, before, _, leaf, rfl, l, hl, inL, el⟩ := steps_in apart (fun _ _ _ ⟨_, _, _, is⟩ => entry_bottom apart is)
        (by rintro _ _ _ ⟨rfl, _, rfl, _⟩; rfl) tree up er rfl
        (fun x hx => inS x (List.mem_cons_of_mem _ hx)) (entry_bottom apart hashes)
      have same := apart _ _ first inL el
      subst same
      obtain ⟨rfl, rfl⟩ := entry_inj start hl
      simp only [Nat.zero_add] at before
      simp only [before, List.append_assoc]
      simp
  | succ level ih =>
    intro levels b es run len node inS
    rcases List.eq_nil_or_concat levels with rfl | ⟨init, ss, rfl⟩
    · simp at len
    · rw [List.concat_eq_append] at run
      have len : init.length = level + 1 := by simpa using len
      obtain ⟨m, below, run⟩ := climbTree_append run
      have sub := climbNode_hashed run
      obtain ⟨top, s, up, hs, rfl⟩ := climbNode_ok run
      obtain ⟨r, tree, t, ht, inT, e⟩ := node
      have same := apart _ _ (inS s List.mem_cons_self) inT e
      subst same
      obtain ⟨_, _, er⟩ := node_inj hs ht
      have bottom : Bottom S m.hash := by
        rcases List.eq_nil_or_concat init with rfl | ⟨init', ss', rfl⟩
        · simp at len
        · rw [List.concat_eq_append] at below
          obtain ⟨m', _, last⟩ := climbTree_append below
          obtain ⟨_, s', _, hs', rfl⟩ := climbNode_ok last
          exact node_bottom apart ⟨s', hs', inS _ (sub _ List.mem_cons_self), rfl⟩
      obtain ⟨pre, mid, post, rfl, before, is⟩ := steps_in apart (fun _ _ _ n => by
          cases level with
          | zero => obtain ⟨_, _, h⟩ := n; exact node_bottom apart h
          | succ => obtain ⟨_, _, h⟩ := n; exact node_bottom apart h) (fun _ _ _ n => node_count n) tree up er rfl
        (fun x hx => inS x (List.mem_cons_of_mem _ hx)) bottom
      have found := ih below len is (fun x hx => inS x (sub x hx))
      have lt := (List.getElem?_eq_some_iff.mp found).1
      simp only [before]
      rw [Nat.add_comm, List.append_assoc, List.getElem?_append_right (by omega), show pre.length + m.before - pre.length = m.before by omega,
        List.getElem?_append_left lt, found]

end walk

/-! ## The tree that is built -/

theorem made_mem {m : Result ByteArray} {b : ByteArray} (h : m = .ok b) : b ∈ made m := by subst h; exact List.mem_singleton_self _
theorem hashed_ok {m : Result ByteArray} {h : Digest32} (is : m.map sha256 = .ok h) : ∃ b, m = .ok b ∧ h = sha256 b := by
  cases m with
  | error => simp [Except.map] at is
  | ok b => simp only [Except.map, Except.ok.injEq] at is; exact ⟨b, rfl, is.symm⟩

variable {S : ByteArray → Prop}

theorem binary_in {P : Nat → Digest32 → List Leaf → Prop} : ∀ {fuel : Nat} {items : List (Nat × Digest32)} {ess : List (List Leaf)} {c : Nat} {h : Digest32},
    binaryRoot fuel items = .ok (c, h) → Each (fun it es => P it.1 it.2 es) items ess → (∀ b ∈ binaryHashed fuel items, S b) → Bin S P c h ess.flatten := by
  intro fuel
  induction fuel with
  | zero =>
    intro items ess c h root each inS
    match items, each with
    | [], _ => simp [binaryRoot, throw, throwThe, MonadExceptOf.throw] at root
    | [x], .cons one .nil => simp only [binaryRoot, pure_ok, Except.ok.injEq] at root; subst root; simpa using Bin.item one
    | _ :: _ :: _, _ => simp [binaryRoot, throw, throwThe, MonadExceptOf.throw] at root
  | succ fuel ih =>
    intro items ess c h root each inS
    match items, each with
    | [], _ => simp [binaryRoot, throw, throwThe, MonadExceptOf.throw] at root
    | [x], .cons one .nil => simp only [binaryRoot, pure_ok, Except.ok.injEq] at root; subst root; simpa using Bin.item one
    | x :: y :: rest, each =>
      simp only [binaryRoot, bind_ok, pure_ok, Except.ok.injEq, Prod.mk.injEq] at root
      obtain ⟨⟨lc, lh⟩, l, ⟨rc, rh⟩, r, top, t, rfl, rfl⟩ := root
      obtain ⟨s, hs, rfl⟩ := hashed_ok t
      simp only [binaryHashed, l, r] at inS
      have := Bin.inner (S := S) (ih l (each.take _) fun b hb => inS b (List.mem_append_left _ hb)) (ih r (each.drop _) fun b hb => inS b (List.mem_append_right _ (List.mem_append_left _ hb)))
        ⟨s, hs, inS s (List.mem_append_right _ (List.mem_append_right _ (made_mem hs))), rfl⟩
      rwa [← List.flatten_append, List.take_append_drop] at this

theorem node_in {P : Nat → Digest32 → List Leaf → Prop} {level : Nat} {items : List (Nat × Digest32)} {ess : List (List Leaf)} {c : Nat} {r h : Digest32}
    (root : binaryRoot items.length items = .ok (c, r)) (merkle : nodeMerkle level c r = .ok h) (each : Each (fun it es => P it.1 it.2 es) items ess)
    (inS : ∀ b ∈ nodeHashed level items, S b) : Bin S P c r ess.flatten ∧ Hashes S (nodeString level c r) h := by
  obtain ⟨s, hs, rfl⟩ := hashed_ok merkle
  simp only [nodeHashed, root] at inS
  exact ⟨binary_in root each fun b hb => inS b (List.mem_append_left _ hb), s, hs, inS s (List.mem_append_right _ (made_mem hs)), rfl⟩

theorem items_in : ∀ {es : List Leaf} {items : List (Nat × Digest32)}, Each (fun e it => leafItem e = .ok it) es items → (∀ e ∈ es, ∀ b ∈ made (entryString e.1 e.2), S b) →
    Each (fun it es => Entry S it.1 it.2 es) items (es.map fun e => [e])
  | [], _, .nil, _ => .nil
  | e :: es, _ :: _, .cons one rest, inS => by
    simp only [leafItem, bind_ok, pure_ok, Except.ok.injEq] at one
    obtain ⟨_, one, rfl⟩ := one
    obtain ⟨s, hs, rfl⟩ := hashed_ok one
    exact .cons ⟨rfl, e, rfl, s, hs, inS e List.mem_cons_self s (made_mem hs), rfl⟩ (items_in rest fun e he => inS e (List.mem_cons_of_mem _ he))
theorem singles : ∀ es : List Leaf, (es.map fun e => [e]).flatten = es
  | [] => rfl
  | e :: es => by simp [singles es]
theorem children_in {level : Nat} {children : List Child} {ess : List (List Leaf)} (each : Each (fun c es => Node S level c.count c.merkleHash es) children ess) :
    Each (fun it es => Node S level it.1 it.2 es) (children.map fun c => (c.count, c.merkleHash)) ess := by
  induction each with
  | nil => exact .nil
  | cons one _ ih => exact .cons one ih

theorem leaf_in {es : List Leaf} {x : Child} (h : leaf es = .ok x) (inS : ∀ b ∈ leafHashed es, S b) : Node S 0 x.count x.merkleHash es := by
  simp only [leaf, bind_ok] at h
  obtain ⟨items, h0, ⟨c, r⟩, h2, merkle, h3, _, _, h⟩ := h
  have h1 : es.mapM leafItem = .ok items := h0
  split at h
  · simp only [bind_ok, pure_ok, Except.ok.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    simp only [leafHashed, h1] at inS
    have each := items_in (mapM_each h1) fun e he b hb => inS b (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, he, hb⟩))
    have := node_in h2 h3 each fun b hb => inS b (List.mem_append_right _ hb)
    rw [singles] at this
    exact ⟨r, this⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem branch_in {level : Nat} {children : List Child} {ess : List (List Leaf)} {x : Child} (h : branch (level + 1) children = .ok x)
    (each : Each (fun c es => Node S level c.count c.merkleHash es) children ess) (inS : ∀ b ∈ branchHashed (level + 1) children, S b) :
    Node S (level + 1) x.count x.merkleHash ess.flatten := by
  simp only [branch, bind_ok] at h
  obtain ⟨⟨c, r⟩, h2, merkle, h3, _, _, h⟩ := h
  split at h
  · simp only [bind_ok, pure_ok, Except.ok.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact ⟨r, node_in h2 h3 (children_in each) inS⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- Cutting a list into chunks loses nothing. -/
theorem chunk_flatten {α : Type} (items : List α) (keyOf : α → ByteArray) (level : Nat) : (chunk items keyOf level).flatten = items := by
  have folds : ∀ (items : List α) (sofar : List (List α) × List α), (items.foldl (chunkStep keyOf level) sofar).1.flatten ++ (items.foldl (chunkStep keyOf level) sofar).2 =
      sofar.1.flatten ++ sofar.2 ++ items := by
    intro items
    induction items with
    | nil => simp
    | cons x xs ih =>
      intro sofar
      rw [List.foldl_cons, ih]
      unfold chunkStep
      dsimp only
      split <;> simp
  have := folds items ([], [])
  simp only [List.flatten_nil, List.nil_append] at this
  unfold chunk
  dsimp only
  split
  · rename_i e
    rw [List.isEmpty_iff.mp e, List.append_nil] at this
    exact this
  · simpa using this

theorem levels_in : ∀ {fuel level : Nat} {children : List Child} {ess : List (List Leaf)} {height : Nat} {top : Child}, levels fuel level children = .ok (height, top) →
    Each (fun c es => Node S level c.count c.merkleHash es) children ess → (∀ b ∈ levelsHashed fuel level children, S b) → Node S height top.count top.merkleHash ess.flatten := by
  intro fuel
  induction fuel with
  | zero =>
    intro level children ess height top h each inS
    match children, each with
    | [], _ => simp [levels, throw, throwThe, MonadExceptOf.throw] at h
    | [x], .cons one .nil => simp only [levels, pure_ok, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simpa using one
    | _ :: _ :: _, _ => simp [levels, throw, throwThe, MonadExceptOf.throw] at h
  | succ fuel ih =>
    intro level children ess height top h each inS
    match children, each with
    | [], _ => simp [levels, throw, throwThe, MonadExceptOf.throw] at h
    | [x], .cons one .nil => simp only [levels, pure_ok, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simpa using one
    | x :: y :: rest, each =>
      simp only [levels, bind_ok] at h
      obtain ⟨next, h1, h2⟩ := h
      simp only [levelsHashed, h1] at inS
      rw [← chunk_flatten (x :: y :: rest) (·.maxKey) (level + 1)] at each
      obtain ⟨esss, e, each⟩ := Each.split each
      have := ih (ess := esss.map List.flatten) h2 (by
        have built := mapM_each h1
        have inC : ∀ cs ∈ chunk (x :: y :: rest) (·.maxKey) (level + 1), ∀ b ∈ branchHashed (level + 1) cs, S b :=
          fun cs hcs b hb => inS b (List.mem_append_left _ (List.mem_flatMap.mpr ⟨cs, hcs, hb⟩))
        clear h1 h2 e inS
        generalize chunk (x :: y :: rest) (·.maxKey) (level + 1) = chunks at built each inC
        induction built generalizing esss with
        | nil => cases each; exact .nil
        | cons one _ ih =>
          cases each with
          | cons each more => exact .cons (branch_in one each (inC _ List.mem_cons_self)) (ih _ more fun cs hcs => inC cs (List.mem_cons_of_mem _ hcs))) fun b hb => inS b (List.mem_append_right _ hb)
      rwa [← List.flatten_flatten, e] at this

/-! ## What an accepted path says -/

theorem toList_data (b : ByteArray) : b.toList = b.data.toList := by
  have go : ∀ (n i : Nat) (r : List UInt8), b.size - i = n → ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    intro n
    induction n with
    | zero =>
      intro i r e
      rw [ByteArray.toList.loop, ite_eq_right (by omega), List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact Nat.le_of_sub_eq_zero e), List.append_nil]
    | succ n ih =>
      intro i r e
      have lt : i < b.data.toList.length := by rw [Array.length_toList]; exact Nat.lt_of_sub_eq_succ e
      rw [ByteArray.toList.loop, ite_eq_left (by omega), ih (i + 1) _ (by omega), List.drop_eq_getElem_cons lt, List.reverse_cons, List.append_assoc]
      have lt' : i < b.data.size := by simpa using lt
      have same : b.get! i = b.data.toList[i] := by
        show b.data[i]! = _
        rw [getElem!_pos b.data i lt', Array.getElem_toList]
      rw [same]; rfl
  have := go _ 0 [] rfl
  rwa [List.reverse_nil, List.nil_append, List.drop_zero] at this

theorem bytes_total (a b : ByteArray) : bytesLT a b = true ∨ a = b ∨ bytesLT b a = true := by
  simp only [bytesLT, decide_eq_true_eq]
  rcases Std.lt_trichotomy a.toList b.toList with h | h | h
  · exact .inl h
  · rw [toList_data, toList_data] at h
    exact .inr (.inl (ByteArray.ext (Array.toList_inj.mp h)))
  · exact .inr (.inr h)

abbrev Entries := List (ByteArray × ByteArray)
private def put (acc : Entries) (e : ByteArray × ByteArray) : Entries := if acc.any (·.1 == e.1) then acc else e :: acc
private theorem put_all : ∀ (xs acc : Entries), (acc.map Prod.fst).Nodup →
    ((xs.foldl put acc).map Prod.fst).Nodup ∧ (∀ x ∈ xs.foldl put acc, x ∈ acc ∨ x ∈ xs) ∧ ∀ k, k ∈ acc.map Prod.fst ∨ k ∈ xs.map Prod.fst → k ∈ (xs.foldl put acc).map Prod.fst
  | [], acc, once => ⟨once, fun _ h => .inl h, fun _ h => by simpa using h⟩
  | x :: xs, acc, once => by
    rw [List.foldl_cons]
    by_cases known : x.1 ∈ acc.map Prod.fst
    · have e : put acc x = acc := by
        obtain ⟨y, hy, e⟩ := List.mem_map.mp known
        exact ite_eq_left (List.any_eq_true.mpr ⟨y, hy, by simp [e]⟩)
      obtain ⟨a, b, c⟩ := put_all xs acc once
      rw [e]
      refine ⟨a, fun y hy => (b y hy).imp_right (List.mem_cons_of_mem _), fun k hk => c k ?_⟩
      rcases hk with h | h
      · exact .inl h
      · rcases List.mem_cons.mp (by simpa only [List.map_cons] using h) with rfl | h
        · exact .inl known
        · exact .inr h
    · have e : put acc x = x :: acc := by
        refine ite_eq_right fun h => known ?_
        obtain ⟨y, hy, e⟩ := List.any_eq_true.mp h
        exact List.mem_map.mpr ⟨y, hy, by simpa using e⟩
      obtain ⟨a, b, c⟩ := put_all xs (x :: acc) (by rw [List.map_cons]; exact List.nodup_cons.mpr ⟨known, once⟩)
      rw [e]
      refine ⟨a, fun y hy => ?_, fun k hk => c k ?_⟩
      · rcases b y hy with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inr List.mem_cons_self
          · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
      · rcases hk with h | h
        · exact .inl (by rw [List.map_cons]; exact List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.mp (by simpa only [List.map_cons] using h) with rfl | h
          · exact .inl (by rw [List.map_cons]; exact List.mem_cons_self)
          · exact .inr h

/-- The entries in the tree's order: the same keys, each once, ascending. -/
theorem sortedEntries_ok (entries : Entries) : (∀ x ∈ sortedEntries entries, x ∈ entries) ∧ (∀ k ∈ entries.map Prod.fst, k ∈ (sortedEntries entries).map Prod.fst) ∧
    (sortedEntries entries).Pairwise (fun a b => bytesLT a.1 b.1 = true) := by
  have all := put_all entries.reverse [] List.nodup_nil
  have is : lastWrites entries = entries.reverse.foldl put [] := rfl
  rw [← is] at all
  obtain ⟨once, sub, keys⟩ := all
  have perm : (sortedEntries entries).Perm (lastWrites entries) := List.mergeSort_perm _ _
  refine ⟨fun x hx => by simpa using sub x (perm.subset hx), fun k hk => (perm.map Prod.fst).symm.subset (keys k (.inr (by simpa using hk))), ?_⟩
  have order : (sortedEntries entries).Pairwise (fun a b => (!bytesLT b.1 a.1) = true) := by
    refine List.pairwise_mergeSort (fun a b c ab bc => ?_) (fun a b => ?_) _
    · simp only [Bool.not_eq_true'] at ab bc ⊢
      rcases h : bytesLT c.1 a.1 with _ | _
      · rfl
      · rcases bytes_total b.1 a.1 with h' | h' | h'
        · simp [h'] at ab
        · rw [h', h] at bc; cases bc
        · rw [bytesLT_trans h h'] at bc; cases bc
    · rcases h : bytesLT b.1 a.1 with _ | _
      · simp
      · rcases h' : bytesLT a.1 b.1 with _ | _
        · simp
        · have := bytesLT_trans h h'; rw [bytesLT_irrefl] at this; cases this
  have once : (sortedEntries entries).Pairwise (fun a b => a.1 ≠ b.1) := List.pairwise_map.mp ((perm.map Prod.fst).nodup_iff.mpr once)
  refine (order.and once).imp fun {a b} ⟨h, ne⟩ => ?_
  rcases bytes_total a.1 b.1 with h' | h' | h'
  · exact h'
  · exact absurd h' ne
  · simp [h'] at h

theorem casString_inj {a b s : ByteArray} {xs ys : List Digest32} (h : casString a xs = .ok s) (h' : casString b ys = .ok s) : a = b := by
  unfold casString at h h'
  obtain ⟨x, hx, ex⟩ : ∃ x, _ = Except.ok x ∧ _ := by
    cases e : encodeLedgerCbor (.array [.bytes a, byteStrings ((xs.mergeSort fun a b => !bytesLT b a).eraseDups)]) with
    | error => simp [e, Except.map] at h
    | ok x => simp only [e, Except.map, Except.ok.injEq] at h; exact ⟨x, e, h⟩
  obtain ⟨y, hy, ey⟩ : ∃ y, _ = Except.ok y ∧ _ := by
    cases e : encodeLedgerCbor (.array [.bytes b, byteStrings ((ys.mergeSort fun a b => !bytesLT b a).eraseDups)]) with
    | error => simp [e, Except.map] at h'
    | ok y => simp only [e, Except.map, Except.ok.injEq] at h'; exact ⟨y, e, h'⟩
  obtain ⟨_, rfl⟩ := split_bytes (ex.trans ey.symm) rfl
  have plain : ∀ zs : List Digest32, Plain (byteStrings zs) := fun zs => .array fun z hz => by
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
    exact .bytes w
  have := plain_inj (flat (by simp; exact ⟨.bytes _, plain _⟩)) (flat (by simp; exact ⟨.bytes _, plain _⟩)) hx hy
  simp only [CborVal.array.injEq, List.cons.injEq, CborVal.bytes.injEq] at this
  exact this.1

theorem header_inj {a b : Header} {s : ByteArray} (h : a.string = .ok s) (h' : b.string = .ok s) : a = b := by
  simp only [Header.string, bind_ok] at h h'
  obtain ⟨x, hx, h⟩ := h
  obtain ⟨y, hy, h'⟩ := h'
  cases casString_inj h h'
  have plain : ∀ c : Header, ∀ f ∈ c.fields, Plain f.2 := by
    intro c f hf
    simp only [Header.fields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .text _
    · exact .text _
    · exact .text _
    · exact .text _
    · exact flat (by simp; exact ⟨.uint _, .uint _, .uint _⟩)
    · exact .uint _
    · exact .uint _
    · exact .bytes _
    · exact .bytes _
  have := record_inj (d := 32) (xs := a.fields) (ys := b.fields) rfl (by simp only [Header.fields, List.map_cons, List.map_nil]; decide) (by simp [Header.fields]) (plain a) (plain b) hx hy
  obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := a
  obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := b
  simp only [Header.fields, List.cons.injEq, Prod.mk.injEq, CborVal.array.injEq, CborVal.uint.injEq, CborVal.bytes.injEq, and_true, true_and] at this
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := this
  rfl

/-- The header of a tree with entries has its top node's hash. -/
theorem header_in {entries : Entries} {t : Header} (h : header entries = .ok t) (inS : ∀ b ∈ treeHashed entries, S b) :
    ∃ hashed, Each (fun p e => hashValue p = .ok e) (sortedEntries entries) hashed ∧ t.count = hashed.length ∧ (hashed ≠ [] → Node S t.height t.count t.merkleRoot hashed) := by
  have h0 := h
  simp only [header, bind_ok] at h
  obtain ⟨hashed, h1, h⟩ := h
  refine ⟨hashed, mapM_each h1, ?_⟩
  split at h
  · rename_i e
    simp only [pure_ok, Except.ok.injEq] at h
    subst h
    rw [List.isEmpty_iff.mp e]
    exact ⟨rfl, fun h => absurd rfl h⟩
  · simp only [bind_ok, pure_ok, Except.ok.injEq] at h
    obtain ⟨leaves, h2, ⟨height, top⟩, h3, rfl⟩ := h
    simp only [treeHashed, h1, h2] at inS
    have built := mapM_each h2
    have each : Each (fun (c : Child) es => Node S 0 c.count c.merkleHash es) leaves (chunk hashed Prod.fst 0) := by
      have inL : ∀ es ∈ chunk hashed Prod.fst 0, ∀ b ∈ leafHashed es, S b := fun es hes b hb =>
        inS b (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨es, hes, hb⟩))))
      clear h0 h1 h2 h3 inS
      generalize chunk hashed Prod.fst 0 = chunks at built inL
      induction built with
      | nil => exact .nil
      | cons one _ ih => exact .cons (leaf_in one (inL _ List.mem_cons_self)) (ih fun es hes => inL es (List.mem_cons_of_mem _ hes))
    have node := levels_in h3 each fun b hb => inS b (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hb)))
    rw [chunk_flatten] at node
    exact ⟨node_count node, fun _ => node⟩

theorem follow_in (apart : ∀ a b, S a → S b → sha256 a = sha256 b → a = b) {h : Header} {p : EntryPath} {b : Reached} {hashed : List Leaf} (run : follow h p = .ok b)
    (tree : h.count = hashed.length ∧ (hashed ≠ [] → Node S h.height h.count h.merkleRoot hashed)) (inS : ∀ x ∈ b.hashed, S x) : hashed[b.before]? = some (p.key, p.valueHash) := by
  simp only [follow, bind_ok, require_ok, pure_ok, Except.ok.injEq] at run
  obtain ⟨_, len, string, start, m, up, _, ⟨size, top, lt⟩, rfl⟩ := run
  have some_ : hashed ≠ [] := fun e => by rw [e] at tree; simp [tree.1] at lt
  exact path_in apart start h.height up len (size ▸ top ▸ tree.2 some_) inS

/-- **What an accepted path says is true of the tree's entries**: the key's entry is the value, or no
    entry has the key. -/
theorem proof_sound {root : Digest32} {key : ByteArray} {value : Option ByteArray} {p : Proof} {strings : List ByteArray} {entries : Entries}
    (h : checkProof root key value p = .ok strings) (is : Prolly.root entries = .ok root) (apart : NoCollision (treeHashed entries ++ strings)) :
    match (generalizing := false) value with
    | some v => (key, v) ∈ entries
    | none => key ∉ entries.map Prod.fst := by
  simp only [Prolly.root, rootAndHeight, bind_ok, pure_ok, Except.ok.injEq] at is
  obtain ⟨_, ⟨t, ht, ts, hts, rfl⟩, rfl⟩ := is
  simp only [checkProof, bind_ok, require_ok] at h
  obtain ⟨s, hs, _, ⟨same, rfl⟩, h⟩ := h
  have first : s ∈ strings := by
    split at h
    · simp only [bind_ok, pure_ok, Except.ok.injEq] at h; obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact List.mem_cons_self
    · simp only [bind_ok, pure_ok, Except.ok.injEq] at h; obtain ⟨_, _, rfl⟩ := h; exact List.mem_cons_self
    · simp only [bind_ok, pure_ok, Except.ok.injEq] at h; obtain ⟨_, _, _, _, rfl⟩ := h; exact List.mem_cons_self
    · simp only [bind_ok, pure_ok, Except.ok.injEq] at h; obtain ⟨_, _, _, _, rfl⟩ := h; exact List.mem_cons_self
    · simp only [bind_ok, pure_ok, Except.ok.injEq] at h; obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact List.mem_cons_self
    · cases h
  have tree : ∀ x ∈ treeHashed entries, x ∈ treeHashed entries ++ strings := fun _ => List.mem_append_left _
  have here : ∀ x ∈ strings, x ∈ treeHashed entries ++ strings := fun _ => List.mem_append_right _
  have built : ts ∈ treeHashed entries := by
    unfold treeHashed
    rw [ht]
    exact List.mem_append_right _ (List.mem_append_right _ (made_mem hts))
  cases apart _ (here _ first) _ (tree _ built) same
  rw [header_inj hs hts] at h
  obtain ⟨hashed, each, count, node⟩ := header_in (S := (· ∈ treeHashed entries ++ strings)) ht tree
  obtain ⟨sub, keys, sorted⟩ := sortedEntries_ok entries
  have found : ∀ {e : EntryPath} {b : Reached}, follow t e = .ok b → (∀ x ∈ b.hashed, x ∈ strings) → ∃ v, (sortedEntries entries)[b.before]? = some (e.key, v) ∧ casHash v [] = .ok e.valueHash := by
    intro e b run inS
    obtain ⟨⟨k, v⟩, at_, is⟩ := each.at (follow_in (fun a b ha hb => apart a ha b hb) run ⟨count, node⟩ fun x hx => here x (inS x hx))
    simp only [hashValue, bind_ok, pure_ok, Except.ok.injEq, Prod.mk.injEq] at is
    obtain ⟨_, hv, rfl, rfl⟩ := is
    exact ⟨v, at_, hv⟩
  have before : ∀ {i j : Nat} {x y : ByteArray × ByteArray}, (sortedEntries entries)[i]? = some x → (sortedEntries entries)[j]? = some y → i < j → bytesLT x.1 y.1 = true := by
    intro i j x y hx hy lt
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hy
    exact List.pairwise_iff_getElem.mp sorted i j hi hj lt
  have never : ∀ {a b : ByteArray}, bytesLT a b = true → bytesLT b a = true → False := fun x y => by
    have := bytesLT_trans x y; rw [bytesLT_irrefl] at this; cases this
  have key_of : ∀ {k v v' : ByteArray} {k' : ByteArray}, some (k, v) = some (k', v') → k = k' := fun h => by cases h; rfl
  have len : (sortedEntries entries).length = t.count := by rw [count, each.length]
  have place : ∀ k ∈ entries.map Prod.fst, ∃ (i : Nat) (v : ByteArray), (sortedEntries entries)[i]? = some (k, v) ∧ i < t.count := by
    intro k hk
    obtain ⟨⟨k, v⟩, hv, rfl⟩ := List.mem_map.mp (keys k hk)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
    exact ⟨i, v, hi, len ▸ (List.getElem?_eq_some_iff.mp hi).1⟩
  split at h
  · rename_i v w e _
    simp only [bind_ok, require_ok, pure_ok, Except.ok.injEq] at h
    obtain ⟨held, hh, _, ⟨_, ek, ev⟩, b, run, rfl⟩ := h
    obtain ⟨v', at_, hv⟩ := found run fun x hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    have mem := List.mem_of_getElem? at_
    obtain ⟨held', hh', e'⟩ := hashed_ok hv
    have old : held' ∈ treeHashed entries := List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, mem, made_mem hh'⟩)
    cases apart _ (here _ (List.mem_cons_of_mem _ List.mem_cons_self)) _ (tree _ old) (ev.trans e')
    cases casString_inj hh hh'
    exact ek ▸ sub _ mem
  · simp only [bind_ok, require_ok, pure_ok, Except.ok.injEq] at h
    obtain ⟨_, ⟨none_, _⟩, _⟩ := h
    intro hk
    obtain ⟨_, _, _, lt⟩ := place _ hk
    omega
  · simp only [bind_ok, require_ok, pure_ok, Except.ok.injEq] at h
    obtain ⟨b, run, _, ⟨zero, lt⟩, rfl⟩ := h
    intro hk
    obtain ⟨i, v, hi, _⟩ := place _ hk
    obtain ⟨v', at_, _⟩ := found run fun x hx => List.mem_cons_of_mem _ hx
    rcases Nat.eq_zero_or_pos i with rfl | pos
    · rw [zero, hi] at at_
      exact never lt (key_of at_ ▸ lt)
    · exact never lt (before at_ hi (by omega))
  · simp only [bind_ok, require_ok, pure_ok, Except.ok.injEq] at h
    obtain ⟨b, run, _, ⟨last, lt⟩, rfl⟩ := h
    intro hk
    obtain ⟨i, v, hi, small⟩ := place _ hk
    obtain ⟨v', at_, _⟩ := found run fun x hx => List.mem_cons_of_mem _ hx
    rcases Nat.lt_or_ge i b.before with less | more
    · exact never lt (before hi at_ less)
    · obtain rfl : i = b.before := by omega
      rw [hi] at at_
      exact never lt (key_of at_ ▸ lt)
  · simp only [bind_ok, require_ok, pure_ok, Except.ok.injEq] at h
    obtain ⟨a, run, b, run', _, ⟨next, lt, lt'⟩, rfl⟩ := h
    intro hk
    obtain ⟨i, v, hi, _⟩ := place _ hk
    obtain ⟨v', at_, _⟩ := found run fun x hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx)
    obtain ⟨v'', at_', _⟩ := found run' fun x hx => List.mem_cons_of_mem _ (List.mem_append_right _ hx)
    rcases Nat.lt_trichotomy i a.before with less | rfl | more
    · exact never lt (before hi at_ less)
    · rw [hi] at at_
      exact never lt (key_of at_ ▸ lt)
    · rcases Nat.lt_or_ge b.before i with more' | _
      · exact never lt' (before at_' hi more')
      · obtain rfl : i = b.before := by omega
        rw [hi] at at_'
        exact never lt' (key_of at_' ▸ lt')
  · cases h

end ChronologLedger.Prolly

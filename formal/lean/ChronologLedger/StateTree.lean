import ChronologLedger.Cbor

/-!
# The state tree: what it is, reading it, and changing it

A state is a tree of maps, lists and values under one 32-byte digest (Chronolog's `docs/STATE_TREE.md`, with
`rust/core/tree` as its implementation). Here it is as trees of nodes, over any hash. How the nodes lie in
bytes and which hash it is, only `StateTreeLayout.lean` knows.

One kind of tree serves for a whole state and for what a witness shows of it: a part that was not handed over is
a `stub`, of which only the digest is known. Whatever needs more of it gives `missing`, which is an answer of
its own: neither "there" nor "not there". `StateTreeProofs.lean` proves that everything done here to a part of a
state comes out as on the whole.
-/

namespace ChronologLedger.StateTree

inductive Kind where
  | map | list | text | bytes
  deriving DecidableEq, Repr

/-- What a node is the hash of. Every use has a hash of its own, so no two uses are ever one block. -/
inductive Block where
  | value (salt : Option ByteArray) (bytes : ByteArray)
  | piece (salt : Option ByteArray) (bytes : ByteArray)
  | record (bytes : ByteArray)
  | top (kind : Kind) (count : Nat) (salt : ByteArray) (root : Digest32)
  | leaf (place value : Digest32)
  | inner (left right : Digest32)
  | pair (left right : Digest32)
  /-- A step of a path: its hash is the place of its entry in a map. -/
  | key (step : ByteArray)
  | secret (parent member : ByteArray)

abbrev Hash := Block → Digest32

inductive Err where
  /-- The part with this digest would have to be known, and was not handed over. -/
  | missing (digest : Digest32)
  | witness (why : String)
  | edit (why : String)
  | value (why : String)

abbrev Read := Except Err

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
/-- An empty part of a map, and an item of a list that is not there. -/
def emptyDigest : Digest32 := zeros 32
/-- The salt of a public state's maps and lists. -/
def noSalt : ByteArray := zeros 16

/-- A state, whole or in part. `leaf` and `inner` are parts of a map, `pair` one of a list, and `blank` is what
    lies past the end of a list: a part so many levels above the items. `piece` is a part of a long text. -/
inductive Tree where
  | stub (digest : Digest32)
  | value (salt : Option ByteArray) (bytes : ByteArray)
  | piece (salt : Option ByteArray) (bytes : ByteArray)
  | record (bytes : ByteArray)
  | top (kind : Kind) (count : Nat) (salt : ByteArray) (root : Tree)
  | empty
  | leaf (place : Digest32) (value : Tree)
  | inner (left right : Tree)
  | blank (level : Nat)
  | pair (left right : Tree)

section
variable (hash : Hash)

def blankDigest : Nat → Digest32
  | 0 => emptyDigest
  | n + 1 => let below := blankDigest n; hash (.pair below below)

def Tree.digest : Tree → Digest32
  | .stub d => d
  | .value s b => hash (.value s b)
  | .piece s b => hash (.piece s b)
  | .record b => hash (.record b)
  | .top k n s root => hash (.top k n s root.digest)
  | .empty => emptyDigest
  | .leaf p v => hash (.leaf p v.digest)
  | .inner l r => hash (.inner l.digest r.digest)
  | .blank n => blankDigest hash n
  | .pair l r => hash (.pair l.digest r.digest)

def blankBlocks : Nat → List Block
  | 0 => []
  | n + 1 => .pair (blankDigest hash n) (blankDigest hash n) :: blankBlocks n

/-- All that is hashed to get a tree's digest. -/
def Tree.blocks : Tree → List Block
  | .stub _ | .empty => []
  | .value s b => [.value s b]
  | .piece s b => [.piece s b]
  | .record b => [.record b]
  | .top k n s root => .top k n s (root.digest hash) :: root.blocks
  | .leaf p v => .leaf p (v.digest hash) :: v.blocks
  | .inner l r => .inner (l.digest hash) (r.digest hash) :: (l.blocks ++ r.blocks)
  | .blank n => blankBlocks hash n
  | .pair l r => .pair (l.digest hash) (r.digest hash) :: (l.blocks ++ r.blocks)
end

/-- The turn a map takes at a depth: the bits of the place in order, each byte's highest first. `false` is left. -/
def turn (place : Digest32) (depth : Nat) : Bool := (place[depth / 8]?.getD 0).toNat.testBit (7 - depth % 8)

/-- The levels from a list's root to its items. -/
def depth (count : Nat) : Nat := if count < 2 then 0 else (count - 1).log2 + 1

def pieceBytes : Nat := 4096
def piecesOf (size : Nat) : Nat := (size + pieceBytes - 1) / pieceBytes

/-! ## Which trees are states -/

/-- Whether a map's part is more than one entry. -/
def Tree.isInner : Tree → Bool
  | .inner _ _ => true
  | _ => false
def Tree.isEmpty : Tree → Bool
  | .empty => true
  | _ => false

/-- The entries one can see, and whether part of the map is a stub, which has at least one. -/
def Tree.entries : Tree → Nat × Bool
  | .empty => (0, false)
  | .leaf _ _ => (1, false)
  | .stub _ => (1, true)
  | .inner l r => let (a, s) := l.entries; let (b, t) := r.entries; (a + b, s || t)
  | _ => (0, false)
def countFits (root : Tree) (count : Nat) : Bool :=
  let (seen, stubs) := root.entries
  if stubs then seen ≤ count else count == seen

/-- What a node stands for where it stands: a member of a map or a list, a part of a map that `turns` lead to,
    or a part of a list with so many levels and items. -/
inductive Place where
  | node
  | map (turns : List Bool)
  | list (pieces : Bool) (level count : Nat)

/-- Where a member of a map or an item of a list stands. -/
def Place.isNode : Place → Bool
  | .node | .list false 0 1 => true
  | _ => false

def saltFits (salt : Option ByteArray) : Bool := salt.all (·.size == 16)

/-- Whether a tree has the shape a state has at a place. Each content has one such shape, so two roots never fit
    one state: an entry alone in its part stands there itself, and where a part beside it is empty, one must see that
    there are more. A list is filled from the left. -/
def Tree.fits : Tree → Place → Bool
  | .stub d, place => d.size == 32 && match place with
    | .node => true
    | .map _ => d != emptyDigest
    | .list _ _ count => 0 < count
  | .value salt _, place => saltFits salt && place.isNode
  | .record b, place => b.size == 64 && place.isNode
  | .top kind n salt root, place => salt.size == 16 && n < 2^53 && place.isNode && match kind with
    | .map => root.fits (.map []) && countFits root n
    | .list => root.fits (.list false (depth n) n)
    | .text | .bytes => pieceBytes < n && root.fits (.list true (depth (piecesOf n)) (piecesOf n))
  | .empty, place => match place with
    | .map turns => turns.isEmpty
    | _ => false
  | .leaf p v, place => match place with
    | .map turns => p.size == 32 && turns.length ≤ 256 && (List.range turns.length).map (turn p) == turns && v.fits .node
    | _ => false
  | .inner l r, place => match place with
    | .map turns => turns.length < 256 && (if l.isEmpty then r.isInner else l.fits (.map (turns ++ [false])))
        && (if r.isEmpty then l.isInner else r.fits (.map (turns ++ [true])))
    | _ => false
  | .blank l, place => match place with
    | .list _ level count => count == 0 && l == level
    | _ => false
  | .piece salt _, place => match place with
    | .list true 0 1 => saltFits salt
    | _ => false
  | .pair l r, place => match place with
    | .list pieces (level + 1) count => 0 < count && l.fits (.list pieces level (min count (2 ^ level))) && r.fits (.list pieces level (count - 2 ^ level))
    | _ => false

/-- A state, whole or in part. -/
def Tree.good (t : Tree) : Bool := t.fits .node

/-- Nothing of it is missing. -/
def Tree.whole : Tree → Bool
  | .stub _ => false
  | .top _ _ _ root => root.whole
  | .leaf _ v => v.whole
  | .inner l r | .pair l r => l.whole && r.whole
  | _ => true

/-! ## Reading -/

def mapGet (place : Digest32) : Nat → Tree → Read (Option Tree)
  | _, .stub d => .error (.missing d)
  | _, .empty => .ok none
  | _, .leaf p v => .ok (if p = place then some v else none)
  | depth, .inner l r => if turn place depth then mapGet place (depth + 1) r else mapGet place (depth + 1) l
  | _, _ => .error (.edit "not a map")

/-- Item `index` of a part with so many levels. -/
def listGet : Nat → Tree → Nat → Read Tree
  | 0, t, _ => .ok t
  | _ + 1, .stub d, _ => .error (.missing d)
  | level + 1, .pair l r, index => if index < 2 ^ level then listGet level l index else listGet level r (index - 2 ^ level)
  | _ + 1, _, _ => .error (.edit "not a list")

/-- A step of a path: its kind (1 text, 2 bytes, 3 whole number), then UTF-8, the bytes, or eight bytes
    little-endian. So `1` and `"1"` are two keys, and nothing ever splits a text into steps. -/
def stepOk (step : ByteArray) : Bool := match (step[0]? : Option UInt8) with
  | some 1 => (String.fromUTF8? (step.extract 1 step.size)).isSome
  | some 2 => true
  | some 3 => step.size == 9
  | _ => false
def fromLittleEndian (b : ByteArray) : Nat := b.data.toList.foldr (fun x n => x.toNat + 256 * n) 0
/-- The number a step names, if it can be an item's. -/
def stepIndex (step : ByteArray) : Option Nat :=
  let n := fromLittleEndian (step.extract 1 step.size)
  if (step[0]? : Option UInt8) = some 3 ∧ n < 2^63 then some n else none

/-- A node, if one may look into it. -/
def Tree.opened : Tree → Read Tree
  | .stub d => .error (.missing d)
  | t => .ok t

/-- What a node has at a step. -/
def Tree.member (hash : Hash) (step : ByteArray) : Tree → Read (Option Tree)
  | .stub d => .error (.missing d)
  | .top .map _ _ root => mapGet (hash (.key step)) 0 root
  | .top .list n _ root => match stepIndex step with
    | some i => if i < n then (listGet (depth n) root i).map some else .ok none
    | none => .ok none
  | _ => .ok none

/-- What the state has at a path. -/
def Tree.at (hash : Hash) : Tree → List ByteArray → Read (Option Tree)
  | t, [] => t.opened.map some
  | t, step :: rest => do
    match ← t.member hash step with
    | none => .ok none
    | some next => next.at hash rest

/-! ## Changing -/

/-- Two parts side by side. What stands alone moves up if it is one entry, so one has to look. -/
def join : Tree → Tree → Read Tree
  | .empty, .empty => .ok .empty
  | .empty, .leaf p v | .leaf p v, .empty => .ok (.leaf p v)
  | .empty, .stub d | .stub d, .empty => .error (.missing d)
  | l, r => .ok (.inner l r)

/-- The part of a map with these entries, `room` levels above the last. -/
def mapOf : Nat → Nat → List (Digest32 × Tree) → Read Tree
  | _, _, [] => .ok .empty
  | _, _, [(p, v)] => .ok (.leaf p v)
  | 0, _, _ => .error (.edit "two keys have one place")
  | room + 1, depth, entries => do
    join (← mapOf room (depth + 1) (entries.filter fun e => !turn e.1 depth)) (← mapOf room (depth + 1) (entries.filter fun e => turn e.1 depth))

/-- An entry that is set, or gone (`none`). -/
abbrev Change := Digest32 × Option Tree
def setOnes (changes : List Change) : List (Digest32 × Tree) := changes.filterMap fun c => c.2.map (c.1, ·)

/-- The part of a map after `changes`, one for a place. -/
def mapWith : Nat → Tree → List Change → Read Tree
  | _, t, [] => .ok t
  | _, .stub d, _ => .error (.missing d)
  | depth, .empty, changes => mapOf (256 - depth) depth (setOnes changes)
  | depth, .leaf p v, changes =>
    mapOf (256 - depth) depth (if p ∈ changes.map Prod.fst then setOnes changes else (p, v) :: setOnes changes)
  | depth, .inner l r, changes => do
    join (← mapWith (depth + 1) l (changes.filter fun c => !turn c.1 depth)) (← mapWith (depth + 1) r (changes.filter fun c => turn c.1 depth))
  | _, _, _ => .error (.edit "not a map")

/-- How many entries a map has after `changes`. -/
def countWith (root : Tree) : Nat → List Change → Read Nat
  | n, [] => .ok n
  | n, (p, v) :: rest => do
    let was ← mapGet p 0 root
    countWith root (if v.isSome then if was.isSome then n else n + 1 else if was.isSome then n - 1 else n) rest

/-- A list's part with items set. -/
def listSet : Nat → Tree → List (Nat × Tree) → Read Tree
  | _, t, [] => .ok t
  | 0, _, c :: _ => .ok c.2
  | _ + 1, .stub d, _ => .error (.missing d)
  | level + 1, t, changes => do
    let some (l, r) := (match t with
      | .pair l r => some (l, r)
      | .blank _ => some (.blank level, .blank level)
      | _ => none : Option (Tree × Tree)) | .error (.edit "not a list")
    let half := 2 ^ level
    return .pair (← listSet level l (changes.filter (·.1 < half))) (← listSet level r ((changes.filter (half ≤ ·.1)).map fun c => (c.1 - half, c.2)))

/-- The first `count` items of a list's part, more than none. -/
def listCut : Nat → Tree → Nat → Read Tree
  | 0, t, _ => .ok t
  | level + 1, t, count => if 2 ^ (level + 1) ≤ count then .ok t else match t with
    | .stub d => .error (.missing d)
    | .pair l r => if count ≤ 2 ^ level then return .pair (← listCut level l count) (.blank level) else return .pair l (← listCut level r (count - 2 ^ level))
    | _ => .error (.edit "not a list")

/-- The part of a list that is its left edge, so many levels lower. -/
def listLower : Nat → Tree → Read Tree
  | 0, t => .ok t
  | _ + 1, .stub d => .error (.missing d)
  | n + 1, .pair l _ => listLower n l
  | _ + 1, _ => .error (.edit "not a list")
/-- A list's root with so many levels more above it. -/
def listHigher (level : Nat) : Nat → Tree → Tree
  | 0, t => t
  | n + 1, t => .pair (listHigher level n t) (.blank (level + n))

/-- A list of `before` items cut or grown to `count`, with `changes`. Every item past the old end is among them. -/
def listWith (root : Tree) (before count : Nat) (changes : List (Nat × Tree)) : Read Tree := do
  unless changes.all (·.1 < count) do throw (.edit "a change past the end of a list")
  unless decide (changes.map Prod.fst).Nodup do throw (.edit "one item is changed twice")
  unless (changes.filter (before ≤ ·.1)).length == count - before do throw (.edit "a new item is missing")
  if count = 0 then return .blank 0
  let level := depth count
  let kept ← if count < before then do listCut level (← listLower (depth before - level) root) count
    else pure (listHigher (depth before) (level - depth before) root)
  listSet level kept changes

/-! ## Values and edits -/

/-- A value as the tree takes it: the members of a map by their steps, and plain values in the bytes they have. -/
inductive Val where
  | plain (bytes : ByteArray)
  | long (kind : Kind) (bytes : ByteArray)
  | list (items : List Val)
  | map (members : List (ByteArray × Val))

/-- What the salts below one place come from: `salt` is shown with every path through it, `secret` only with all of it. -/
structure Salted where
  salt : ByteArray
  secret : ByteArray
def Salted.member (hash : Hash) (s : Salted) (place : Digest32) : Salted :=
  let d := hash (.secret s.secret place)
  ⟨d.extract 0 16, d.extract 16 32⟩
def littleEndian (width n : Nat) : ByteArray := ⟨((List.range width).map fun i => (n >>> (8 * i)).toUInt8).toArray⟩
def Salted.item (hash : Hash) (s : Salted) (index : Nat) : Salted := s.member hash (littleEndian 8 index)
def saltOf (s : Option Salted) : ByteArray := (s.map (·.salt)).getD noSalt

/-- The part of a list with these items, so many levels high. -/
def listOf : Nat → List Tree → Tree
  | level, [] => .blank level
  | 0, t :: _ => t
  | level + 1, items => .pair (listOf level (items.take (2 ^ level))) (listOf level (items.drop (2 ^ level)))

def cutPieces : Nat → ByteArray → List ByteArray
  | 0, _ => []
  | n + 1, b => b.extract 0 pieceBytes :: cutPieces n (b.extract pieceBytes b.size)

variable (hash : Hash)

/-- A container closed by its count. No number passes JavaScript's safe ones. -/
def closeTop (kind : Kind) (count : Nat) (salt : ByteArray) (root : Tree) : Read Tree :=
  if count < 2 ^ 53 then .ok (.top kind count salt root) else .error (.value "a number is too large")

/-- A text or byte string that is cut in pieces. A short one is a plain value. -/
def longTree (kind : Kind) (bytes : ByteArray) (salted : Option Salted) : Read Tree :=
  if ¬(kind = .text ∨ kind = .bytes) ∨ bytes.size ≤ pieceBytes then .error (.value "a short text or byte string is cut in pieces") else
  let pieces := (cutPieces (piecesOf bytes.size) bytes).zipIdx.map fun (b, i) => Tree.piece (salted.map fun s => (s.item hash i).salt) b
  closeTop kind bytes.size (saltOf salted) (listOf (depth pieces.length) pieces)

mutual
/-- The whole tree of a value; in a private state with the salts of its place. -/
def treeOf : Val → Option Salted → Read Tree
  | .plain b, salted => .ok (.value (salted.map (·.salt)) b)
  | .long kind b, salted => longTree hash kind b salted
  | .list xs, salted => do
    let items ← itemsOf xs 0 salted
    closeTop .list items.length (saltOf salted) (listOf (depth items.length) items)
  | .map kvs, salted => do
    let entries ← entriesOf kvs salted
    closeTop .map entries.length (saltOf salted) (← mapOf 256 0 entries)
def itemsOf : List Val → Nat → Option Salted → Read (List Tree)
  | [], _, _ => .ok []
  | v :: vs, i, salted => do return (← treeOf v (salted.map (·.item hash i))) :: (← itemsOf vs (i + 1) salted)
def entriesOf : List (ByteArray × Val) → Option Salted → Read (List (Digest32 × Tree))
  | [], _ => .ok []
  | (k, v) :: kvs, salted => do
    let place := hash (.key k)
    return (place, ← treeOf v (salted.map (·.member hash place))) :: (← entriesOf kvs salted)
end

/-- What to change at a place: a new value or record, nothing there any more, or changes inside. -/
inductive Edits where
  | gone
  | set (v : Val)
  | record (bytes : ByteArray)
  | inside (steps : List (ByteArray × Edits))

/-- A private state changes only with its secret: from its salts all others are made. -/
def changeable (salt : ByteArray) (salted : Option Salted) : Read Unit :=
  if salt != noSalt && salted.isNone then .error (.edit "a private state is changed only with its secret") else .ok ()

mutual
/-- What stands at a place after an edit. `old` is what stood there, if it is needed. -/
def edited : Option Tree → Edits → Option Salted → Read Tree
  | _, .gone, _ => .error (.edit "a state cannot go")
  | _, .set v, salted => treeOf hash v salted
  | _, .record b, _ => if b.size = 64 then .ok (.record b) else .error (.edit "a record has 64 bytes")
  | none, .inside _, _ => .error (.edit "an edit goes through a place that is not there")
  | some t, .inside steps, salted => match t with
    | .stub d => .error (.missing d)
    | .top .map n salt root => do
      changeable salt salted
      let changes ← membersEdited root steps salted
      unless decide (changes.map Prod.fst).Nodup do throw (.edit "one place is changed twice")
      closeTop .map (← countWith root n changes) (saltOf salted) (← mapWith 0 root changes)
    | .top .list n salt root => do
      changeable salt salted
      let items ← itemsEdited root n steps salted
      let set_ := items.filterMap fun c => c.2.map (c.1, ·)
      let went := (items.filter (·.2.isNone)).map Prod.fst
      let count := if went.isEmpty then set_.foldl (fun n c => max n (c.1 + 1)) n else n - went.length
      -- Only the end of a list can go
      unless decide went.Nodup && went.all fun i => count ≤ i && i < n do throw (.edit "an item goes from the middle of a list")
      closeTop .list count (saltOf salted) (← listWith root n count set_)
    | _ => .error (.edit "an edit goes through a place that has nothing inside")
def membersEdited (root : Tree) : List (ByteArray × Edits) → Option Salted → Read (List Change)
  | [], _ => .ok []
  | (step, e) :: rest, salted => do
    let place := hash (.key step)
    let new ← (match e with
      | .gone => .ok none
      | .set v => (treeOf hash v (salted.map (·.member hash place))).map some
      | e => do (edited (← mapGet place 0 root) e (salted.map (·.member hash place))).map some : Read (Option Tree))
    return (place, new) :: (← membersEdited root rest salted)
def itemsEdited (root : Tree) (n : Nat) : List (ByteArray × Edits) → Option Salted → Read (List (Nat × Option Tree))
  | [], _ => .ok []
  | (step, e) :: rest, salted => do
    let some index := stepIndex step | throw (.edit "an item of a list has a number")
    let new ← (match e with
      | .gone => .ok none
      | .set v => (treeOf hash v (salted.map (·.item hash index))).map some
      | e => do
        let old ← if index < n then (listGet (depth n) root index).map some else .ok none
        (edited old e (salted.map (·.item hash index))).map some : Read (Option Tree))
    return (index, new) :: (← itemsEdited root n rest salted)
end

/-- `e` at the end of a path, put to the edits there are already. No edit lies inside another. -/
def Edits.put (e : Edits) : List ByteArray → Option Edits → Read Edits
  | [], none => .ok e
  | [], some _ => .error (.edit "one place is changed twice")
  | step :: rest, none => do return .inside [(step, ← e.put rest none)]
  | step :: rest, some (.inside steps) => do
    let new ← e.put rest ((steps.find? (·.1 = step)).map (·.2))
    return .inside (if steps.any (·.1 = step) then steps.map fun p => if p.1 = step then (step, new) else p else steps ++ [(step, new)])
  | _ :: _, some _ => .error (.edit "one place is changed twice")

/-- The order edits are looked at in: by path, step by step, bytewise. -/
def pathKey (path : List ByteArray) : List (List UInt8) := path.map (·.data.toList)
def pathLE (a b : List ByteArray) : Bool := decide (pathKey a ≤ pathKey b)

/-- The tree after edits, each at a path, all at once. -/
def Tree.edited (hash : Hash) (t : Tree) (edits : List (List ByteArray × Edits)) (salted : Option Salted) : Read Tree := do
  match ← (edits.mergeSort fun a b => pathLE a.1 b.1).foldlM (fun all (path, e) => (e.put path all).map some) none with
  | none => return t
  | some e => StateTree.edited hash (some t) e salted

end ChronologLedger.StateTree

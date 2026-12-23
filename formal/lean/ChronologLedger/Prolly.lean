import ChronologLedger.Cbor

/-!
# Chronolog's prolly tree root

The ledger tables live in one order-keyed Chronolog prolly tree (`@chronolog/prolly` in 0.3.0,
equal to the `chronolog:prolly` builtin): domain `chronolog-ledger/tables/v1`, chunker
(32, 4, 256). This module computes its root, the CAS hash of the root header, from the entries.
The ledger's state commitment (`domainStateRoot`) is that root. The theorems over `transition`
stay over the abstract tables; the tree enters only through the state root.
-/

namespace ChronologLedger.Prolly

def lowerHex (b : ByteArray) : String :=
  let digit := fun (n : Nat) => Char.ofNat (if n < 10 then 48 + n else 87 + n)
  String.ofList (b.toList.flatMap fun x => [digit (x.toNat / 16), digit (x.toNat % 16)])

/-- Chronolog CAS: `SHA-256(be32(len name) ‖ name ‖ 0x00 ‖ CBOR [bytes, [links…]])`, the links
    unique and sorted (bytewise, which is the order of their lowercase hex). -/
def casString (bytes : ByteArray) (links : List Digest32) : Result ByteArray :=
  let sorted := (links.mergeSort fun a b => !bytesLT b a).eraseDups
  (encodeLedgerCbor (.array [.bytes bytes, byteStrings sorted])).map ((framedString "chronolog/cas/v1").push 0 ++ ·)
def casHash (bytes : ByteArray) (links : List Digest32) : Result Digest32 := (casString bytes links).map sha256

/-- What is hashed for an entry, for two neighbours inside a node, and for a node. -/
def tagged (tag : String) (v : CborVal) : Result ByteArray := (encodeLedgerCbor v).map (tag.toUTF8 ++ ·)
def entryString (key valueHash : ByteArray) := tagged "chronolog-prolly-entry/v1:" (.array [.bytes key, .bytes valueHash])
def innerString (lc : Nat) (lh : Digest32) (rc : Nat) (rh : Digest32) :=
  tagged "chronolog-prolly-inner/v1:" (.array [.uint lc, .bytes lh, .uint rc, .bytes rh])
def nodeString (level count : Nat) (root : Digest32) :=
  tagged "chronolog-prolly-node/v1:" (.array [.uint level, .uint count, .bytes root])
def entryHash (key valueHash : ByteArray) := (entryString key valueHash).map sha256
def innerHash (lc : Nat) (lh : Digest32) (rc : Nat) (rh : Digest32) := (innerString lc lh rc rh).map sha256
def nodeMerkle (level count : Nat) (root : Digest32) := (nodeString level count root).map sha256

def emptyMerkleRoot : Digest32 := sha256 "chronolog-prolly-empty/v1".toUTF8

/-- The largest power of two strictly below `n` (for `n ≥ 2`). -/
def splitPoint (n : Nat) : Nat := Id.run do
  let mut k := 1
  for _ in [:n] do
    if k * 2 < n then k := k * 2
  return k

/-- RFC 6962-shaped binary Merkle root over `(count, hash)` items. `fuel` bounds the recursion;
    it is at least the item count. -/
def binaryRoot : Nat → List (Nat × Digest32) → Result (Nat × Digest32)
  | _, [] => throw "prolly:empty_node"
  | _, [x] => pure x
  | 0, _ => throw "prolly:fuel"
  | fuel+1, xs => do
    let k := splitPoint xs.length
    let (lc, lh) ← binaryRoot fuel (xs.take k)
    let (rc, rh) ← binaryRoot fuel (xs.drop k)
    return (lc + rc, ← innerHash lc lh rc rh)

def isBoundary (key : ByteArray) (level : Nat) : Bool :=
  let h := sha256 ("chronolog-prolly-boundary/v1:".toUTF8 ++ bigEndian 4 level ++ key)
  let word := h.toList.take 4 |>.foldl (fun acc b => acc * 256 + b.toNat) 0
  word < 2^32 / 32

/-- One item more: the chunks closed so far, and the one still open. -/
def chunkStep {α : Type} (keyOf : α → ByteArray) (level : Nat) (sofar : List (List α) × List α) (item : α) : List (List α) × List α :=
  let current := sofar.2 ++ [item]
  if current.length ≥ 256 || (current.length ≥ 4 && isBoundary (keyOf item) level) then (sofar.1 ++ [current], []) else (sofar.1, current)
/-- Close a chunk at 256 items, or at 4 or more when its last key is a boundary at `level`. -/
def chunk {α : Type} (items : List α) (keyOf : α → ByteArray) (level : Nat) : List (List α) :=
  let r := items.foldl (chunkStep keyOf level) ([], [])
  if r.2.isEmpty then r.1 else r.1 ++ [r.2]

structure Child where
  maxKey : ByteArray
  casHash : Digest32
  merkleHash : Digest32
  count : Nat

def format : CborVal := .text "chronolog-prolly-node/v1"

def leaf (entries : List (ByteArray × Digest32)) : Result Child := do
  let items ← entries.mapM fun (k, vh) => return (1, ← entryHash k vh)
  let (count, root) ← binaryRoot items.length items
  let merkle ← nodeMerkle 0 count root
  let bytes ← encodeLedgerCbor (fields [("format", format), ("kind", .text "leaf"), ("level", .uint 0),
    ("entries", .array (entries.map fun (k, vh) => .array [.bytes k, .bytes vh])), ("merkleHash", .bytes merkle)])
  let some (lastKey, _) := entries.getLast? | throw "prolly:empty_node"
  return ⟨lastKey, ← casHash bytes (entries.map Prod.snd), merkle, count⟩

def branch (level : Nat) (children : List Child) : Result Child := do
  let items := children.map fun c => (c.count, c.merkleHash)
  let (count, root) ← binaryRoot items.length items
  let merkle ← nodeMerkle level count root
  let rows := children.map fun c => CborVal.array [.bytes c.maxKey, .bytes c.casHash, .bytes c.merkleHash, .uint c.count]
  let bytes ← encodeLedgerCbor (fields [("format", format), ("kind", .text "branch"), ("level", .uint level),
    ("children", .array rows), ("merkleHash", .bytes merkle)])
  let some last := children.getLast? | throw "prolly:empty_node"
  return ⟨last.maxKey, ← casHash bytes (children.map (·.casHash)), merkle, count⟩

/-- Levels above the leaves: chunk the children by `maxKey` at each level until one remains.
    Every level strictly shrinks a list of two or more (a chunk holds at least four children
    unless it is the tail), and `fuel` bounds the height. -/
def levels : Nat → Nat → List Child → Result (Nat × Child)
  | _, _, [] => throw "prolly:empty_node"
  | _, height, [top] => pure (height, top)
  | 0, _, _ => throw "prolly:fuel"
  | fuel+1, height, children => do
    let next ← (chunk children (·.maxKey) (height + 1)).mapM (branch (height + 1))
    levels fuel (height + 1) next

def domain : String := "chronolog-ledger/tables/v1"

/-- What a tree's root is the hash of. `node` is the CAS hash of its top node, empty for no entries. -/
structure Header where
  chunker : Nat × Nat × Nat
  count : Nat
  height : Nat
  merkleRoot : Digest32
  node : ByteArray

def Header.fields (h : Header) : List (String × CborVal) := [("format", format), ("kind", .text "root"),
  ("keyMode", .text "order-keyed"), ("domain", .text domain),
  ("chunker", .array [.uint h.chunker.1, .uint h.chunker.2.1, .uint h.chunker.2.2]), ("count", .uint h.count), ("height", .uint h.height),
  ("merkleRoot", .bytes h.merkleRoot), ("node", .bytes h.node)]
def Header.string (h : Header) : Result ByteArray := do
  casString (← encodeLedgerCbor (ChronologLedger.fields h.fields)) (if h.node.size = 0 then [] else [h.node])

/-- One entry a key: the last write wins. -/
def lastWrites (entries : List (ByteArray × ByteArray)) : List (ByteArray × ByteArray) :=
  entries.reverse.foldl (fun acc (k, v) => if acc.any (·.1 == k) then acc else (k, v) :: acc) []
def sortedEntries (entries : List (ByteArray × ByteArray)) : List (ByteArray × ByteArray) :=
  (lastWrites entries).mergeSort fun a b => !bytesLT b.1 a.1
def hashValue (p : ByteArray × ByteArray) : Result (ByteArray × Digest32) := do return (p.1, ← casHash p.2 [])

/-- The header of the order-keyed tree over `(storageKey, value)` entries, sorted bytewise by key. -/
def header (entries : List (ByteArray × ByteArray)) : Result Header := do
  let hashed ← (sortedEntries entries).mapM hashValue
  if hashed.isEmpty then return ⟨(32, 4, 256), 0, 0, emptyMerkleRoot, ByteArray.empty⟩ else do
    let leaves ← (chunk hashed Prod.fst 0).mapM leaf
    let (height, top) ← levels leaves.length 0 leaves
    return ⟨(32, 4, 256), top.count, height, top.merkleHash, top.casHash⟩

def rootAndHeight (entries : List (ByteArray × ByteArray)) : Result (Digest32 × Nat) := do
  let h ← header entries
  return (sha256 (← h.string), h.height)

def root (entries : List (ByteArray × ByteArray)) : Result Digest32 := do
  return (← rootAndHeight entries).1

/-- The ledger tables as tree entries: key `<table>/<hex key>`, value the hex of the canonical
    CBOR value bytes, both as UTF-8. -/
def entry (table : String) (key value : ByteArray) : ByteArray × ByteArray :=
  ((table ++ "/" ++ lowerHex key).toUTF8, (lowerHex value).toUTF8)

/-! Vectors from the TypeScript side (`@chronolog/prolly`): entry `i` of an `n`-entry tree has
    key `objects/<sha256 "key{i}">` and value `<sha256 "value{i}">`, both lowercase hex. -/

def vectorEntries (n : Nat) : List (ByteArray × ByteArray) :=
  (List.range n).map fun i =>
    (("objects/" ++ lowerHex (sha256 s!"key{i}".toUTF8)).toUTF8, (lowerHex (sha256 s!"value{i}".toUTF8)).toUTF8)

/-- The first 300 keys of the sequence that are not level-0 boundaries, so a leaf must split at
    256 entries. -/
def maxSizeEntries : List (ByteArray × ByteArray) := Id.run do
  let mut kept : List ByteArray := []
  for i in [:2000] do
    if kept.length < 300 then
      let k := ("objects/" ++ lowerHex (sha256 s!"key{i}".toUTF8)).toUTF8
      if !isBoundary k 0 then kept := kept ++ [k]
  return kept.zipIdx.map fun (k, j) => (k, (lowerHex (sha256 s!"value{j}".toUTF8)).toUTF8)

def rootHex (entries : List (ByteArray × ByteArray)) : String :=
  match root entries with
  | .ok r => lowerHex r
  | .error e => e

def height (entries : List (ByteArray × ByteArray)) : Nat :=
  match rootAndHeight entries with
  | .ok (_, h) => h
  | .error _ => 0

/-- Every published vector: `(name, entries, expected root, expected height)`. The maxSize
    tree's two leaves (256 + 44 entries) sit under one branch. -/
def vectors : List (String × List (ByteArray × ByteArray) × String × Nat) := [
  ("empty", [], "c8d2a2faffac41f71f26c294b42fd997ce116a1c15dc9bcbf768baf30e05b840", 0),
  ("n3", vectorEntries 3, "d31ad2bebd47e9999a1490ef1a0df8317a985ba7be75b6d94743dfaff4fbafa2", 0),
  ("n40", vectorEntries 40, "e21c559f9f5bb1bc93dd911f715d3d7d90ffd643144394f7ced43699221e4f9f", 0),
  ("n58", vectorEntries 58, "4ae5f1509645512d828a2de1ab699625ef639c89669abaaf2e3681f9e54fc484", 1),
  ("n300", vectorEntries 300, "59e7f1ad1f1e5b40f39e9bc07c9ea510e47dc1c77c628b5a2f3b3bed60e4ddaa", 1),
  ("n1000", vectorEntries 1000, "e37422fe4f8e85e7de2e8bf95954138c93dcda0b0b08be951bea2b792bc48115", 2),
  ("maxsize", maxSizeEntries, "31cb090a81dc9deb8507dc728c2d8cf754c3111757cd5a3f06acf0fbd177a4ee", 1)]

#guard height (vectorEntries 58) == 1
#guard rootHex [] == "c8d2a2faffac41f71f26c294b42fd997ce116a1c15dc9bcbf768baf30e05b840"
#guard rootHex (vectorEntries 3) == "d31ad2bebd47e9999a1490ef1a0df8317a985ba7be75b6d94743dfaff4fbafa2"
#guard rootHex (vectorEntries 40) == "e21c559f9f5bb1bc93dd911f715d3d7d90ffd643144394f7ced43699221e4f9f"
-- The first two-level tree: a level-0 boundary at sorted index 18.
#guard rootHex (vectorEntries 58) == "4ae5f1509645512d828a2de1ab699625ef639c89669abaaf2e3681f9e54fc484"
-- n = 300, n = 1000 (height 2) and the maxSize-forced leaf: `crl-oracle prolly-check` prints
-- every vector's root and height.

end ChronologLedger.Prolly

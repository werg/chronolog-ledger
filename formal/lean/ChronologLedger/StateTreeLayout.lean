import ChronologLedger.StateTree
import ChronologLedger.Blake3

/-!
# The state tree in bytes

All that is known of how the state tree lies in bytes: what is hashed for a node, how a witness and a value are
written (Chronolog's `docs/STATE_TREE.md` §8, from whose text alone this is made). The
theorems over it are in `StateTreeProofs.lean`; that every block has bytes of its own is proved there too.
-/

namespace ChronologLedger.StateTree

def format : String := "chronolog/state-tree/v1"

/-! ## What is hashed -/

/-- What a hash is for. Each use has a key of its own, so a node of one use never passes for one of another. -/
inductive Use where
  | value | piece | record | top | leaf | inner | pair | key | secret | inside | salt | blind | editKeys
  deriving DecidableEq, Repr

def Use.name : Use → String
  | .value => "value"
  | .piece => "piece"
  | .record => "record"
  | .top => "top"
  | .leaf => "map-leaf"
  | .inner => "map-inner"
  | .pair => "list-inner"
  | .key => "key"
  | .secret => "secret"
  | .inside => "inside"
  | .salt => "salt"
  | .blind => "blind"
  | .editKeys => "edit-keys"

/-- `BLAKE3(format ‖ '/' ‖ name)`, written out. -/
def Use.hashKey : Use → Digest32
  | .value => ⟨#[0x20, 0x21, 0xd1, 0xe1, 0xd7, 0xef, 0xbf, 0xd0, 0xb5, 0x4f, 0x5a, 0x40, 0x62, 0x69, 0xb9, 0x6b, 0x49, 0xc6, 0x87, 0xaa, 0x6a, 0x0f, 0x14, 0x04, 0x36, 0xe0, 0x7c, 0x52, 0xe4, 0xcb, 0x0a, 0x73]⟩
  | .piece => ⟨#[0x94, 0x13, 0x2a, 0xaa, 0x0d, 0x05, 0xaf, 0x38, 0x9c, 0xfd, 0xf7, 0xee, 0x19, 0x66, 0x15, 0x80, 0x7a, 0xd6, 0x36, 0x0e, 0x21, 0xd9, 0xfd, 0x19, 0x19, 0x7a, 0xa7, 0x0f, 0x9d, 0x25, 0x14, 0xce]⟩
  | .record => ⟨#[0xd4, 0x73, 0xca, 0x7c, 0x1a, 0x29, 0x2d, 0x62, 0x5f, 0x5f, 0x93, 0x3c, 0x19, 0x64, 0xca, 0x85, 0x7c, 0x39, 0x0f, 0xad, 0x8c, 0x26, 0x2a, 0xa4, 0xe4, 0x00, 0x42, 0xf3, 0xe0, 0xac, 0x58, 0x4d]⟩
  | .top => ⟨#[0x6f, 0xfc, 0xfe, 0x88, 0x3c, 0xec, 0x40, 0x18, 0x08, 0xba, 0xcf, 0xb1, 0x19, 0x9b, 0xa7, 0x26, 0x7c, 0xc2, 0xc7, 0x85, 0xc9, 0x46, 0xb1, 0x47, 0xd2, 0x71, 0x10, 0x2d, 0xc7, 0x78, 0x94, 0x01]⟩
  | .leaf => ⟨#[0x90, 0x24, 0x60, 0x9a, 0xd1, 0x00, 0x6d, 0xfa, 0x1b, 0x50, 0x51, 0x98, 0xb0, 0x06, 0x92, 0xb4, 0x42, 0xcf, 0xcc, 0x79, 0xf5, 0x7f, 0xcb, 0xc9, 0xb2, 0x9b, 0x5c, 0xb9, 0x3e, 0xac, 0x0e, 0xb0]⟩
  | .inner => ⟨#[0x95, 0x47, 0x0b, 0x28, 0x22, 0x74, 0xea, 0x5c, 0x4a, 0x7b, 0xc8, 0xa4, 0xba, 0x7f, 0xb3, 0x8d, 0x8a, 0xd5, 0xa8, 0xf0, 0x65, 0x4a, 0xfe, 0xc3, 0xa7, 0x12, 0x71, 0x72, 0x75, 0xed, 0xf7, 0x80]⟩
  | .pair => ⟨#[0x13, 0x88, 0x5f, 0x3b, 0x26, 0x80, 0xed, 0x73, 0x1f, 0x90, 0x14, 0x7f, 0xce, 0x84, 0x96, 0x52, 0x89, 0x5e, 0x69, 0x46, 0x79, 0x1b, 0x9d, 0x8a, 0xfc, 0x51, 0xac, 0xe7, 0x05, 0xd1, 0x30, 0xbc]⟩
  | .key => ⟨#[0x77, 0xa9, 0x3b, 0xfe, 0xe1, 0x33, 0x32, 0xdb, 0x89, 0x1d, 0x4e, 0x25, 0x34, 0xb3, 0x50, 0x92, 0xd6, 0x5f, 0x84, 0xf2, 0xe5, 0xa5, 0xb2, 0x06, 0xfe, 0x4d, 0xae, 0xf8, 0x5d, 0x4d, 0xea, 0x71]⟩
  | .secret => ⟨#[0xfb, 0xd6, 0xf7, 0x50, 0x87, 0x0c, 0x24, 0x1a, 0xc1, 0xc5, 0xfa, 0x94, 0xd7, 0xdb, 0x50, 0xca, 0xf5, 0x2d, 0x50, 0x3c, 0xb4, 0xfb, 0x9d, 0xc0, 0xb5, 0x23, 0xd6, 0x8c, 0x5e, 0x80, 0x2f, 0x99]⟩
  | .inside => ⟨#[0x96, 0x90, 0x58, 0xea, 0x64, 0xde, 0x3d, 0xf4, 0x68, 0x59, 0x39, 0x8d, 0x96, 0xd7, 0x81, 0x4b, 0x53, 0x9d, 0x3c, 0x34, 0xcf, 0x53, 0x3b, 0xe2, 0x4a, 0x54, 0xad, 0x59, 0x52, 0x7b, 0x08, 0x08]⟩
  | .salt => ⟨#[0x7a, 0x78, 0xab, 0xa0, 0x85, 0x34, 0xff, 0xee, 0x4d, 0xf5, 0xd5, 0x6a, 0xa8, 0xef, 0xb6, 0x8f, 0x8d, 0xce, 0xa7, 0x33, 0x46, 0x28, 0xe5, 0x60, 0xaf, 0x48, 0x76, 0x97, 0x0d, 0xd7, 0xe9, 0x4c]⟩
  | .blind => ⟨#[0xd4, 0x70, 0xe2, 0xfa, 0x24, 0x25, 0x86, 0x63, 0x6b, 0x8d, 0xa1, 0x19, 0x77, 0x55, 0xae, 0xdb, 0x4a, 0x75, 0x39, 0xa1, 0xd5, 0x74, 0xf2, 0x48, 0xa9, 0x90, 0xab, 0x8f, 0xc8, 0x5b, 0x0c, 0x7e]⟩
  | .editKeys => ⟨#[0x7d, 0xef, 0xf5, 0x93, 0x90, 0xfa, 0xd7, 0x64, 0xf5, 0x22, 0x0f, 0x86, 0x8d, 0x1c, 0xb4, 0xb4, 0x4d, 0xf7, 0x31, 0x2b, 0xd8, 0x40, 0x26, 0x88, 0x21, 0xca, 0x87, 0x06, 0x8d, 0x74, 0x25, 0x4f]⟩

def Use.all : List Use := [.value, .piece, .record, .top, .leaf, .inner, .pair, .key, .secret, .inside, .salt, .blind, .editKeys]
#guard Use.all.all fun u => u.hashKey == Blake3.hash (format ++ "/" ++ u.name).toUTF8

def Kind.byte : Kind → UInt8
  | .map => 1
  | .list => 2
  | .text => 3
  | .bytes => 4

/-- Which key a block is hashed with, and its bytes. Numbers are little-endian. -/
def Block.bytes : Block → Use × ByteArray
  | .value b => (.value, b)
  | .piece b => (.piece, b)
  | .record b => (.record, b)
  | .top kind count root => (.top, root ++ (ByteArray.empty.push kind.byte ++ (littleEndian 8 count ++ zeros 23)))
  | .leaf p v => (.leaf, p ++ v)
  | .inner l r => (.inner, l ++ r)
  | .pair l r => (.pair, l ++ r)
  | .key step => (.key, step)
  | .secret from_ => (.secret, from_)
  | .inside from_ => (.inside, from_)
  | .salt l r => (.salt, l ++ r)
  | .blind l r => (.blind, l ++ r)

/-- The hash of the state tree. -/
def blake : Hash := fun b => Blake3.keyedHash b.bytes.1.hashKey b.bytes.2

/-! ## Values

Canonical CBOR, but for a number that is no safe whole one: that is a double of eight bytes. -/

/-- The kind, number and size of the head at `i`. One longer than it must be is refused. -/
def cborHead (b : ByteArray) (i : Nat) : Read (Nat × Nat × Nat) := do
  let bad := Err.value "not in canonical form"
  let some first := b[i]? | throw bad
  let (major, short) := (first.toNat / 32, first.toNat % 32)
  if short < 24 then return (major, short, 1)
  if short > 27 then throw bad
  let size := 2 ^ (short - 24)
  if i + 1 + size > b.size then throw bad
  let n := fromBigEndian (b.extract (i + 1) (i + 1 + size))
  -- A double's bytes are no size
  if major = 7 ∧ size = 8 then return (major, n, 9)
  if n < (if size = 1 then 24 else 2 ^ (4 * size)) then throw bad
  return (major, n, 1 + size)

/-- Whether a double with these bits is written as one: it is finite, and nothing JavaScript calls a safe integer. -/
def doubleOk (bits : Nat) : Bool :=
  let (e, m) := (bits / 2^52 % 2^11, bits % 2^52)
  e != 2047 && if e = 0 then m != 0 else if e < 1023 ∨ 1023 + 53 ≤ e then true else m % 2 ^ (52 - (e - 1023)) != 0

/-- The size of the plain value at `i`: null, a truth value, a number, a text or a byte string, in its one form. -/
def plainSize (b : ByteArray) (i : Nat) : Read Nat := do
  let bad := Err.value "not a plain value in its one form"
  let (major, n, size) ← cborHead b i
  match major with
  | 0 | 1 => return size
  | 2 | 3 =>
    if i + size + n > b.size then throw bad
    if major = 3 ∧ (String.fromUTF8? (b.extract (i + size) (i + size + n))).isNone then throw bad
    return size + n
  | 6 =>
    -- A whole number of more than 64 bits
    let (kind, digits, more) ← cborHead b (i + size)
    unless (n = 2 ∨ n = 3) ∧ kind = 2 ∧ 9 ≤ digits ∧ digits ≤ 1024 ∧ i + size + more + digits ≤ b.size ∧ (b[i + size + more]?.getD 0) ≠ 0 do throw bad
    return size + more + digits
  | 7 => if (size = 9 ∧ doubleOk n) ∨ (size = 1 ∧ 20 ≤ n ∧ n ≤ 22) then return size else throw bad
  | _ => throw bad

/-- The kind of a text or byte string at the start of `b`, if it is cut in pieces. -/
def longKind (b : ByteArray) : Option (Kind × Nat) := match cborHead b 0 with
  | .ok (major, n, size) => if (major = 2 ∨ major = 3) ∧ pieceBytes < n then some (if major = 3 then .text else .bytes, size) else none
  | .error _ => none
def isPlain (b : ByteArray) : Bool := (match plainSize b 0 with | .ok n => n == b.size | .error _ => false) && (longKind b).isNone

def textStep (s : String) : ByteArray := ByteArray.empty.push 1 ++ s.toUTF8
def bytesStep (b : ByteArray) : ByteArray := ByteArray.empty.push 2 ++ b
/-- The key of an amount, and that of a map of them. -/
def amountStep (key : ByteArray) : ByteArray := ByteArray.empty.push 4 ++ key
def amountsStep (key : ByteArray) : ByteArray := ByteArray.empty.push 5 ++ key
def numberStep (n : Int) : ByteArray := ByteArray.empty.push 3 ++ littleEndian 8 (n % 2^64).toNat

/-- The step of a map's key at `i`, and the key's size. -/
def keyStep (b : ByteArray) (i : Nat) : Read (ByteArray × Nat) := do
  let (major, n, size) ← cborHead b i
  let all ← plainSize b i
  match major with
  | 3 => return (ByteArray.empty.push 1 ++ b.extract (i + size) (i + all), all)
  | 2 => return (bytesStep (b.extract (i + size) (i + all)), all)
  | 0 => if n < 2^63 then return (numberStep n, all) else throw (.value "a key's number has more than 64 bits")
  | 1 => if n < 2^63 then return (numberStep (-1 - n), all) else throw (.value "a key's number has more than 64 bits")
  | _ => throw (.value "a key is text, bytes or a whole number")

/-- How many steps below the root a value may lie. An empty map or list may stand at the last one. -/
def maxDepth : Nat := 256

/-- The value at `i` and where it ends; `room` is how deep it may still be nested. -/
def readItem (b : ByteArray) : Nat → Nat → Read (Val × Nat)
  | room, i => do
    let (major, n, size) ← cborHead b i
    if major = 4 ∨ major = 5 then match room with
      | 0 => if n = 0 then return (if major = 4 then .list [] else .map [], i + size) else throw (.value "it lies too deep")
      | room + 1 =>
        if n > b.size then throw (.value "not in canonical form")
        let mut at_ := i + size
        if major = 4 then
          let mut items := #[]
          for _ in [:n] do
            let (v, stop) ← readItem b room at_
            items := items.push v
            at_ := stop
          return (.list items.toList, at_)
        let mut members := #[]
        let mut last := ByteArray.empty
        for _ in [:n] do
          let (step, keySize) ← keyStep b at_
          let key := b.extract at_ (at_ + keySize)
          -- Keys rise: shorter first, then by their bytes
          unless last.size < key.size || (last.size == key.size && bytesLT last key) do throw (.value "the keys of a map are not in order")
          let (v, stop) ← readItem b room (at_ + keySize)
          members := members.push (step, v)
          last := key
          at_ := stop
        return (.map members.toList, at_)
    let whole ← plainSize b i
    let item := b.extract i (i + whole)
    match longKind item with
    | some (kind, size) => return (.long kind (item.extract size whole), i + whole)
    | none => return (.plain item, i + whole)
def readVal (b : ByteArray) (room : Nat := maxDepth) : Read Val := do
  let (v, stop) ← readItem b room 0
  unless stop = b.size do throw (.value "something follows its end")
  return v

/-! ## Witnesses

The form (1 for a private state, 0 for a public one), then the root's place, every part before what is inside it. In a
private state each place that is open has its salt after its first byte:

    place:           0 closed: digest               1 value: [salt] length (4) bytes       2 record: [salt] 64 bytes
                     3 map: [salt] count (8) part   4 list: [salt] count (8) part, unless the count is 0
                     5 text: [salt] count (8) root  6 bytes: the same
    part of a map:   0 closed | 7 empty | 8 entry: the hash of its key, its place | 9 left part, right part
    part of a list:  0 closed | 9 left part, right part unless it lies past the end | at the bottom the item's place -/

/-- What a witness may hold. -/
structure WitnessLimits where
  bytes : Nat
  nodes : Nat

/-- What a reader still has: where it stands, and how many nodes it takes. -/
structure Input where
  start : Nat
  nodes : Nat

/-- What stands next, with how many steps there may be below it: a place, a part of a map, or one of a list. -/
inductive Next where
  | place (room : Nat)
  | map (room : Nat)
  | list (room level count : Nat)

def takeBytes (b : ByteArray) (n : Nat) (i : Input) : Read (ByteArray × Input) :=
  if i.start + n ≤ b.size then .ok (b.extract i.start (i.start + n), { i with start := i.start + n }) else .error (.witness "it ends too early")

/-- The next part. Whether it is what stands there in a state, `Tree.good` says afterwards. -/
def readPart (b : ByteArray) (hidden : Bool) : Nat → Next → Input → Read (Tree × Input)
  | 0, _, _ => .error (.witness "it ends too early")
  | fuel + 1, next, i => do
    -- At the bottom of a list is an item's place
    if let .list room 0 count := next then
      if count = 1 then return ← readPart b hidden fuel (.place room) i
    if i.nodes = 0 then throw (.witness "it has too many nodes")
    let (tag, i) ← takeBytes b 1 { i with nodes := i.nodes - 1 }
    let tag := (tag[0]?.getD 0).toNat
    if tag = 0 then
      let (d, i) ← takeBytes b 32 i
      if d = emptyDigest then throw (.witness "an empty part is written out")
      return (.stub d, i)
    match next, tag with
    | .place room, tag =>
      let (salt, i) ← if hidden then takeBytes b 32 i else .ok (ByteArray.empty, i)
      let (t, i) ← (match tag with
        | 1 => do
          let (n, i) ← takeBytes b 4 i
          let (v, i) ← takeBytes b (fromLittleEndian n) i
          unless isPlain v do throw (.witness "a value is not written as a plain value is")
          return (.value v, i)
        | 2 => do
          let (r, i) ← takeBytes b 64 i
          return (.record r, i)
        | tag => do
          unless 3 ≤ tag ∧ tag ≤ 6 do throw (.witness "unknown part")
          let (n, i) ← takeBytes b 8 i
          let n := fromLittleEndian n
          if n ≥ 2^53 then throw (.witness "a number is too large")
          if tag = 5 ∨ tag = 6 then
            let (root, i) ← takeBytes b 32 i
            return (.top (if tag = 5 then .text else .bytes) n (.stub root), i)
          if room = 0 ∧ n ≠ 0 then throw (.witness "it is nested too deep")
          if tag = 3 then
            let (root, i) ← readPart b hidden fuel (.map (room - 1)) i
            return (.top .map n root, i)
          if n = 0 then return (.top .list 0 (.blank 0), i)
          let (root, i) ← readPart b hidden fuel (.list (room - 1) (depth n) n) i
          return (.top .list n root, i) : Read (Tree × Input))
      return (if hidden then .blind salt t else t, i)
    | .map _, 7 => return (.empty, i)
    | .map room, 8 =>
      let (p, i) ← takeBytes b 32 i
      let (v, i) ← readPart b hidden fuel (.place room) i
      return (.leaf p v, i)
    | .map room, 9 =>
      let (l, i) ← readPart b hidden fuel (.map room) i
      let (r, i) ← readPart b hidden fuel (.map room) i
      return (.inner l r, i)
    | .list room (level + 1) count, 9 =>
      let half := 2 ^ level
      let (l, i) ← readPart b hidden fuel (.list room level (min count half)) i
      if count ≤ half then return (.pair l (.blank level), i)
      let (r, i) ← readPart b hidden fuel (.list room level (count - half)) i
      return (.pair l r, i)
    | _, _ => throw (.witness "unknown part")

/-- The tree a witness writes. -/
def readWitness (b : ByteArray) (limits : WitnessLimits) : Read Tree := do
  if b.size > limits.bytes then throw (.witness "it has too many bytes")
  let hidden ← match (b[0]? : Option UInt8) with
    | some 0 => .ok false
    | some 1 => .ok true
    | _ => .error (.witness "unknown form")
  let (tree, i) ← readPart b hidden (b.size + 1) (.place maxDepth) ⟨1, limits.nodes⟩
  unless i.start = b.size do throw (.witness "something follows its end")
  return tree

/-- The state with this root, as far as the witness shows it. Refused unless it has the shape of a state and leads to the root. -/
def openWitness (root : Digest32) (b : ByteArray) (limits : WitnessLimits) : Read Tree := do
  let tree ← readWitness b limits
  if tree.good = false then .error (.witness "it does not have the shape of a state")
  else if tree.digest blake = root then .ok tree
  else .error (.witness "it does not lead to this root")

/-- A part of a state as a witness writes it, with the salt over it. -/
def Tree.written : Tree → ByteArray → ByteArray
  | .stub d, _ => ByteArray.empty.push 0 ++ d
  | .blind salt t, _ => t.written salt
  | .value b, salt => ByteArray.empty.push 1 ++ salt ++ littleEndian 4 b.size ++ b
  | .record b, salt => ByteArray.empty.push 2 ++ salt ++ b
  | .top k n root, salt =>
    ByteArray.empty.push (k.byte + 2) ++ salt ++ littleEndian 8 n ++ match k with
      | .map | .list => root.written ByteArray.empty
      | .text | .bytes => root.digest blake
  | .empty, _ => ByteArray.empty.push 7
  | .leaf p v, _ => ByteArray.empty.push 8 ++ p ++ v.written ByteArray.empty
  | .inner l r, _ => ByteArray.empty.push 9 ++ l.written ByteArray.empty ++ r.written ByteArray.empty
  | .pair l r, _ => ByteArray.empty.push 9 ++ l.written ByteArray.empty ++ r.written ByteArray.empty
  | .blank _, _ | .piece _, _ => ByteArray.empty

/-- `t` with every part closed that `enough` can do without; `put` sets a part where it stands. What is right under an
    open blind stays open (`must`). -/
def closed (enough : Tree → Bool) (must : Bool) (t : Tree) (put : Tree → Tree) : Tree :=
  let shut := Tree.stub (t.digest blake)
  let nothing := match t with
    | .empty | .blank _ => true
    | _ => false
  if !must && !nothing && enough (put shut) then shut else match t with
    | .blind salt t => .blind salt (closed enough true t fun t => put (.blind salt t))
    | .top k n root => match k with
      | .map | .list => .top k n (closed enough false root fun r => put (.top k n r))
      | _ => .top k n (.stub (root.digest blake))
    | .leaf p v => .leaf p (closed enough false v fun v => put (.leaf p v))
    | .inner l r =>
      let l' := closed enough false l fun l => put (.inner l r)
      .inner l' (closed enough false r fun r => put (.inner l' r))
    | .pair l r =>
      let l' := closed enough false l fun l => put (.pair l r)
      .pair l' (closed enough false r fun r => put (.pair l' r))
    | t => t

/-- Beside an empty part one has to see that there is more than one entry. -/
def Tree.shownInner (whole : Tree) (shown : Tree) : Tree := match whole, shown with
  | .inner l r, .stub _ => .inner (if l.isEmpty then .empty else .stub (l.digest blake)) (if r.isEmpty then .empty else .stub (r.digest blake))
  | _, t => t
def besideEmpty : Tree → Tree → Tree
  | .blind salt t, .blind _ t' => .blind salt (besideEmpty t t')
  | .top k n root, .top _ _ root' => .top k n (besideEmpty root root')
  | .leaf p v, .leaf _ v' => .leaf p (besideEmpty v v')
  | .pair l r, .pair l' r' => .pair (besideEmpty l l') (besideEmpty r r')
  | .inner l r, .inner l' r' =>
    .inner (besideEmpty l (if r.isEmpty then l.shownInner l' else l')) (besideEmpty r (if l.isEmpty then r.shownInner r' else r'))
  | _, t => t

/-- The witness for a run over a whole state: every part is closed without which the run comes out the same. -/
def witnessFor (tree : Tree) (run : Tree → Read Unit) : ByteArray :=
  let enough := fun t => match run t with
    | .error (.missing _) => false
    | _ => true
  ByteArray.empty.push (if tree.isBlind then 1 else 0) ++ (besideEmpty tree (closed enough false tree id)).written ByteArray.empty

/-! ## The keys of a private state

Each place has two: its secret makes its salt and leads nowhere else, and its inside gives both keys of each place
in it. -/

/-- The two keys of a place. -/
structure Pair where
  secret : Digest32
  inside : Digest32
/-- Those of a state's root, from the key its readers have. -/
def Pair.root (stateKey : ByteArray) : Pair := ⟨blake (.secret stateKey), blake (.inside stateKey)⟩
/-- Those of a place in it. -/
def Pair.member (p : Pair) (place : Digest32) : Pair := ⟨blake (.secret (p.inside ++ place)), blake (.inside (p.inside ++ place))⟩

/-- What the readers of a state have for every place: `writes` is the pair of the key they write with, and `before` those of its earlier keys. -/
def readers (writes : Pair) (before : List Pair) : List Digest32 → Held
  | [] => ⟨writes.secret, writes.secret :: before.map (·.secret)⟩
  | place :: way => readers (writes.member place) (before.map (·.member place)) way
/-- With the keys that a state has had, oldest first. The last one writes. -/
def stateSecrets (stateKeys : List ByteArray) : Option Secrets := match stateKeys.reverse with
  | [] => none
  | last :: before => some fun way => some (readers (.root last) (before.map .root) way)

/-- A key of an edit: for a path the secret, and the inside where one is needed. `old`: the secret that made the salt which
    stands there, if that is another one. -/
structure EditKey where
  path : List ByteArray
  secret : Digest32
  inside : Option Digest32
  old : Option Digest32 := none
def EditKey.held (k : EditKey) : Held := ⟨k.secret, [k.old.getD k.secret]⟩

/-- One step into a place, for a key inside it. It is found whether the step is taken in a map or a list. -/
def EditKey.within (place : Digest32) (k : EditKey) : Option EditKey := match k.path with
  | step :: rest => if blake (.key step) = place ∨ (stepIndex step).map itemPlace = some place then some { k with path := rest } else none
  | [] => none

/-- The secrets that some keys give. Whichever of a place's two keys is not given follows from the inside around it, if that is known. -/
def keySecrets (secret : Option Held) (inside : Option Digest32) (keys : List EditKey) (way : List Digest32) : Option Held :=
  let given := keys.find? fun k => k.path.isEmpty
  let secret := given.map (·.held) <|> secret
  let inside := given.bind (·.inside) <|> inside
  match way with
  | [] => secret
  | place :: way => keySecrets (inside.map fun i => .one (blake (.secret (i ++ place)))) (inside.map fun i => blake (.inside (i ++ place))) (keys.filterMap (EditKey.within place)) way
termination_by way.length

/-- One path is another's, or its beginning. Such edits make no sense in any state, so whoever reads them refuses them
    before anything is looked at. -/
def contradict : List (List ByteArray × Edits) → Bool
  | [] => false
  | (path, _) :: rest => rest.any (fun (other, _) => path.isPrefixOf other || other.isPrefixOf path) || contradict rest

/-- **What the keys of an edit give.** A given key counts at a place the edit goes through or sets, and there alone: no other
    is made from it. Only inside a value that is set all keys are made from the inside of its place. So a key more than
    needed changes nothing. -/
def editSecrets (edits : List (List ByteArray × Edits)) (keys : List EditKey) : Secrets :=
  keySecrets none none ((keys.filter fun k => edits.any fun (path, _) => k.path.isPrefixOf path).map fun k =>
    if edits.any fun (path, _) => path = k.path then k else { k with inside := none })

/-- The secret that made the salt which stands at a place, if it isn't the one to write with. -/
def Tree.oldSecret (t : Tree) (writes : Pair) (before : List Pair) : Option Digest32 := match t with
  | .blind salt below =>
    let made := fun s => decide (blake (.salt s (below.digest blake)) = salt)
    if made writes.secret then none else (before.map (·.secret)).find? made
  | _ => none

/-- The keys that a change needs at a place and further on its way: a secret for each place it goes through or sets, and
    the inside of what it sets to a map or list with something in it. Its way ends where nothing can be. -/
def keysAlong (e : Edits) : Option Tree → Pair → List Pair → List ByteArray → List ByteArray → Read (List EditKey)
  | _, p, _, done, [] => match e with
    | .gone => .ok []
    | .set (.map (_ :: _)) | .set (.list (_ :: _)) => .ok [⟨done, p.secret, some p.inside, none⟩]
    | _ => .ok [⟨done, p.secret, none, none⟩]
  | none, p, _, done, _ :: _ => .ok [⟨done, p.secret, none, none⟩]
  | some t, p, before, done, step :: rest => do
    let next := fun (place : Digest32) => do
      let below ← if rest.isEmpty then .ok none else t.member blake step
      keysAlong e below (p.member place) (before.map (·.member place)) (done ++ [step]) rest
    let further ← match t.bare with
      | .stub d => throw (.missing d)
      | .top .map _ _ => next (blake (.key step))
      | .top .list _ _ => match stepIndex step with
        | some i => next (itemPlace i)
        | none => pure []
      | _ => pure []
    return ⟨done, p.secret, none, t.oldSecret p before⟩ :: further
/-- **The keys of an edit**, as a signer makes them: of each place that `Tree.covered` asks about, once and in order. -/
def Tree.keysOfEdit (t : Tree) (edits : List (List ByteArray × Edits)) (writes : Pair) (before : List Pair := []) : Read (List EditKey) := do
  let all ← edits.mapM fun (path, e) => do return ⟨[], writes.secret, none, t.oldSecret writes before⟩ :: (← keysAlong e (some t) writes before [] path)
  let sorted := all.flatten.mergeSort fun a b => pathLE a.path b.path
  return sorted.foldr (fun k out => match out with
    | next :: rest => if next.path = k.path then { k with inside := k.inside <|> next.inside, old := k.old <|> next.old } :: rest else k :: out
    | [] => [k]) []

/-- The keys of an edit as they are handed over. -/
def keysBytes (keys : List EditKey) : ByteArray := keys.foldl (fun out k =>
  out ++ littleEndian 4 k.path.length ++ k.path.foldl (fun out step => out ++ littleEndian 4 step.size ++ step) ByteArray.empty
    ++ ByteArray.empty.push (1 + (if k.inside.isSome then 1 else 0) + (if k.old.isSome then 2 else 0)) ++ k.secret ++ k.inside.getD .empty ++ k.old.getD .empty) ByteArray.empty
/-- What a signer commits to with a private step. -/
def keysHash (keys : List EditKey) : Digest32 := Blake3.keyedHash Use.editKeys.hashKey (keysBytes keys)

end ChronologLedger.StateTree

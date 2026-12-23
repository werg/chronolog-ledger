import ChronologLedger.StateTree
import ChronologLedger.Blake3

/-!
# The state tree in bytes

All that is known of how the state tree lies in bytes: what is hashed for a node, how a witness and a value are
written (Chronolog's `docs/STATE_TREE.md` §1, `rust/core/tree/src/{layout,keys,witness,cbor}.rs`). The
theorems over it are in `StateTreeProofs.lean`; that every block has bytes of its own is proved there too.
-/

namespace ChronologLedger.StateTree

def format : String := "chronolog/state-tree/v1"

/-! ## What is hashed -/

/-- What a hash is for. Each use has a key of its own, so a node of one use never passes for one of another. -/
inductive Use where
  | value | saltedValue | piece | saltedPiece | record | top | leaf | inner | pair | key | secret
  deriving DecidableEq, Repr

def Use.name : Use → String
  | .value => "value"
  | .saltedValue => "salted-value"
  | .piece => "piece"
  | .saltedPiece => "salted-piece"
  | .record => "record"
  | .top => "top"
  | .leaf => "map-leaf"
  | .inner => "map-inner"
  | .pair => "list-inner"
  | .key => "key"
  | .secret => "secret"

/-- `BLAKE3(format ‖ '/' ‖ name)`, written out. -/
def Use.hashKey : Use → Digest32
  | .value => ⟨#[0x20, 0x21, 0xd1, 0xe1, 0xd7, 0xef, 0xbf, 0xd0, 0xb5, 0x4f, 0x5a, 0x40, 0x62, 0x69, 0xb9, 0x6b, 0x49, 0xc6, 0x87, 0xaa, 0x6a, 0x0f, 0x14, 0x04, 0x36, 0xe0, 0x7c, 0x52, 0xe4, 0xcb, 0x0a, 0x73]⟩
  | .saltedValue => ⟨#[0x3e, 0x68, 0x0e, 0xbc, 0x7d, 0x88, 0xb3, 0x3d, 0x4b, 0x61, 0xad, 0x06, 0x35, 0x74, 0x11, 0xba, 0x0b, 0x23, 0x8b, 0x78, 0x38, 0xbd, 0x54, 0x42, 0x1c, 0xb3, 0x21, 0x61, 0xac, 0x75, 0xf6, 0xd4]⟩
  | .piece => ⟨#[0x94, 0x13, 0x2a, 0xaa, 0x0d, 0x05, 0xaf, 0x38, 0x9c, 0xfd, 0xf7, 0xee, 0x19, 0x66, 0x15, 0x80, 0x7a, 0xd6, 0x36, 0x0e, 0x21, 0xd9, 0xfd, 0x19, 0x19, 0x7a, 0xa7, 0x0f, 0x9d, 0x25, 0x14, 0xce]⟩
  | .saltedPiece => ⟨#[0xa0, 0xec, 0xf9, 0x4d, 0x55, 0x5b, 0xb2, 0x46, 0xc9, 0xff, 0x35, 0x06, 0xa8, 0x23, 0xc9, 0x94, 0x8b, 0xba, 0x74, 0xfe, 0x2d, 0xb3, 0x76, 0x89, 0xd2, 0x6f, 0x6e, 0x17, 0x49, 0x0d, 0x0f, 0x60]⟩
  | .record => ⟨#[0xd4, 0x73, 0xca, 0x7c, 0x1a, 0x29, 0x2d, 0x62, 0x5f, 0x5f, 0x93, 0x3c, 0x19, 0x64, 0xca, 0x85, 0x7c, 0x39, 0x0f, 0xad, 0x8c, 0x26, 0x2a, 0xa4, 0xe4, 0x00, 0x42, 0xf3, 0xe0, 0xac, 0x58, 0x4d]⟩
  | .top => ⟨#[0x6f, 0xfc, 0xfe, 0x88, 0x3c, 0xec, 0x40, 0x18, 0x08, 0xba, 0xcf, 0xb1, 0x19, 0x9b, 0xa7, 0x26, 0x7c, 0xc2, 0xc7, 0x85, 0xc9, 0x46, 0xb1, 0x47, 0xd2, 0x71, 0x10, 0x2d, 0xc7, 0x78, 0x94, 0x01]⟩
  | .leaf => ⟨#[0x90, 0x24, 0x60, 0x9a, 0xd1, 0x00, 0x6d, 0xfa, 0x1b, 0x50, 0x51, 0x98, 0xb0, 0x06, 0x92, 0xb4, 0x42, 0xcf, 0xcc, 0x79, 0xf5, 0x7f, 0xcb, 0xc9, 0xb2, 0x9b, 0x5c, 0xb9, 0x3e, 0xac, 0x0e, 0xb0]⟩
  | .inner => ⟨#[0x95, 0x47, 0x0b, 0x28, 0x22, 0x74, 0xea, 0x5c, 0x4a, 0x7b, 0xc8, 0xa4, 0xba, 0x7f, 0xb3, 0x8d, 0x8a, 0xd5, 0xa8, 0xf0, 0x65, 0x4a, 0xfe, 0xc3, 0xa7, 0x12, 0x71, 0x72, 0x75, 0xed, 0xf7, 0x80]⟩
  | .pair => ⟨#[0x13, 0x88, 0x5f, 0x3b, 0x26, 0x80, 0xed, 0x73, 0x1f, 0x90, 0x14, 0x7f, 0xce, 0x84, 0x96, 0x52, 0x89, 0x5e, 0x69, 0x46, 0x79, 0x1b, 0x9d, 0x8a, 0xfc, 0x51, 0xac, 0xe7, 0x05, 0xd1, 0x30, 0xbc]⟩
  | .key => ⟨#[0x77, 0xa9, 0x3b, 0xfe, 0xe1, 0x33, 0x32, 0xdb, 0x89, 0x1d, 0x4e, 0x25, 0x34, 0xb3, 0x50, 0x92, 0xd6, 0x5f, 0x84, 0xf2, 0xe5, 0xa5, 0xb2, 0x06, 0xfe, 0x4d, 0xae, 0xf8, 0x5d, 0x4d, 0xea, 0x71]⟩
  | .secret => ⟨#[0xfb, 0xd6, 0xf7, 0x50, 0x87, 0x0c, 0x24, 0x1a, 0xc1, 0xc5, 0xfa, 0x94, 0xd7, 0xdb, 0x50, 0xca, 0xf5, 0x2d, 0x50, 0x3c, 0xb4, 0xfb, 0x9d, 0xc0, 0xb5, 0x23, 0xd6, 0x8c, 0x5e, 0x80, 0x2f, 0x99]⟩

def Use.all : List Use := [.value, .saltedValue, .piece, .saltedPiece, .record, .top, .leaf, .inner, .pair, .key, .secret]
#guard Use.all.all fun u => u.hashKey == Blake3.hash (format ++ "/" ++ u.name).toUTF8

def Kind.byte : Kind → UInt8
  | .map => 1
  | .list => 2
  | .text => 3
  | .bytes => 4

/-- Which key a block is hashed with, and its bytes. Numbers are little-endian. -/
def Block.bytes : Block → Use × ByteArray
  | .value none b => (.value, b)
  | .value (some salt) b => (.saltedValue, salt ++ b)
  | .piece none b => (.piece, b)
  | .piece (some salt) b => (.saltedPiece, salt ++ b)
  | .record b => (.record, b)
  | .top kind count salt root => (.top, root ++ (ByteArray.empty.push kind.byte ++ (littleEndian 8 count ++ (salt ++ zeros 7))))
  | .leaf p v => (.leaf, p ++ v)
  | .inner l r => (.inner, l ++ r)
  | .pair l r => (.pair, l ++ r)
  | .key step => (.key, step)
  | .secret parent member => (.secret, parent ++ member)

/-- The hash of the state tree. -/
def blake : Hash := fun b => Blake3.keyedHash b.bytes.1.hashKey b.bytes.2

/-- The salts of a whole private state, from the key its readers hold. -/
def rootSalted (stateKey : ByteArray) : Salted :=
  let d := blake (.secret ByteArray.empty stateKey)
  ⟨d.extract 0 16, d.extract 16 32⟩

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

/-- How deep a value may be nested. -/
def maxNesting : Nat := 64

/-- The value at `i` and where it ends; `room` is how deep it may still be nested. -/
def readItem (b : ByteArray) : Nat → Nat → Read (Val × Nat)
  | room, i => do
    let (major, n, size) ← cborHead b i
    if major = 4 ∨ major = 5 then match room with
      | 0 => throw (.value "nested too deep")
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
def readVal (b : ByteArray) (room : Nat := maxNesting) : Read Val := do
  let (v, stop) ← readItem b room 0
  unless stop = b.size do throw (.value "something follows its end")
  return v

/-! ## Witnesses

A byte (1 with salts, 0 without), then the tree from the top, every part before what is inside it:

    0 stub    digest                            a part that is not opened
    1 value   [salt] length (4) bytes           2 record  64 bytes
    3 map     count (8) [salt] part of a map    4 list    count (8) [salt] part of a list, unless empty
    5 text    count (8) [salt] root             6 bytes   the same

    part of a map:   0 stub | 7 empty | 8 leaf: place, what it holds | 9 inner: left part, right part
    part of a list:  0 stub | 9 inner: left part, right part unless it lies past the end | at the bottom what the item is -/

/-- What a witness may hold. -/
structure WitnessLimits where
  bytes : Nat
  nodes : Nat

/-- What a reader still has: where it stands, and how many nodes it takes. -/
structure Input where
  start : Nat
  nodes : Nat

/-- What stands next: a node inside so many containers, a part of a map, or one of a list. -/
inductive Next where
  | node (room : Nat)
  | map (room : Nat)
  | list (room level count : Nat)

def takeBytes (b : ByteArray) (n : Nat) (i : Input) : Read (ByteArray × Input) :=
  if i.start + n ≤ b.size then .ok (b.extract i.start (i.start + n), { i with start := i.start + n }) else .error (.witness "it ends too early")

/-- The next part. Whether it is what stands there in a state, `Tree.good` says afterwards. -/
def readPart (b : ByteArray) (salted : Bool) : Nat → Next → Input → Read (Tree × Input)
  | 0, _, _ => .error (.witness "it ends too early")
  | fuel + 1, next, i => do
    -- An item of a list is a node, at the bottom
    if let .list room 0 count := next then
      if count = 1 then return ← readPart b salted fuel (.node room) i
    if i.nodes = 0 then throw (.witness "it has too many nodes")
    let (tag, i) ← takeBytes b 1 { i with nodes := i.nodes - 1 }
    let stub (i : Input) : Read (Tree × Input) := do
      let (d, i) ← takeBytes b 32 i
      if d = emptyDigest then throw (.witness "an empty part is written out")
      return (.stub d, i)
    let salt (i : Input) : Read (Option ByteArray × Input) := do
      if salted then let (s, i) ← takeBytes b 16 i; return (some s, i) else return (none, i)
    match next, (tag[0]?.getD 0).toNat with
    | _, 0 => stub i
    | .node _, 1 =>
      let (s, i) ← salt i
      let (n, i) ← takeBytes b 4 i
      let (v, i) ← takeBytes b (fromLittleEndian n) i
      unless isPlain v do throw (.witness "a value is not written as a plain value is")
      return (.value s v, i)
    | .node _, 2 =>
      let (r, i) ← takeBytes b 64 i
      return (.record r, i)
    | .node 0, _ => throw (.witness "it is nested too deep")
    | .node (room + 1), tag =>
      let (n, i) ← takeBytes b 8 i
      let n := fromLittleEndian n
      if n ≥ 2^53 then throw (.witness "a number is too large")
      let (s, i) ← salt i
      let s := s.getD noSalt
      match tag with
      | 3 =>
        let (root, i) ← readPart b salted fuel (.map room) i
        return (.top .map n s root, i)
      | 4 =>
        if n = 0 then return (.top .list 0 s (.blank 0), i)
        let (root, i) ← readPart b salted fuel (.list room (depth n) n) i
        return (.top .list n s root, i)
      | 5 | 6 =>
        let (root, i) ← takeBytes b 32 i
        return (.top (if tag = 5 then .text else .bytes) n s (.stub root), i)
      | _ => throw (.witness "unknown part")
    | .map _, 7 => return (.empty, i)
    | .map room, 8 =>
      let (p, i) ← takeBytes b 32 i
      let (v, i) ← readPart b salted fuel (.node room) i
      return (.leaf p v, i)
    | .map room, 9 =>
      let (l, i) ← readPart b salted fuel (.map room) i
      let (r, i) ← readPart b salted fuel (.map room) i
      return (.inner l r, i)
    | .list room (level + 1) count, 9 =>
      let half := 2 ^ level
      let (l, i) ← readPart b salted fuel (.list room level (min count half)) i
      if count ≤ half then return (.pair l (.blank level), i)
      let (r, i) ← readPart b salted fuel (.list room level (count - half)) i
      return (.pair l r, i)
    | _, _ => throw (.witness "unknown part")

/-- The tree a witness writes. -/
def readWitness (b : ByteArray) (limits : WitnessLimits) : Read Tree := do
  if b.size > limits.bytes then throw (.witness "it has too many bytes")
  let salted ← match (b[0]? : Option UInt8) with
    | some 0 => .ok false
    | some 1 => .ok true
    | _ => .error (.witness "unknown form")
  let (tree, i) ← readPart b salted (b.size + 1) (.node maxNesting) ⟨1, limits.nodes⟩
  unless i.start = b.size do throw (.witness "something follows its end")
  return tree

/-- The state with this root, as far as the witness shows it. Refused unless it has the shape of a state and leads to the root. -/
def openWitness (root : Digest32) (b : ByteArray) (limits : WitnessLimits) : Read Tree := do
  let tree ← readWitness b limits
  if tree.good = false then .error (.witness "it does not have the shape of a state")
  else if tree.digest blake = root then .ok tree
  else .error (.witness "it does not lead to this root")

/-- A part of a state as a witness writes it. -/
def Tree.written (salted : Bool) : Tree → ByteArray
  | .stub d => ByteArray.empty.push 0 ++ d
  | .value s b => ByteArray.empty.push 1 ++ s.getD ByteArray.empty ++ littleEndian 4 b.size ++ b
  | .record b => ByteArray.empty.push 2 ++ b
  | .top k n s root =>
    let head := ByteArray.empty.push (k.byte + 2) ++ littleEndian 8 n ++ (if salted then s else ByteArray.empty)
    head ++ match k with
      | .map | .list => root.written salted
      | .text | .bytes => root.digest blake
  | .empty => ByteArray.empty.push 7
  | .leaf p v => ByteArray.empty.push 8 ++ p ++ v.written salted
  | .inner l r => ByteArray.empty.push 9 ++ l.written salted ++ r.written salted
  | .pair l r => ByteArray.empty.push 9 ++ l.written salted ++ r.written salted
  | .blank _ | .piece _ _ => ByteArray.empty

/-- `t` with every part closed that `enough` can do without; `put` sets a part where it stands. -/
def closed (enough : Tree → Bool) : Tree → (Tree → Tree) → Tree
  | .empty, _ => .empty
  | .blank level, _ => .blank level
  | .top k n s root, put =>
    let shut := Tree.stub ((Tree.top k n s root).digest blake)
    if enough (put shut) then shut else match k with
      | .map | .list => .top k n s (closed enough root fun r => put (.top k n s r))
      | _ => .top k n s (.stub (root.digest blake))
  | .leaf p v, put =>
    let shut := Tree.stub ((Tree.leaf p v).digest blake)
    if enough (put shut) then shut else .leaf p (closed enough v fun v => put (.leaf p v))
  | .inner l r, put =>
    let shut := Tree.stub ((Tree.inner l r).digest blake)
    if enough (put shut) then shut else
      let l' := closed enough l fun l => put (.inner l r)
      .inner l' (closed enough r fun r => put (.inner l' r))
  | .pair l r, put =>
    let shut := Tree.stub ((Tree.pair l r).digest blake)
    if enough (put shut) then shut else
      let l' := closed enough l fun l => put (.pair l r)
      .pair l' (closed enough r fun r => put (.pair l' r))
  | t, put =>
    let shut := Tree.stub (t.digest blake)
    if enough (put shut) then shut else t

/-- Beside an empty part one has to see that there is more than one entry. -/
def Tree.shownInner (whole : Tree) (shown : Tree) : Tree := match whole, shown with
  | .inner l r, .stub _ => .inner (if l.isEmpty then .empty else .stub (l.digest blake)) (if r.isEmpty then .empty else .stub (r.digest blake))
  | _, t => t
def besideEmpty : Tree → Tree → Tree
  | .top k n s root, .top _ _ _ root' => .top k n s (besideEmpty root root')
  | .leaf p v, .leaf _ v' => .leaf p (besideEmpty v v')
  | .pair l r, .pair l' r' => .pair (besideEmpty l l') (besideEmpty r r')
  | .inner l r, .inner l' r' =>
    .inner (besideEmpty l (if r.isEmpty then l.shownInner l' else l')) (besideEmpty r (if l.isEmpty then r.shownInner r' else r'))
  | _, t => t

/-- The witness for a run over a whole state: every part is closed without which the run comes out the same. -/
def witnessFor (tree : Tree) (salted : Bool) (run : Tree → Read Unit) : ByteArray :=
  let enough := fun t => match run t with
    | .error (.missing _) => false
    | _ => true
  ByteArray.empty.push (if salted then 1 else 0) ++ (besideEmpty tree (closed enough tree id)).written salted

end ChronologLedger.StateTree

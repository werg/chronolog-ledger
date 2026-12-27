import ChronologLedger.Sha256

namespace ChronologLedger

abbrev Digest32 := ByteArray
abbrev PrincipalId := Digest32
abbrev Result := Except String

def bytesLT (a b : ByteArray) : Bool := decide (a.toList < b.toList)

def strictlySorted {α : Type} (lt : α → α → Bool) (xs : List α) : Bool :=
  (xs.zip xs.tail).all fun p => lt p.1 p.2

inductive CborVal where
  | uint (n : Nat)
  | bytes (b : ByteArray)
  | text (s : String)
  | bool (b : Bool)
  | null
  | array (xs : List CborVal)
  | map (kvs : List (CborVal × CborVal))

def fields (xs : List (String × CborVal)) : CborVal :=
  .map (xs.map fun p => (.text p.1, p.2))

def nullable {α : Type} (f : α → CborVal) (x : Option α) : CborVal :=
  (x.map f).getD .null

/-- Bytes as text, two small letters or digits each. -/
def lowerHex (b : ByteArray) : String :=
  let digit := fun (n : Nat) => Char.ofNat (if n < 10 then 48 + n else 87 + n)
  String.ofList (b.toList.flatMap fun x => [digit (x.toNat / 16), digit (x.toNat % 16)])

def byteStrings (xs : List ByteArray) : CborVal := .array (xs.map .bytes)

def headBytes (major n : Nat) : ByteArray :=
  let base := 32 * major
  if n < 24 then ByteArray.empty.push (base + n).toUInt8
  else
    let (tag, width) := if n < 256 then (24, 1) else if n < 65536 then (25, 2)
      else if n < 2^32 then (26, 4) else (27, 8)
    ByteArray.empty.push (base + tag).toUInt8 ++ bigEndian width n

/-- The most that one encoding holds, such as a request with many transitions. -/
def maxCborBytes : Nat := 16777216
/-- The most that one transition, statement, import or piece of evidence takes. -/
def maxPartBytes : Nat := 1048576

def appendBounded (a b : ByteArray) : Result ByteArray :=
  if a.size + b.size > maxCborBytes then .error "codec:byte_limit" else .ok (a ++ b)

def CborVal.isText : CborVal → Bool
  | .text _ => true
  | _ => false

/-- The one encoding of a value. A map's keys are texts, shorter ones first, then by their bytes, each once. -/
def encodeAt : Nat → CborVal → Result ByteArray
  | 0, _ => .error "codec:depth_limit"
  | d+1, v => do
    match v with
    | .uint n =>
      if n >= 2^64 then throw "codec:uint_overflow"
      return headBytes 0 n
    | .bytes b => appendBounded (headBytes 2 b.size) b
    | .text s => appendBounded (headBytes 3 s.toUTF8.size) s.toUTF8
    | .bool b => return ByteArray.empty.push (if b then 0xf5 else 0xf4)
    | .null => return ByteArray.empty.push 0xf6
    | .array xs =>
      let mut out := headBytes 4 xs.length
      for x in xs do
        out ← appendBounded out (← encodeAt d x)
      return out
    | .map kvs =>
      unless kvs.all (·.1.isText) do throw "codec:key"
      let pairs ← kvs.mapM fun (k, x) => do pure (← encodeAt d k, x)
      let sorted := pairs.mergeSort (fun a b => !bytesLT b.1 a.1)
      unless strictlySorted bytesLT (sorted.map Prod.fst) do throw "codec:duplicate_key"
      let mut out := headBytes 5 pairs.length
      for (k, x) in sorted do
        out ← appendBounded out k
        out ← appendBounded out (← encodeAt d x)
      return out

/-- Root is at depth zero. -/
def encodeLedgerCbor (v : CborVal) : Result ByteArray := encodeAt 33 v

private def readArg (bs : ByteArray) (i ai : Nat) : Result (Nat × Nat) := do
  if ai < 24 then return (ai, i)
  if ai > 27 then throw "codec:invalid_cbor"
  let stop := i + 2^(ai - 24)
  if stop > bs.size then throw "codec:truncated"
  return (fromBigEndian (bs.extract i stop), stop)

private def decodeAt (bs : ByteArray) : Nat → Nat → Result (CborVal × Nat)
  | 0, _ => .error "codec:depth_limit"
  | d+1, i => do
    let some b := bs[i]? | throw "codec:truncated"
    let major := b.toNat / 32
    let ai := b.toNat % 32
    if major == 7 then
      match ai with
      | 20 => return (.bool false, i+1)
      | 21 => return (.bool true, i+1)
      | 22 => return (.null, i+1)
      | _ => throw "codec:invalid_cbor"
    let (n, start) ← readArg bs (i+1) ai
    if major == 0 then return (.uint n, start)
    if start + n > bs.size then throw "codec:truncated"
    match major with
    | 2 => return (.bytes (bs.extract start (start+n)), start+n)
    | 3 =>
      let some s := String.fromUTF8? (bs.extract start (start+n)) | throw "codec:utf8"
      return (.text s, start+n)
    | 4 =>
      let mut xs : List CborVal := []
      let mut pos := start
      for _ in [:n] do
        let (x, j) ← decodeAt bs d pos
        xs := x :: xs
        pos := j
      return (.array xs.reverse, pos)
    | 5 =>
      let mut kvs : List (CborVal × CborVal) := []
      let mut pos := start
      for _ in [:n] do
        let (k, j) ← decodeAt bs d pos
        let (x, stop) ← decodeAt bs d j
        kvs := (k, x) :: kvs
        pos := stop
      return (.map kvs.reverse, pos)
    | _ => throw "codec:invalid_cbor"

/-- The value `bs` is the one encoding of. -/
def decodeLedgerCbor (bs : ByteArray) : Result CborVal := do
  if bs.size > maxCborBytes then throw "codec:byte_limit"
  let (v, stop) ← decodeAt bs 33 0
  if stop != bs.size || (← encodeLedgerCbor v) != bs then throw "codec:noncanonical"
  return v

private def decodes (b : List UInt8) : Bool := (decodeLedgerCbor ⟨b.toArray⟩).toBool
-- Keys are texts: no number, bytes, truth value, null or array
#guard [[0xa1, 1, 0], [0xa1, 0x41, 0x61, 0], [0xa1, 0xf5, 0], [0xa1, 0xf6, 0], [0xa1, 0x80, 0], [0xa2, 1, 0, 0x61, 0x61, 0], [0xa2, 0x61, 0x61, 0, 1, 0]].all (!decodes ·)
-- They rise, and none comes twice. A byte order mark is a character like any other
#guard decodes [0xa2, 0x61, 0x62, 0, 0x62, 0x61, 0x61, 0] && !decodes [0xa2, 0x62, 0x61, 0x61, 0, 0x61, 0x62, 0] && !decodes [0xa2, 0x61, 0x61, 0, 0x61, 0x61, 0]
#guard decodes [0x64, 0xef, 0xbb, 0xbf, 0x61] && decodes [0x64, 0x61, 0xef, 0xbb, 0xbf] && decodes [0x61, 0x61]

def CborVal.field? (v : CborVal) (name : String) : Option CborVal :=
  match v with
  | .map xs => xs.findSome? fun
    | (.text k, x) => if k == name then some x else none
    | _ => none
  | _ => none

abbrev U256 := Fin (2^256)

/-- What holds of an optional value is decided by looking at it. Without this, `∀ n ∈ limit, …` over an
    `Option U256` would take the instance for `∀ n : Fin k` and try every one of the 2^256. -/
instance (priority := high) decideOption {α : Type} (o : Option α) (p : α → Prop) [DecidablePred p] :
    Decidable (∀ a, a ∈ o → p a) :=
  match o with
  | none => .isTrue fun _ h => nomatch h
  | some x => if h : p x then .isTrue fun _ e => Option.some.inj e ▸ h else .isFalse fun all => h (all x rfl)

def checkedU256 (n : Nat) : Option U256 :=
  if h : n < 2^256 then some ⟨n, h⟩ else none

def bytesToU256 (b : ByteArray) : Option U256 :=
  if b.size == 32 then checkedU256 (fromBigEndian b) else none

def framedString (s : String) := uint32be s.toUTF8.size ++ s.toUTF8

/-- The hash under which Chronolog stores bytes that name nothing else. -/
def storedHash (raw : ByteArray) : Result Digest32 :=
  (encodeLedgerCbor (.array [.bytes raw, .array []])).map fun node => sha256 ((framedString "chronolog/cas/v1").push 0 ++ node)

def prefixedHash (tag : String) (payload : ByteArray) : Digest32 := sha256 (tag.toUTF8 ++ payload)

def prefixedCbor (tag : String) (v : CborVal) : Result Digest32 :=
  (encodeLedgerCbor v).map (prefixedHash tag)

/-- An asset's id with its last bit set if somebody can freeze what others have of it, and clear if nobody ever can. -/
def markedId (id : Digest32) (freezable : Bool) : Digest32 :=
  ⟨id.data.setIfInBounds 31 (id.data[31]?.getD 0 &&& 0xfe ||| if freezable then 1 else 0)⟩
/-- Whether somebody can freeze what others have of this, told from its id alone. -/
def canFreeze (what : Digest32) : Bool := what.data[31]?.any (· &&& 1 = 1)
theorem markedId_size (id : Digest32) (b : Bool) : (markedId id b).size = id.size := Array.size_setIfInBounds
/-- **The id tells the truth.** -/
theorem canFreeze_marked (id : Digest32) (b : Bool) (whole : id.size = 32) : canFreeze (markedId id b) = b := by
  have h : 31 < id.data.size := by have : id.data.size = 32 := whole; omega
  have bits : ∀ x : UInt8, (x &&& 0xfe ||| if b then 1 else 0) &&& 1 = if b then 1 else 0 := by
    intro x
    have split_ : ∀ a c : UInt8, (a ||| c) &&& 1 = a &&& 1 ||| c &&& 1 := fun a c => UInt8.eq_of_toBitVec_eq (by ext i; simp [Bool.and_or_distrib_right])
    rw [split_, UInt8.and_assoc, show (0xfe : UInt8) &&& 1 = 0 from rfl, UInt8.and_zero, UInt8.zero_or]
    cases b <;> rfl
  rw [canFreeze, markedId, Array.getElem?_setIfInBounds_self_of_lt h, Option.any_some, bits]
  cases b <;> rfl

/-- The thing that begins with ask `index` of a transition. -/
def thingId (tx : Digest32) (index : Nat) : Digest32 := prefixedHash "chronolog-ledger/thing/v1" (tx ++ uint32be index)
/-- The row that lies at place `index` among those a transition lays. -/
def rowId (tx : Digest32) (index : Nat) : Digest32 := prefixedHash "chronolog-ledger/row/v1" (tx ++ uint32be index)
/-- Lane `lane` of the row that lies at place `index` among those a transition lays (`lanes = some k`). -/
def laneRowId (tx : Digest32) (index lane : Nat) : Digest32 :=
  prefixedHash "chronolog-ledger/lane-row/v1" (tx ++ uint32be index ++ uint32be lane)
/-- Who an asset is where it gives and takes back what there is of it. It is never the id of a key. -/
def assetPrincipal (resourceId : Digest32) : Digest32 := prefixedHash "chronolog-ledger/asset-principal/v2" resourceId
/-- What a unit of a collection is called in rows: an asset of which there is one. -/
def unitId (collection unit : Digest32) : Digest32 := markedId (prefixedHash "chronolog-ledger/unit/v1" (collection ++ unit)) (canFreeze collection)
/-- Whether somebody is frozen in an asset has a topic of its own, which only the asset's freezer ever writes. -/
def frozenId (owner what : Digest32) : Digest32 := prefixedHash "chronolog-ledger/frozen/v1" (owner ++ what)
/-- The type of a statement, by its name. -/
def statementType (name : String) : Digest32 := prefixedHash "chronolog-ledger/statement-type/v1" (framedString name)
/-- The name of laws: the way out that they name, and the hash of all the rest. -/
def lawsId (exit rest : Digest32) : Digest32 := prefixedHash "chronolog-ledger/laws/v1" (exit ++ rest)
/-- The topic id of a law-governed program's admission row: `admitted/<hash of laws and module>`. -/
def admittedId (laws module : Digest32) : Digest32 := prefixedHash "chronolog-ledger/admitted/v1" (laws ++ module)
/-- Anti-copying commit hash for a checker's proof-check run (Spec 17 §6). -/
def admitCommit (laws module proof checker marks : Digest32) : Digest32 :=
  prefixedHash "chronolog-ledger/admit-commit/v1" (laws ++ module ++ proof ++ checker ++ marks)

end ChronologLedger

import ChronologLedger.Sha256

namespace ChronologLedger

abbrev Digest32 := ByteArray
abbrev PrincipalId := Digest32
abbrev Root := Option Digest32
abbrev Table := List (ByteArray × ByteArray)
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

def casRef (h : Digest32) : CborVal := .array [.text "cas", .bytes h]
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

/-! ### In whatever order the fields of a row are given -/

private theorem sort_two {β : Type} (le : β → β → Bool) (x y : β) : [x, y].mergeSort le = if le x y then [x, y] else [y, x] := by
  simp

private theorem encode_swap (d : Nat) (k l : String) (a b : CborVal) :
    encodeAt (d+2) (.map [(.text k, a), (.text l, b)]) = encodeAt (d+2) (.map [(.text l, b), (.text k, a)]) := by
  have key : ∀ s, encodeAt (d+1) (.text s) = .error "codec:byte_limit" ∨ ∃ e, encodeAt (d+1) (.text s) = .ok e := fun s => by
    simp only [encodeAt, appendBounded]
    split
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
  rw [encodeAt, encodeAt]
  simp only [List.all_cons, List.all_nil, CborVal.isText, Bool.and_true, ↓reduceIte, pure_bind, List.mapM_cons, List.mapM_nil]
  rcases key k with hk | ⟨ek, hk⟩ <;> rcases key l with hl | ⟨el, hl⟩ <;> simp only [hk, hl, bind, Except.bind, pure, Except.pure]
  simp only [sort_two]
  have asymm : bytesLT ek el = true → bytesLT el ek = false := fun h => by
    simp only [bytesLT, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
    have : Std.Asymm (· < · : UInt8 → UInt8 → Prop) := ⟨fun _ _ => UInt8.lt_asymm⟩
    exact List.lt_asymm h
  cases h : bytesLT ek el with
  | true => simp only [asymm h, List.length_cons, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  | false => cases h' : bytesLT el ek with
    | true => simp only [List.length_cons, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    | false => simp [strictlySorted, h, h', throw, throwThe, MonadExceptOf.throw]

private theorem encode_array (d : Nat) {α : Type} (f g : α → CborVal) : ∀ (zs : List α), (∀ z ∈ zs, encodeAt d (f z) = encodeAt d (g z)) →
    encodeAt (d+1) (.array (zs.map f)) = encodeAt (d+1) (.array (zs.map g)) := by
  intro zs same
  simp only [encodeAt, List.length_map]
  generalize headBytes 4 zs.length = out
  congr 1
  induction zs generalizing out with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons, List.forIn_cons, same z List.mem_cons_self]
    cases encodeAt d (g z) with
    | error e => rfl
    | ok v =>
      simp only [bind, Except.bind]
      cases appendBounded out v with
      | error e => rfl
      | ok o => exact ih (fun y hy => same y (List.mem_cons_of_mem _ hy)) o

/-- Rows of two fields encode alike in whatever order the fields are given. -/
theorem encode_rows (tag k l : String) {α : Type} (f g : α → CborVal) (zs : List α)
    (same : ∀ z ∈ zs, f z = g z ∨ ∃ a b, f z = .map [(.text k, a), (.text l, b)] ∧ g z = .map [(.text l, b), (.text k, a)]) :
    encodeLedgerCbor (fields [(tag, .array (zs.map f))]) = encodeLedgerCbor (fields [(tag, .array (zs.map g))]) := by
  have rows : encodeAt 32 (.array (zs.map f)) = encodeAt 32 (.array (zs.map g)) := encode_array 31 f g zs fun z hz => by
    rcases same z hz with e | ⟨a, b, e, e'⟩
    · rw [e]
    · rw [e, e', encode_swap 29]
  simp only [encodeLedgerCbor, fields, List.map_cons, List.map_nil]
  rw [encodeAt, encodeAt]
  simp only [List.all_cons, List.all_nil, CborVal.isText, Bool.and_true, ↓reduceIte, pure_bind, List.mapM_cons, List.mapM_nil]
  cases encodeAt 32 (.text tag) with
  | error e => rfl
  | ok t => simp only [bind, Except.bind, pure, Except.pure, List.mergeSort_singleton, List.forIn_cons, List.forIn_nil, rows, List.length_singleton, List.map_cons, List.map_nil]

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

def u256ToBytes (n : U256) := bigEndian 32 n.val
def bytesToU256 (b : ByteArray) : Option U256 :=
  if b.size == 32 then checkedU256 (fromBigEndian b) else none

def addU256 (a b : U256) := checkedU256 (a.val + b.val)
def subU256 (a b : U256) := if a < b then none else checkedU256 (a.val - b.val)
def mulU256 (a b : U256) := checkedU256 (a.val * b.val)
def mulDivU256 (a b d : U256) :=
  if d.val == 0 then none else checkedU256 (a.val * b.val / d.val)

def framedString (s : String) := uint32be s.toUTF8.size ++ s.toUTF8

/-- The hash under which Chronolog stores bytes that name nothing else. -/
def storedHash (raw : ByteArray) : Result Digest32 :=
  (encodeLedgerCbor (.array [.bytes raw, .array []])).map fun node => sha256 ((framedString "chronolog/cas/v1").push 0 ++ node)

def prefixedHash (tag : String) (payload : ByteArray) : Digest32 := sha256 (tag.toUTF8 ++ payload)

def prefixedCbor (tag : String) (v : CborVal) : Result Digest32 :=
  (encodeLedgerCbor v).map (prefixedHash tag)

def principalId (key : ByteArray) : Digest32 := prefixedHash "chronolog/principal/v1" key

def freshObjectId (tx : Digest32) (index : Nat) : Digest32 :=
  prefixedHash "chronolog-ledger/obj/v1" (tx ++ uint32be index)

/-- The id under which a predicate-guarded object has accounts (`objectPrincipal`): the hash of the CBOR
    map from the tag to the object's id. A predicate can compute it, and since no other preimage of an
    id starts with a map, it is never a key's principal id. -/
def objectPrincipal (objectId : Digest32) : Digest32 :=
  sha256 (⟨#[0xa1, 0x78, 36]⟩ ++ "chronolog-ledger/object-principal/v1".toUTF8 ++ ⟨#[0x58, 32]⟩ ++ objectId)

/-- Who an asset is where it gives and takes back what there is of it. Like that of an object, it is never a key's. -/
def assetPrincipal (resourceId : Digest32) : Digest32 :=
  sha256 (⟨#[0xa1, 0x78, 35]⟩ ++ "chronolog-ledger/asset-principal/v1".toUTF8 ++ ⟨#[0x58, 32]⟩ ++ resourceId)
/-- What a unit of a collection is called in rows: an asset of which there is one. -/
def unitId (collection unit : Digest32) : Digest32 := prefixedHash "chronolog-ledger/unit/v1" (collection ++ unit)

def executionAttestationPreimage := prefixedCbor "chronolog-ledger/qc-exec/v2"

end ChronologLedger

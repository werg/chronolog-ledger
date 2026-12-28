import ChronologLedger.Cbor
import ChronologLedger.Rows

/-!
# Spec 03 and Spec 11 §2's canonical types and encodings

Assets, rows, things that are asked, signed statements, `Deal`, `Own`, `BookTx`, and `Entry`, as
`crates/book/src/types.rs`, `rows.rs`, `ask.rs`, and `crates/rules/src/types.rs` define them.
-/

namespace ChronologLedger

abbrev ResourceId := Digest32
abbrev VerifySignature := PrincipalId → Digest32 → ByteArray → Bool

def amountBytes (a : Nat) := CborVal.bytes (bigEndian 32 a)

/-! ## Assets -/

/-- Who may make more of an asset: only the transition that defines it, or its issuer, who signs or is a thing that is asked. -/
inductive MintedBy where
  | nobody | issuer
  deriving DecidableEq

def MintedBy.name : MintedBy → String
  | .nobody => "nobody"
  | .issuer => "issuer"

structure ResourceDescriptor where
  fungible : Bool
  originLogId : Digest32
  originDomainId : String
  issuerPrincipalId : PrincipalId
  /-- Who can freeze what others have of it: somebody who signs, or a thing that is asked. None: nobody ever. -/
  freezer : Option PrincipalId := none
  salt : Digest32
  displayDecimals : Nat
  mintedBy : MintedBy
  /-- The most of it there may be at a time. -/
  maxSupply : Option U256
  metadataDigest : Digest32
  deriving DecidableEq

def ResourceDescriptor.encode (d : ResourceDescriptor) := fields [
  ("kind", .text (if d.fungible then "fungible" else "non-fungible")),
  ("originLogId", .bytes d.originLogId), ("originDomainId", .text d.originDomainId),
  ("issuerPrincipalId", .bytes d.issuerPrincipalId), ("freezer", nullable .bytes d.freezer), ("salt", .bytes d.salt), ("displayDecimals", .uint d.displayDecimals),
  ("mintedBy", .text d.mintedBy.name), ("maxSupply", nullable (fun n : U256 => amountBytes n.val) d.maxSupply),
  ("metadataDigest", .bytes d.metadataDigest)]

/-- An asset is called by all that is said of it (Spec 14 §3), so that no other definition can take its place. The last bit says whether it has a freezer. -/
def ResourceDescriptor.resourceId (d : ResourceDescriptor) : ResourceId :=
  match prefixedCbor "chronolog-ledger/asset/v1" d.encode with | .ok id => markedId id d.freezer.isSome | .error _ => ByteArray.empty

structure SupplyRecord where
  resourceId : ResourceId
  totalMinted : Nat := 0
  totalBurned : Nat := 0
  circulating : Nat := 0
  deriving DecidableEq

def SupplyRecord.encode (s : SupplyRecord) := fields [
  ("totalMinted", amountBytes s.totalMinted),
  ("totalBurned", amountBytes s.totalBurned), ("circulating", amountBytes s.circulating)]

/-- What names an account: a principal, and what lies there: an asset that is counted, or a unit of a collection. -/
abbrev AccountKey := PrincipalId × ResourceId

/-- What is carried out at most once, whoever signs it and however often: an intention, and the account where its mark
    lies (Spec 14 §3). The first 4 bytes of `id` say until which minute it can be carried out at all. -/
structure Once where
  at_ : PrincipalId
  id : Digest32
  deriving DecidableEq
def Once.encode (o : Once) := fields [("at", .bytes o.at_), ("id", .bytes o.id)]
/-- The minute after which it cannot be carried out any more; none for one that is for good. -/
def untilMinute (id : Digest32) : Option Nat :=
  let n := fromBigEndian (id.extract 0 4)
  if n = 2^32 - 1 then none else some n
def Once.until_ (o : Once) : Option Nat := untilMinute o.id

/-! ## Rows (Spec 17 §2)

The laws of `Rows.lean` speak of numbers. A principal is one more than its bytes as a number, since 0 stands for whoever
lays a row; an asset is its bytes as a number. What is greater than every principal stands for the thing that begins with an ask of
the same transition, until the row is laid. -/

def placeOf (p : PrincipalId) : Rows.Place := fromBigEndian p + 1
def principalOf (p : Rows.Place) : PrincipalId := bigEndian 32 (p - 1)
def assetOf (r : ResourceId) : Rows.Asset := fromBigEndian r
def resourceOf (a : Rows.Asset) : ResourceId := bigEndian 32 a

def askPlace (i : Nat) : Rows.Place := 2^256 + 1 + i
def placeAsk (p : Rows.Place) : Option Nat := if 2^256 < p then some (p - (2^256 + 1)) else none
def encodeNamed (p : Rows.Place) : CborVal :=
  if p = Rows.layer then fields [("kind", .text "layer")]
  else if let some i := placeAsk p then fields [("kind", .text "ask"), ("index", .uint i)]
  else fields [("kind", .text "one"), ("principalId", .bytes (principalOf p))]
/-- `per` 0 is the whole row, and is written as nothing. -/
def encodeTerms (c : Rows.Cond) : CborVal := fields [
  ("by", nullable encodeNamed c.by_), ("of", .bytes (resourceOf c.pay)), ("least", amountBytes c.least),
  ("per", if c.per = 0 then .null else amountBytes c.per), ("only", nullable encodeNamed c.only), ("from", .uint c.from_),
  ("until", if c.days = 0 then fields [("kind", .text "day"), ("number", .uint c.until_)]
    else fields [("kind", .text "days"), ("number", .uint c.days)]), ("bound", .bool c.bound)]
def minLanes : Nat := 2
def maxLanes : Nat := 64
def minStandingPeriodMs : Nat := 60000

def encodeStanding (s : Rows.Standing) : CborVal := fields [
  ("nextMs", .uint s.nextMs), ("periodMs", .uint s.periodMs), ("perPeriod", amountBytes s.perPeriod)]

/-- What an owner attaches to a row they lay. -/
structure Laying where
  terms : Rows.Cond
  form : Option Rows.Cond
  lanes : Option Nat := none
  standing : Option Rows.Standing := none
  deriving DecidableEq
def Laying.encode (l : Laying) : CborVal := fields [
  ("form", nullable encodeTerms l.form),
  ("lanes", nullable .uint l.lanes),
  ("terms", encodeTerms l.terms),
  ("standing", nullable encodeStanding l.standing)]

/-- What a supply is of: an asset that is counted, or one unit of a collection. -/
structure SupplyOf where
  resourceId : ResourceId
  unit : Option Digest32
  deriving DecidableEq
/-- What of it lies in rows. -/
def SupplyOf.what (of_ : SupplyOf) : ResourceId := match of_.unit with
  | none => of_.resourceId
  | some u => unitId of_.resourceId u
def SupplyOf.encode (of_ : SupplyOf) : CborVal := fields [("kind", .text "supply"), ("resourceId", .bytes of_.resourceId), ("unit", nullable .bytes of_.unit)]

/-- A row that a transition takes from: what somebody has free of an asset, one that was laid, or what there isn't yet of
    an asset or of one unit of a collection. A take from that makes it. -/
inductive RowSource where
  | balance (k : AccountKey)
  | row (id : Digest32)
  | supply (of_ : SupplyOf)
  deriving DecidableEq
def RowSource.encode : RowSource → CborVal
  | .balance k => fields [("kind", .text "balance"), ("owner", .bytes k.1), ("resourceId", .bytes k.2)]
  | .row id => fields [("kind", .text "row"), ("rowId", .bytes id)]
  | .supply x => x.encode
def RowSource.supply? : RowSource → Option SupplyOf
  | .supply x => some x
  | _ => none

/-- Where a take goes: to somebody, to the thing that begins with an ask of the same transition, or back to the supply,
    which destroys it. -/
inductive Goes where
  | one (p : PrincipalId)
  | ask (i : Nat)
  | supply (of_ : SupplyOf)
  deriving DecidableEq
def Goes.encode : Goes → CborVal
  | .one p => fields [("kind", .text "one"), ("principalId", .bytes p)]
  | .ask i => fields [("kind", .text "ask"), ("index", .uint i)]
  | .supply x => x.encode
def Goes.supply? : Goes → Option SupplyOf
  | .supply x => some x
  | _ => none

/-- So much of the row at `row` among the transition's goes to `to_`, on the word of `by_`: somebody who signs, or an asset, for what
    its issuer makes of it. -/
structure RowTake where
  row : Nat
  amount : U256
  by_ : PrincipalId
  to_ : Goes
  laid : Option Laying
  /-- Whether it is theirs already, such as what comes back to them: it arrives like any other money, and pays for nothing that is asked for them. -/
  owed : Bool
  deriving DecidableEq
def RowTake.encode (t : RowTake) : CborVal := fields [("row", .uint t.row), ("amount", amountBytes t.amount.val), ("by", .bytes t.by_),
  ("to", t.to_.encode), ("laid", nullable Laying.encode t.laid), ("owed", .bool t.owed)]
/-- What somebody has to get from others in all, beside what their rows say. -/
structure RowWant where
  to_ : PrincipalId
  of_ : ResourceId
  amount : U256
  form : Option Rows.Cond
  deriving DecidableEq
def RowWant.encode (w : RowWant) : CborVal := fields [("to", .bytes w.to_), ("of", .bytes w.of_), ("amount", amountBytes w.amount.val),
  ("form", nullable encodeTerms w.form)]
/-- A row that was laid, as its topic keeps it. -/
def encodeRow (r : Rows.Row) : CborVal := fields [("owner", .bytes (principalOf r.owner)), ("resourceId", .bytes (resourceOf r.what)),
  ("amount", amountBytes r.n), ("laid", (Laying.mk r.toCond r.form none r.standing).encode)]

/-! ## Things that are asked (Spec 04, Spec 03 §2.1) -/

/-- A row of another thing's state (contracts read and write their own state directly). -/
structure StateKey where
  at_ : PrincipalId
  key : ByteArray
  deriving DecidableEq
def StateKey.encode (k : StateKey) : CborVal := fields [("at", .bytes k.at_), ("key", .bytes k.key)]
/-- An account that the answer may pay in this asset: somebody's, or the thing's own. -/
structure Pays where
  of_ : ResourceId
  to_ : Option PrincipalId
  deriving DecidableEq
def Pays.encode (p : Pays) : CborVal := fields [("of", .bytes p.of_), ("to", nullable .bytes p.to_)]
/-- Per-asset spend ceiling for an ask (Spec 18 §6). -/
structure GivesCap where
  of_ : ResourceId
  max : U256
  deriving DecidableEq
def GivesCap.encode (c : GivesCap) : CborVal := fields [("of", .bytes c.of_), ("max", amountBytes c.max.val)]
structure Ask where
  /-- None: a new one begins here at `thingId tx index`. -/
  thing : Option PrincipalId
  /-- The program that its asker has agreed to (enforced by Chronolog's runner). -/
  program : Digest32
  /-- What is wanted of it, in its program's own words. -/
  input : ByteArray
  /-- The most work its program may take. The entry counts all of it, used or not. -/
  fuel : Nat
  /-- Hash of the private blob in `brings` handed only to this contract. -/
  brings : Option Digest32 := none
  /-- Cross-thing rows of state read by the book and shown to this contract. -/
  reads : List StateKey := []
  pays : List Pays := []
  /-- How many rows its answer may lay. -/
  lays : Nat := 0
  /-- Optional per-asset spend ceiling (Spec 18 §6). -/
  maxGives : Option (List GivesCap) := none
  /-- Optional signer scope (Spec 18 §6): when present, only these signers are shown in `Mine.signers`. -/
  forSigners : Option (List PrincipalId) := none
  deriving DecidableEq
def Ask.encode (a : Ask) : CborVal := fields [("thing", nullable .bytes a.thing), ("program", .bytes a.program),
  ("input", .bytes a.input), ("fuel", .uint a.fuel), ("brings", nullable .bytes a.brings),
  ("reads", .array (a.reads.map (·.encode))), ("pays", .array (a.pays.map (·.encode))),
  ("lays", .uint a.lays), ("maxGives", nullable (fun cs => .array (cs.map (·.encode))) a.maxGives),
  ("forSigners", nullable byteStrings a.forSigners)]

/-! ## Freezing (Spec 13 §6, layer 1 `rules`) -/

/-- Freezes an account in an asset, or in one unit of a collection, or releases it. `reason`: the hash of a text that says why. -/
structure Freeze where
  owner : PrincipalId
  of_ : SupplyOf
  freeze : Bool
  reason : Digest32
  deriving DecidableEq
def Freeze.encode (f : Freeze) : CborVal := fields [("owner", .bytes f.owner), ("resourceId", .bytes f.of_.resourceId), ("unit", nullable .bytes f.of_.unit),
  ("freeze", .bool f.freeze), ("reason", .bytes f.reason)]
def Freeze.key (f : Freeze) : AccountKey := (f.owner, f.of_.what)
/-- That somebody is frozen: since when, and why. -/
structure Frozen where
  atMs : Nat
  reason : Digest32
  deriving DecidableEq
def Frozen.encode (k : AccountKey) (f : Frozen) : CborVal := fields [("atMs", .uint f.atMs), ("owner", .bytes k.1), ("reason", .bytes f.reason), ("resourceId", .bytes k.2)]
/-- Whose a laid row is, and what lies in it. -/
def encodeHolder (k : AccountKey) : CborVal := fields [("owner", .bytes k.1), ("resourceId", .bytes k.2)]

/-! ## The entry in layers (Spec 03 §2.1) -/

/-- The rules' own part of an entry: what is frozen or let go, whose laid rows are looked at, and what it says about the rules themselves. -/
structure Own where
  /-- It announces the money book that the rules name, which stands from `bookFrom` of their config on (Spec 05 §5). -/
  book : Bool := false
  freezes : List Freeze := []
  holders : List AccountKey := []
  /-- Good under these rules of the ledger alone. None: also under later ones (Spec 12 §6). -/
  rules : Option Digest32 := none
  deriving DecidableEq

/-- How many rows it makes the rules look at. -/
def Own.rows (o : Own) : Nat := o.freezes.length + o.holders.length + if o.book then 1 else 0

def Own.encode (o : Own) : CborVal := fields [
  ("book", .bool o.book),
  ("rules", nullable .bytes o.rules),
  ("freezes", .array (o.freezes.map (·.encode))),
  ("holders", .array (o.holders.map encodeHolder))]

def ownHash (o : Own) : Result Digest32 := (encodeLedgerCbor o.encode).map sha256

/-- Layer-2 money-book deal: what signers agree to about money and contracts. -/
structure Deal where
  logId : Digest32
  domainId : String
  /-- Nothing in it counts before the one or after the other. -/
  validFromMs : Option Nat := none
  validUntilMs : Option Nat := none
  once : Once
  signers : List PrincipalId
  /-- The rows that `takes` take from, each once. In the bytes they are called `rows`. -/
  sources : List RowSource := []
  /-- All carried out or none. -/
  takes : List RowTake := []
  wants : List RowWant := []
  /-- The things whose word it needs. -/
  asks : List Ask := []
  /-- The statements it relies on, by their digests. -/
  statements : List Digest32 := []
  definitions : List ResourceDescriptor := []
  /-- How many bytes of other logs it shows at most. It names them itself, so that whoever orders it and whoever judges it count the same. -/
  shows : Nat := 0
  deriving DecidableEq

def encodeDeal (d : Deal) := fields [
  ("logId", .bytes d.logId), ("domainId", .text d.domainId),
  ("validFromMs", nullable .uint d.validFromMs), ("validUntilMs", nullable .uint d.validUntilMs),
  ("rows", .array (d.sources.map (·.encode))), ("takes", .array (d.takes.map (·.encode))), ("wants", .array (d.wants.map (·.encode))),
  ("once", d.once.encode), ("signers", byteStrings d.signers), ("asks", .array (d.asks.map (·.encode))),
  ("statements", byteStrings d.statements), ("definitions", .array (d.definitions.map (·.encode))), ("shows", .uint d.shows)]

/-- `Deal` without `signers`, `statements`, and `shows` (Spec 03 §2.1 `DealPlan`). -/
def encodeDealPlan (d : Deal) := fields [
  ("logId", .bytes d.logId), ("domainId", .text d.domainId),
  ("validFromMs", nullable .uint d.validFromMs), ("validUntilMs", nullable .uint d.validUntilMs),
  ("rows", .array (d.sources.map (·.encode))), ("takes", .array (d.takes.map (·.encode))), ("wants", .array (d.wants.map (·.encode))),
  ("once", d.once.encode), ("asks", .array (d.asks.map (·.encode))),
  ("definitions", .array (d.definitions.map (·.encode)))]

/-- A book-level entry: `deal`, the hash of `own`, a place for each signer's signature, which is empty for whoever wrote the entry, and per-ask private `brings`. -/
structure BookTx where
  deal : Deal
  own : Digest32
  signatures : List (Option ByteArray)
  brings : List ByteArray := []

/-- A full ledger entry (layer 1 `rules` + layer 2 `book`). -/
structure Entry where
  deal : Deal
  own : Own := {}
  signatures : List (Option ByteArray)
  brings : List ByteArray := []
  /-- What the book may take in all, by what the entry says. The runner lets it take no more. -/
  bookMay : Nat := 0

def Entry.toBookTx (e : Entry) (ownDigest : Digest32) : BookTx := ⟨e.deal, ownDigest, e.signatures, e.brings⟩

/-- Something principals signed outside the transaction; each signer signs `statementDigest`. -/
structure StatementCore where
  logId : Digest32
  domainId : String
  typeId : Digest32
  signers : List PrincipalId
  payload : ByteArray

structure SignedStatement where
  core : StatementCore
  signatures : List ByteArray

def encodeStatementCore (s : StatementCore) := fields [
  ("logId", .bytes s.logId), ("domainId", .text s.domainId), ("typeId", .bytes s.typeId), ("signers", byteStrings s.signers), ("payload", .bytes s.payload)]

/-- `SHA-256("chronolog-ledger/tx/v3" || SHA-256(CBOR(deal)) || own)`. -/
def txId (d : Deal) (own : Digest32) : Result Digest32 :=
  (encodeLedgerCbor (encodeDeal d)).map fun bs => prefixedHash "chronolog-ledger/tx/v3" (sha256 bs ++ own)
/-- `SHA-256("chronolog-ledger/plan/v2" || SHA-256(CBOR(plan)) || own)`. -/
def planId (d : Deal) (own : Digest32) : Result Digest32 :=
  (encodeLedgerCbor (encodeDealPlan d)).map fun bs => prefixedHash "chronolog-ledger/plan/v2" (sha256 bs ++ own)
/-- Neither the signers, the statements, nor `shows` of a deal change its plan. -/
theorem planId_unsigned (d : Deal) (own : Digest32) (signers : List PrincipalId) (digests : List Digest32) (shows : Nat) :
    planId { d with signers, statements := digests, shows } own = planId d own := rfl
def statementDigest (s : StatementCore) := prefixedCbor "chronolog-ledger/statement/v1" (encodeStatementCore s)

/-- What each signer signs. -/
def sigPayload (logId : Digest32) (domainId : String) (tx : Digest32) : Digest32 :=
  prefixedHash "chronolog-ledger/tx-sig/v1" (logId ++ framedString domainId ++ tx)

/-! ## Strict readers

A record reader refuses extra fields as well as missing ones, so nothing a signer committed to can
be projected away. -/

namespace Read

def invalid : String := "codec:invalid_cbor"

/-- The values of exactly the fields `names`, in that order. -/
def record (names : List String) (v : CborVal) : Result (List CborVal) := do
  let .map kvs := v | throw invalid
  unless kvs.length == names.length do throw invalid
  names.mapM fun name => match v.field? name with
    | some x => .ok x
    | none => .error invalid

def bytes : CborVal → Result ByteArray
  | .bytes b => .ok b
  | _ => .error invalid
def digest (v : CborVal) : Result Digest32 := do
  let b ← bytes v
  if b.size == 32 then return b else throw invalid
def text : CborVal → Result String
  | .text s => .ok s
  | _ => .error invalid
/-- Where a ledger stands: the name of a topic in Chronolog's tree, or `/` for the root of its log.
    At most 256 characters: Chronolog makes no longer name than 512, and the ledger's own topics add some 150. -/
def isDomainId (s : String) : Bool :=
  let part (p : List Char) := !p.isEmpty && p.length ≤ 64 && p != ['.'] && p != ['.', '.'] && p.all fun c => c.isAlphanum || c ∈ ['.', '_', '-']
  s == "/" || s.length ≤ 256 && (s.toList.splitOn '/').all part
def domainId (v : CborVal) : Result String := do
  let s ← text v
  if isDomainId s then return s else throw invalid
def flag : CborVal → Result Bool
  | .bool b => .ok b
  | _ => .error invalid
def upTo (max : Nat) : CborVal → Result Nat
  | .uint n => if n ≤ max then .ok n else .error invalid
  | _ => .error invalid
def u64 := upTo (2^64 - 1)
def u32 := upTo (2^32 - 1)
def amount (v : CborVal) : Result U256 := do
  let some n := bytesToU256 (← bytes v) | throw invalid
  return n
def list {α : Type} (read : CborVal → Result α) : CborVal → Result (List α)
  | .array xs => xs.mapM read
  | _ => .error invalid
def opt {α : Type} (read : CborVal → Result α) : CborVal → Result (Option α)
  | .null => .ok none
  | v => (read v).map some
/-- Bytes that are themselves canonical ledger CBOR. -/
def canonical (v : CborVal) : Result ByteArray := do
  let b ← bytes v
  match decodeLedgerCbor b with
  | .ok _ => return b
  | .error _ => throw invalid
def kind (v : CborVal) : Result String :=
  match v.field? "kind" with
  | some k => text k
  | none => .error invalid

def once (v : CborVal) : Result Once := do
  let [a, i] ← record ["at", "id"] v | throw invalid
  return ⟨← digest a, ← digest i⟩

def descriptor (v : CborVal) : Result ResourceDescriptor := do
  let [k, l, dom, iss, fr, salt, dec, pol, mx, about] ← record ["kind", "originLogId", "originDomainId",
    "issuerPrincipalId", "freezer", "salt", "displayDecimals", "mintedBy", "maxSupply", "metadataDigest"] v
    | throw invalid
  let fungible ← match ← text k with
    | "fungible" => pure true
    | "non-fungible" => pure false
    | _ => throw invalid
  let mintedBy ← match ← text pol with
    | "nobody" => pure MintedBy.nobody
    | "issuer" => pure .issuer
    | _ => throw invalid
  return {
    fungible, originLogId := ← digest l, originDomainId := ← domainId dom,
    issuerPrincipalId := ← digest iss, freezer := ← opt digest fr, salt := ← digest salt, displayDecimals := ← u32 dec, mintedBy,
    maxSupply := ← opt amount mx, metadataDigest := ← digest about }

def named (v : CborVal) : Result Rows.Place := do
  match ← kind v with
  | "layer" => let _ ← record ["kind"] v; return Rows.layer
  | "one" =>
    let [_, p] ← record ["kind", "principalId"] v | throw invalid
    return placeOf (← digest p)
  | "ask" =>
    let [_, i] ← record ["kind", "index"] v | throw invalid
    return askPlace (← u32 i)
  | _ => throw invalid
def positive (n : Nat) : Result Nat := if n = 0 then throw invalid else return n
/-- "At least 5 for each 0" would be a price of nothing, and "for 0 days" open to nobody: neither can be written. -/
def terms (v : CborVal) : Result Rows.Cond := do
  let [b, of_, l, p, o, f, u, w] ← record ["by", "of", "least", "per", "only", "from", "until", "bound"] v | throw invalid
  let [_, n] ← record ["kind", "number"] u | throw invalid
  let isDay := (← kind u) == "day"
  unless isDay || (← kind u) == "days" do throw invalid
  let number ← if isDay then u64 n else do positive (← upTo 36525 n)
  let piece ← opt (fun v => do positive (← amount v).val) p
  return {
    by_ := ← opt named b, pay := assetOf (← digest of_), least := (← amount l).val, per := piece.getD 0,
    only := ← opt named o, from_ := ← u64 f, until_ := if isDay then number else 0, days := if isDay then 0 else number, bound := ← flag w }
def standingSpec (v : CborVal) : Result Rows.Standing := do
  let [nx, pm, pp] ← record ["nextMs", "periodMs", "perPeriod"] v | throw invalid
  return { nextMs := ← u64 nx, periodMs := ← u64 pm, perPeriod := (← amount pp).val }
def laying (v : CborVal) : Result Laying := do
  let [f, ls, t, st] ← record ["form", "lanes", "terms", "standing"] v | throw invalid
  return { terms := ← terms t, form := ← opt terms f, lanes := ← opt u32 ls, standing := ← opt standingSpec st }
def supplyOf (v : CborVal) : Result SupplyOf := do
  let [_, r, u] ← record ["kind", "resourceId", "unit"] v | throw invalid
  return ⟨← digest r, ← opt digest u⟩
def rowSource (v : CborVal) : Result RowSource := do
  match ← kind v with
  | "balance" =>
    let [_, o, r] ← record ["kind", "owner", "resourceId"] v | throw invalid
    return .balance (← digest o, ← digest r)
  | "row" =>
    let [_, i] ← record ["kind", "rowId"] v | throw invalid
    return .row (← digest i)
  | "supply" => return .supply (← supplyOf v)
  | _ => throw invalid
def goes (v : CborVal) : Result Goes := do
  match ← kind v with
  | "one" =>
    let [_, p] ← record ["kind", "principalId"] v | throw invalid
    return .one (← digest p)
  | "ask" =>
    let [_, i] ← record ["kind", "index"] v | throw invalid
    return .ask (← u32 i)
  | "supply" => return .supply (← supplyOf v)
  | _ => throw invalid
def rowTake (v : CborVal) : Result RowTake := do
  let [r, n, b, t, l, o] ← record ["row", "amount", "by", "to", "laid", "owed"] v | throw invalid
  return ⟨← u32 r, ← amount n, ← digest b, ← goes t, ← opt laying l, ← flag o⟩
def rowWant (v : CborVal) : Result RowWant := do
  let [t, o, n, f] ← record ["to", "of", "amount", "form"] v | throw invalid
  return ⟨← digest t, ← digest o, ← amount n, ← opt terms f⟩

def stateKey (v : CborVal) : Result StateKey := do
  let [a, k] ← record ["at", "key"] v | throw invalid
  return ⟨← digest a, ← bytes k⟩
def pays (v : CborVal) : Result Pays := do
  let [o, t] ← record ["of", "to"] v | throw invalid
  return ⟨← digest o, ← opt digest t⟩
def givesCap (v : CborVal) : Result GivesCap := do
  let [o, m] ← record ["of", "max"] v | throw invalid
  return ⟨← digest o, ← amount m⟩
def ask (v : CborVal) : Result Ask := do
  let [t, p, i, u, br, rs, ps, l, mg, fs] ← record ["thing", "program", "input", "fuel", "brings", "reads", "pays", "lays", "maxGives", "forSigners"] v | throw invalid
  return {
    thing := ← opt digest t, program := ← digest p, input := ← bytes i, fuel := ← u32 u, brings := ← opt digest br,
    reads := ← list stateKey rs, pays := ← list pays ps, lays := ← u32 l,
    maxGives := ← opt (list givesCap) mg, forSigners := ← opt (list digest) fs }
def freeze (v : CborVal) : Result Freeze := do
  let [o, r, u, f, why] ← record ["owner", "resourceId", "unit", "freeze", "reason"] v | throw invalid
  return ⟨← digest o, ⟨← digest r, ← opt digest u⟩, ← flag f, ← digest why⟩
def holder (v : CborVal) : Result AccountKey := do
  let [o, r] ← record ["owner", "resourceId"] v | throw invalid
  return (← digest o, ← digest r)
def own (v : CborVal) : Result Own := do
  let [b, only, fs, hs] ← record ["book", "rules", "freezes", "holders"] v | throw invalid
  return { book := ← flag b, rules := ← opt digest only, freezes := ← list freeze fs, holders := ← list holder hs }
def deal (v : CborVal) : Result Deal := do
  let [rs, sh, ts, ws, as_, l, dom, o, sig, sts, defs, a, z] ← record ["rows", "shows", "takes", "wants", "asks", "logId", "domainId",
    "once", "signers", "statements", "definitions", "validFromMs", "validUntilMs"] v | throw invalid
  return {
    sources := ← list rowSource rs, takes := ← list rowTake ts, wants := ← list rowWant ws, asks := ← list ask as_,
    logId := ← digest l, domainId := ← domainId dom, validFromMs := ← opt u64 a, validUntilMs := ← opt u64 z, once := ← once o,
    signers := ← list digest sig, statements := ← list digest sts, definitions := ← list descriptor defs, shows := ← u32 sh }

def signature (v : CborVal) : Result ByteArray := do
  let b ← bytes v
  if b.size == 3309 then return b else throw invalid

def statement (v : CborVal) : Result SignedStatement := do
  let [c, sigs] ← record ["core", "signatures"] v | throw invalid
  let [l, dom, ty, who, pay] ← record ["logId", "domainId", "typeId", "signers", "payload"] c | throw invalid
  return ⟨⟨← digest l, ← domainId dom, ← digest ty, ← list digest who, ← canonical pay⟩, ← list signature sigs⟩

def supply (resourceId : ResourceId) (v : CborVal) : Result SupplyRecord := do
  let [m, b, c] ← record ["totalMinted", "totalBurned", "circulating"] v | throw invalid
  return ⟨resourceId, (← amount m).val, (← amount b).val, (← amount c).val⟩

end Read

/-- Strict decoding of a whole value: any fault is `codec:invalid_cbor`. -/
def decodeAs {α : Type} (read : CborVal → Result α) (b : ByteArray) : Result α :=
  match decodeLedgerCbor b with
  | .ok v => read v
  | .error _ => .error Read.invalid
/-- The same for what has a size limit of its own: a deal, a statement, an import. -/
def decodePart {α : Type} (read : CborVal → Result α) (b : ByteArray) : Result α :=
  if b.size > maxPartBytes then .error Read.invalid else decodeAs read b

end ChronologLedger

import ChronologLedger.Cbor
import ChronologLedger.Strike

/-!
# Spec 03 and Spec 11 §2's canonical types and encodings

Assets, gives, accounts that are asked, signed statements, `Deal`, `Own`, `BookTx`, and `Entry`, as
`crates/book/src/types.rs`, `gives.rs`, `ask.rs`, and `crates/rules/src/types.rs` define them.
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

/-! ## Gives and wants (Spec 03 §2.1)

The laws of `Strike.lean` speak of numbers. A principal is its bytes as a number, and so is an asset. -/

def placeOf (p : PrincipalId) : Strike.Place := fromBigEndian p
def principalOf (p : Strike.Place) : PrincipalId := bigEndian 32 p
def assetOf (r : ResourceId) : Strike.Asset := fromBigEndian r
def resourceOf (a : Strike.Asset) : ResourceId := bigEndian 32 a

/-- What a supply is of: an asset that is counted, or one unit of a collection. -/
structure SupplyOf where
  resourceId : ResourceId
  unit : Option Digest32
  deriving DecidableEq
/-- What of it lies in accounts. -/
def SupplyOf.what (of_ : SupplyOf) : ResourceId := match of_.unit with
  | none => of_.resourceId
  | some u => unitId of_.resourceId u
def SupplyOf.encode (of_ : SupplyOf) : CborVal := fields [("kind", .text "supply"), ("resourceId", .bytes of_.resourceId), ("unit", nullable .bytes of_.unit)]

/-- Where a deal gives from: an account in one asset, or what there isn't yet of an asset, or of one unit of a
    collection. A give from that makes it. -/
inductive Source where
  | account (k : AccountKey)
  | supply (of_ : SupplyOf)
  deriving DecidableEq
def Source.encode : Source → CborVal
  | .account k => fields [("kind", .text "account"), ("owner", .bytes k.1), ("resourceId", .bytes k.2)]
  | .supply x => x.encode
def Source.supply? : Source → Option SupplyOf
  | .supply x => some x
  | _ => none

/-- Where a give goes: to an account, or back to the supply, which destroys it. -/
inductive To where
  | account (p : PrincipalId)
  | supply (of_ : SupplyOf)
  deriving DecidableEq
def To.encode : To → CborVal
  | .account p => fields [("kind", .text "account"), ("owner", .bytes p)]
  | .supply x => x.encode
def To.supply? : To → Option SupplyOf
  | .supply x => some x
  | _ => none

/-- So much of the `from_`th of those that the deal gives from goes to `to_`. -/
structure Give where
  to_ : To
  from_ : Nat
  /-- Whether it is theirs already, such as what comes back to them: it arrives like any other money, and pays for nothing that is asked for them. -/
  owed : Bool
  amount : U256
  deriving DecidableEq
def Give.encode (g : Give) : CborVal := fields [("to", g.to_.encode), ("from", .uint g.from_), ("owed", .bool g.owed), ("amount", amountBytes g.amount.val)]
/-- What somebody has to get from others in all. -/
structure Want where
  of_ : ResourceId
  to_ : PrincipalId
  amount : U256
  deriving DecidableEq
def Want.encode (w : Want) : CborVal := fields [("of", .bytes w.of_), ("to", .bytes w.to_), ("amount", amountBytes w.amount.val)]

/-! ## Accounts that are asked (Spec 04, Spec 03 §2.1) -/

/-- A row of another thing's state (contracts read and write their own state directly). -/
structure StateKey where
  at_ : PrincipalId
  key : ByteArray
  deriving DecidableEq
def StateKey.encode (k : StateKey) : CborVal := fields [("at", .bytes k.at_), ("key", .bytes k.key)]
/-- An account that the answer may pay in this asset: somebody's, or the thing's own. -/
structure Pays where
  of_ : ResourceId
  to_ : PrincipalId
  deriving DecidableEq
def Pays.encode (p : Pays) : CborVal := fields [("of", .bytes p.of_), ("to", .bytes p.to_)]
/-- Per-asset spend ceiling for an ask (Spec 18 §6). -/
structure GivesCap where
  of_ : ResourceId
  max : U256
  deriving DecidableEq
def GivesCap.encode (c : GivesCap) : CborVal := fields [("of", .bytes c.of_), ("max", amountBytes c.max.val)]
/-- What begins an account where it is asked: with the program of the ask, all that its id is the hash of. -/
structure Begins where
  salt : Digest32
  input : ByteArray
  deriving DecidableEq
def Begins.encode (b : Begins) : CborVal := fields [("salt", .bytes b.salt), ("input", .bytes b.input)]
/-- A contract is an account with a program. -/
structure Ask where
  at_ : PrincipalId
  /-- It begins here. Then `at_` is `accountId program salt input`. -/
  first : Option Begins := none
  /-- The program that its asker has agreed to (enforced by Chronolog's runner). -/
  program : Digest32
  /-- What is wanted of it, in its program's own words. None only where it begins and that is all. -/
  input : Option ByteArray
  /-- The most work its program may take. The entry counts all of it, used or not. -/
  fuel : Nat
  /-- Hash of the private blob in `brings` handed only to this contract. -/
  brings : Option Digest32 := none
  /-- Cross-thing rows of state read by the book and shown to this contract. -/
  reads : List StateKey := []
  pays : List Pays := []
  /-- Optional per-asset spend ceiling (Spec 18 §6). -/
  maxGives : Option (List GivesCap) := none
  /-- Optional signer scope (Spec 18 §6): when present, only these signers are shown in `Mine.signers`. -/
  forSigners : Option (List PrincipalId) := none
  deriving DecidableEq
def Ask.encode (a : Ask) : CborVal := fields [("at", .bytes a.at_), ("first", nullable Begins.encode a.first), ("program", .bytes a.program),
  ("input", nullable .bytes a.input), ("fuel", .uint a.fuel), ("brings", nullable .bytes a.brings),
  ("reads", .array (a.reads.map (·.encode))), ("pays", .array (a.pays.map (·.encode))),
  ("maxGives", nullable (fun cs => .array (cs.map (·.encode))) a.maxGives),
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
/-! ## The entry in layers (Spec 03 §2.1) -/

/-- The rules' own part of an entry: what is frozen or let go, and what it says about the rules themselves. -/
structure Own where
  /-- It announces the money book that the rules name, which stands from `bookFrom` of their config on (Spec 05 §5). -/
  book : Bool := false
  freezes : List Freeze := []
  /-- Good under these rules of the ledger alone. None: also under later ones (Spec 12 §6). -/
  rules : Option Digest32 := none
  deriving DecidableEq

/-- How many rows it makes the rules look at. -/
def Own.lookedUp (o : Own) : Nat := o.freezes.length + if o.book then 1 else 0

def Own.encode (o : Own) : CborVal := fields [
  ("book", .bool o.book),
  ("rules", nullable .bytes o.rules),
  ("freezes", .array (o.freezes.map (·.encode)))]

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
  /-- Where `gives` give from, each once. In the bytes it is called `from`. -/
  sources : List Source := []
  /-- All carried out or none. -/
  gives : List Give := []
  wants : List Want := []
  /-- What accounts are asked in it. -/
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
  ("from", .array (d.sources.map (·.encode))), ("gives", .array (d.gives.map (·.encode))), ("wants", .array (d.wants.map (·.encode))),
  ("once", d.once.encode), ("signers", byteStrings d.signers), ("asks", .array (d.asks.map (·.encode))),
  ("statements", byteStrings d.statements), ("definitions", .array (d.definitions.map (·.encode))), ("shows", .uint d.shows)]

/-- `Deal` without `signers`, `statements`, and `shows` (Spec 03 §2.1 `DealPlan`). -/
def encodeDealPlan (d : Deal) := fields [
  ("logId", .bytes d.logId), ("domainId", .text d.domainId),
  ("validFromMs", nullable .uint d.validFromMs), ("validUntilMs", nullable .uint d.validUntilMs),
  ("from", .array (d.sources.map (·.encode))), ("gives", .array (d.gives.map (·.encode))), ("wants", .array (d.wants.map (·.encode))),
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

def supplyOf (v : CborVal) : Result SupplyOf := do
  let [_, r, u] ← record ["kind", "resourceId", "unit"] v | throw invalid
  return ⟨← digest r, ← opt digest u⟩
def source (v : CborVal) : Result Source := do
  match ← kind v with
  | "account" =>
    let [_, o, r] ← record ["kind", "owner", "resourceId"] v | throw invalid
    return .account (← digest o, ← digest r)
  | "supply" => return .supply (← supplyOf v)
  | _ => throw invalid
def to (v : CborVal) : Result To := do
  match ← kind v with
  | "account" =>
    let [_, p] ← record ["kind", "owner"] v | throw invalid
    return .account (← digest p)
  | "supply" => return .supply (← supplyOf v)
  | _ => throw invalid
def give (v : CborVal) : Result Give := do
  let [t, f, o, n] ← record ["to", "from", "owed", "amount"] v | throw invalid
  return ⟨← to t, ← u32 f, ← flag o, ← amount n⟩
def want (v : CborVal) : Result Want := do
  let [o, t, n] ← record ["of", "to", "amount"] v | throw invalid
  return ⟨← digest o, ← digest t, ← amount n⟩

def stateKey (v : CborVal) : Result StateKey := do
  let [a, k] ← record ["at", "key"] v | throw invalid
  return ⟨← digest a, ← bytes k⟩
def pays (v : CborVal) : Result Pays := do
  let [o, t] ← record ["of", "to"] v | throw invalid
  return ⟨← digest o, ← digest t⟩
def givesCap (v : CborVal) : Result GivesCap := do
  let [o, m] ← record ["of", "max"] v | throw invalid
  return ⟨← digest o, ← amount m⟩
def begins (v : CborVal) : Result Begins := do
  let [s, i] ← record ["salt", "input"] v | throw invalid
  return ⟨← digest s, ← bytes i⟩
def ask (v : CborVal) : Result Ask := do
  let [a, b, p, i, u, br, rs, ps, mg, fs] ← record ["at", "first", "program", "input", "fuel", "brings", "reads", "pays", "maxGives", "forSigners"] v | throw invalid
  return {
    at_ := ← digest a, first := ← opt begins b, program := ← digest p, input := ← opt bytes i, fuel := ← u32 u, brings := ← opt digest br,
    reads := ← list stateKey rs, pays := ← list pays ps,
    maxGives := ← opt (list givesCap) mg, forSigners := ← opt (list digest) fs }
def freeze (v : CborVal) : Result Freeze := do
  let [o, r, u, f, why] ← record ["owner", "resourceId", "unit", "freeze", "reason"] v | throw invalid
  return ⟨← digest o, ⟨← digest r, ← opt digest u⟩, ← flag f, ← digest why⟩
def own (v : CborVal) : Result Own := do
  let [b, only, fs] ← record ["book", "rules", "freezes"] v | throw invalid
  return { book := ← flag b, rules := ← opt digest only, freezes := ← list freeze fs }
def deal (v : CborVal) : Result Deal := do
  let [rs, sh, ts, ws, as_, l, dom, o, sig, sts, defs, a, z] ← record ["from", "shows", "gives", "wants", "asks", "logId", "domainId",
    "once", "signers", "statements", "definitions", "validFromMs", "validUntilMs"] v | throw invalid
  return {
    sources := ← list source rs, gives := ← list give ts, wants := ← list want ws, asks := ← list ask as_,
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

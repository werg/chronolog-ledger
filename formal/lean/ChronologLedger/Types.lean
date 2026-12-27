import ChronologLedger.Cbor
import ChronologLedger.Rows

/-!
# Spec 03's types and their canonical encodings

Assets, rows, things that are asked, signed statements and the intent a transition's signers sign, as `crates/book/src/types.rs`,
`rows.rs` and `ask.rs` define them.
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
  deriving DecidableEq
def RowTake.encode (t : RowTake) : CborVal := fields [("row", .uint t.row), ("amount", amountBytes t.amount.val), ("by", .bytes t.by_),
  ("to", t.to_.encode), ("laid", nullable Laying.encode t.laid)]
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

/-! ## Things that are asked (Spec 04) -/

/-- A row of a thing's state, that of another thing or its own. -/
structure StateKey where
  at_ : Option PrincipalId
  key : ByteArray
  deriving DecidableEq
def StateKey.encode (k : StateKey) : CborVal := fields [("at", nullable .bytes k.at_), ("key", .bytes k.key)]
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
/-- `program`: what the thing has, which was convicted. `rest`: the hash of the laws without their way out. -/
structure Instead where
  program : Digest32
  rest : Digest32
  deriving DecidableEq
def Instead.encode (i : Instead) : CborVal := fields [("program", .bytes i.program), ("rest", .bytes i.rest)]
structure Ask where
  /-- None: a new one begins here. -/
  thing : Option PrincipalId
  /-- The program that its asker has agreed to. -/
  program : Digest32
  /-- Optional law bundle hash governing this thing; requires `admitted/<hash(laws, program)>` (Spec 17 §5). -/
  laws : Option Digest32 := none
  /-- The laws that it may go over to here, if its answer says so and its program was let in under them (Spec 17 §8). -/
  nextLaws : Option Digest32 := none
  /-- The thing's own program was convicted, and the way out that its laws name (`program`) answers for it, in this ask alone (Spec 17 §6). -/
  instead : Option Instead := none
  /-- What is wanted of it, in its program's own words. -/
  input : ByteArray
  /-- The most work its program may take. The entry counts all of it, used or not. -/
  fuel : Nat
  /-- The rows of state that it is shown, and of which it may write its own. -/
  reads : List StateKey := []
  pays : List Pays := []
  /-- How many rows its answer may lay. -/
  lays : Nat := 0
  /-- Optional per-asset spend ceiling (Spec 18 §6). -/
  maxGives : Option (List GivesCap) := none
  /-- Optional signer scope (Spec 18 §6): when present, only these signers are shown in `Question.signers` to this ask. -/
  forSigners : Option (List PrincipalId) := none
  deriving DecidableEq
/-- The laws that it is asked under, and those that it may go over to. -/
def Ask.named (a : Ask) : List Digest32 := a.laws.toList ++ a.nextLaws.toList
/-- The program that the thing has, whichever answers. -/
def Ask.own (a : Ask) : Digest32 := match a.instead with | none => a.program | some i => i.program
def Ask.encode (a : Ask) : CborVal := fields [("thing", nullable .bytes a.thing), ("program", .bytes a.program),
  ("laws", nullable .bytes a.laws), ("nextLaws", nullable .bytes a.nextLaws), ("instead", nullable Instead.encode a.instead), ("input", .bytes a.input),
  ("fuel", .uint a.fuel), ("reads", .array (a.reads.map (·.encode))), ("pays", .array (a.pays.map (·.encode))),
  ("lays", .uint a.lays), ("maxGives", nullable (fun cs => .array (cs.map (·.encode))) a.maxGives),
  ("forSigners", nullable byteStrings a.forSigners)]

/-! ## Law-governed program admission (Spec 17 §5–§6) -/

/-- Enrolled proof checkers and liar bound `L`. -/
structure AdmissionPolicy where
  liars : Nat
  checkers : List PrincipalId
  deriving DecidableEq
def AdmissionPolicy.encode (p : AdmissionPolicy) : CborVal := fields [("liars", .uint p.liars), ("checkers", byteStrings p.checkers)]

/-- One checker's revealed proof-check claim for `AdmissionAct.letIn`. -/
structure CheckerClaim where
  checker : PrincipalId
  marks : Digest32
  statement : Digest32
  deriving DecidableEq
def CheckerClaim.encode (c : CheckerClaim) : CborVal := fields [("checker", .bytes c.checker), ("marks", .bytes c.marks), ("statement", .bytes c.statement)]

/-- On-log law-admission action targeting `admitted/<hash(laws, module)>`. -/
inductive AdmissionAct where
  | commit (laws module : Digest32) (checker : PrincipalId) (commitment : Digest32)
  | letIn (laws module proof : Digest32) (claims : List CheckerClaim)
  | convict (laws module : Digest32) (refuters : List PrincipalId) (statement : Digest32)
  deriving DecidableEq
def AdmissionAct.target : AdmissionAct → Digest32
  | .commit laws module _ _ | .letIn laws module _ _ | .convict laws module _ _ => admittedId laws module
def AdmissionAct.encode : AdmissionAct → CborVal
  | .commit laws module checker commitment => fields [("kind", .text "commit"), ("laws", .bytes laws), ("module", .bytes module), ("checker", .bytes checker), ("commitment", .bytes commitment)]
  | .letIn laws module proof claims => fields [("kind", .text "admit"), ("laws", .bytes laws), ("module", .bytes module), ("proof", .bytes proof), ("claims", .array (claims.map (·.encode)))]
  | .convict laws module refuters statement => fields [("kind", .text "convict"), ("laws", .bytes laws), ("module", .bytes module), ("refuters", byteStrings refuters), ("statement", .bytes statement)]

structure AdmitClaimPayload where
  laws : Digest32
  module : Digest32
  proof : Digest32
  marks : Digest32
  passed : Bool
  deriving DecidableEq

structure AdmitRefutePayload where
  laws : Digest32
  module : Digest32
  proof : Digest32
  reason : String
  deriving DecidableEq

structure Conviction where
  atMs : Nat
  guilty : List PrincipalId
  refuters : List PrincipalId
  reason : String
  deriving DecidableEq
def Conviction.encode (c : Conviction) : CborVal :=
  fields [("atMs", .uint c.atMs), ("guilty", byteStrings c.guilty), ("refuters", byteStrings c.refuters), ("reason", .text c.reason)]

structure AdmittedRecord where
  laws : Digest32
  module : Digest32
  proof : Digest32
  claims : List PrincipalId
  marks : List Digest32
  admittedAtMs : Nat
  convicted : Option Conviction
  deriving DecidableEq
def AdmittedRecord.encode (r : AdmittedRecord) : CborVal :=
  fields [("laws", .bytes r.laws), ("module", .bytes r.module), ("proof", .bytes r.proof),
    ("claims", byteStrings r.claims), ("marks", byteStrings r.marks),
    ("admittedAtMs", .uint r.admittedAtMs), ("convicted", nullable Conviction.encode r.convicted)]

def admitClaimType : Digest32 := statementType "chronolog-ledger/admit-claim/v1"
def admitRefuteType : Digest32 := statementType "chronolog-ledger/admit-refute/v1"
def admitCommitKey (checker : PrincipalId) : ByteArray := ByteArray.empty.push 1 ++ checker

/-! ## Freezing (Spec 13 §6) -/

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

/-! ## The intent -/

structure IntentBody where
  logId : Digest32
  domainId : String
  /-- Good under these rules of the ledger alone. None: also under later ones (Spec 12 §6). -/
  rules : Option Digest32 := none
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
  freezes : List Freeze := []
  /-- Whose the laid rows are that it takes from, where what lies there can be frozen. -/
  holders : List AccountKey := []
  /-- The things whose word it needs. -/
  asks : List Ask := []
  /-- The statements it relies on, by their digests. -/
  statements : List Digest32 := []
  /-- Programs this transition adds to the ledger's. -/
  programs : List ByteArray := []
  /-- On-log law-governed program admission commits, reveals, and convictions (Spec 17 §5-6). -/
  admissions : List AdmissionAct := []
  definitions : List ResourceDescriptor := []
  /-- How many bytes of other logs it shows at most. It names them itself, so that whoever orders it and whoever judges it count the same. -/
  shows : Nat := 0
  deriving DecidableEq

def encodeIntentBody (b : IntentBody) := fields [
  ("logId", .bytes b.logId), ("domainId", .text b.domainId), ("rules", nullable .bytes b.rules),
  ("validFromMs", nullable .uint b.validFromMs), ("validUntilMs", nullable .uint b.validUntilMs),
  ("rows", .array (b.sources.map (·.encode))), ("takes", .array (b.takes.map (·.encode))), ("wants", .array (b.wants.map (·.encode))),
  ("freezes", .array (b.freezes.map (·.encode))), ("holders", .array (b.holders.map encodeHolder)),
  ("once", b.once.encode), ("signers", byteStrings b.signers), ("asks", .array (b.asks.map (·.encode))),
  ("statements", byteStrings b.statements), ("programs", byteStrings b.programs),
  ("admissions", .array (b.admissions.map (·.encode))),
  ("definitions", .array (b.definitions.map (·.encode))), ("shows", .uint b.shows)]

/-- `signatures` has one place for each of the body's `signers`: none for whoever signed the entry, since that signature covers the body too. -/
structure TransitionIntent where
  body : IntentBody
  signatures : List (Option ByteArray)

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

def txId (b : IntentBody) := prefixedCbor "chronolog-ledger/tx/v2" (encodeIntentBody b)
/-- The transition without who signs it and what statements it relies on, for someone to agree to
    in a statement. All of `once` is in it, so what they agreed to happens at most once. -/
def planId (b : IntentBody) := prefixedCbor "chronolog-ledger/plan/v1" (encodeIntentBody { b with signers := [], statements := [], shows := 0 })
/-- Neither the signers nor the statements of a transition change its plan. -/
theorem planId_unsigned (b : IntentBody) (signers : List PrincipalId) (digests : List Digest32) (shows : Nat) :
    planId { b with signers, statements := digests, shows } = planId b := rfl
def statementDigest (s : StatementCore) := prefixedCbor "chronolog-ledger/statement/v1" (encodeStatementCore s)
/-- The type of the statements nobody signs: what the ledger found itself. -/
def findingType : Digest32 := sha256 "chronolog-ledger/finding/v1".toUTF8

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
/-- Where a ledger stands: the name of a topic in Chronolog's tree, or `/` for the root of its log. At most 86 characters, so that
`admitted/` and 64 of hex fit after it: a log makes no longer topic than 160. -/
def isDomainId (s : String) : Bool :=
  let part (p : List Char) := !p.isEmpty && p.length ≤ 64 && p != ['.'] && p != ['.', '.'] && p.all fun c => c.isAlphanum || c ∈ ['.', '_', '-']
  s == "/" || s.length ≤ 86 && (s.toList.splitOn '/').all part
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
  let [r, n, b, t, l] ← record ["row", "amount", "by", "to", "laid"] v | throw invalid
  return ⟨← u32 r, ← amount n, ← digest b, ← goes t, ← opt laying l⟩
def rowWant (v : CborVal) : Result RowWant := do
  let [t, o, n, f] ← record ["to", "of", "amount", "form"] v | throw invalid
  return ⟨← digest t, ← digest o, ← amount n, ← opt terms f⟩

def stateKey (v : CborVal) : Result StateKey := do
  let [a, k] ← record ["at", "key"] v | throw invalid
  return ⟨← opt digest a, ← bytes k⟩
def pays (v : CborVal) : Result Pays := do
  let [o, t] ← record ["of", "to"] v | throw invalid
  return ⟨← digest o, ← opt digest t⟩
def givesCap (v : CborVal) : Result GivesCap := do
  let [o, m] ← record ["of", "max"] v | throw invalid
  return ⟨← digest o, ← amount m⟩
def instead (v : CborVal) : Result Instead := do
  let [p, r] ← record ["program", "rest"] v | throw invalid
  return ⟨← digest p, ← digest r⟩
def ask (v : CborVal) : Result Ask := do
  let [t, p, lw, nl, n, i, u, rs, ps, l, mg, fs] ← record ["thing", "program", "laws", "nextLaws", "instead", "input", "fuel", "reads", "pays", "lays", "maxGives", "forSigners"] v | throw invalid
  return {
    thing := ← opt digest t, program := ← digest p, laws := ← opt digest lw, nextLaws := ← opt digest nl, instead := ← opt instead n, input := ← bytes i, fuel := ← u32 u, reads := ← list stateKey rs,
    pays := ← list pays ps, lays := ← u32 l, maxGives := ← opt (list givesCap) mg, forSigners := ← opt (list digest) fs }
def checkerClaim (v : CborVal) : Result CheckerClaim := do
  let [c, m, s] ← record ["checker", "marks", "statement"] v | throw invalid
  return ⟨← digest c, ← digest m, ← digest s⟩
def admissionAct (v : CborVal) : Result AdmissionAct := do
  match ← kind v with
  | "commit" =>
    let [_, l, m, c, cm] ← record ["kind", "laws", "module", "checker", "commitment"] v | throw invalid
    return .commit (← digest l) (← digest m) (← digest c) (← digest cm)
  | "admit" =>
    let [_, l, m, p, cs] ← record ["kind", "laws", "module", "proof", "claims"] v | throw invalid
    return .letIn (← digest l) (← digest m) (← digest p) (← list checkerClaim cs)
  | "convict" =>
    let [_, l, m, rs, s] ← record ["kind", "laws", "module", "refuters", "statement"] v | throw invalid
    return .convict (← digest l) (← digest m) (← list digest rs) (← digest s)
  | _ => throw invalid
def admissionPolicy (v : CborVal) : Result AdmissionPolicy := do
  let [l, cs] ← record ["liars", "checkers"] v | throw invalid
  return ⟨← u32 l, ← list digest cs⟩
def admitClaimPayload (v : CborVal) : Result AdmitClaimPayload := do
  let [l, m, p, mk, ok] ← record ["laws", "module", "proof", "marks", "passed"] v | throw invalid
  return ⟨← digest l, ← digest m, ← digest p, ← digest mk, ← flag ok⟩
def admitRefutePayload (v : CborVal) : Result AdmitRefutePayload := do
  let [l, m, p, r] ← record ["laws", "module", "proof", "reason"] v | throw invalid
  return ⟨← digest l, ← digest m, ← digest p, ← text r⟩
def conviction (v : CborVal) : Result Conviction := do
  let [at_, g, r, why] ← record ["atMs", "guilty", "refuters", "reason"] v | throw invalid
  return ⟨← u64 at_, ← list digest g, ← list digest r, ← text why⟩
def admittedRecord (v : CborVal) : Result AdmittedRecord := do
  let [l, m, p, cs, ms, at_, conv] ← record ["laws", "module", "proof", "claims", "marks", "admittedAtMs", "convicted"] v | throw invalid
  return ⟨← digest l, ← digest m, ← digest p, ← list digest cs, ← list digest ms, ← u64 at_, ← opt conviction conv⟩
def freeze (v : CborVal) : Result Freeze := do
  let [o, r, u, f, why] ← record ["owner", "resourceId", "unit", "freeze", "reason"] v | throw invalid
  return ⟨← digest o, ⟨← digest r, ← opt digest u⟩, ← flag f, ← digest why⟩
def holder (v : CborVal) : Result AccountKey := do
  let [o, r] ← record ["owner", "resourceId"] v | throw invalid
  return (← digest o, ← digest r)
def intentBody (v : CborVal) : Result IntentBody := do
  let [rs, sh, ts, ws, fs, hs, as_, l, dom, only, o, sig, sts, progs, adms, defs, a, z] ← record ["rows", "shows", "takes", "wants", "freezes", "holders", "asks", "logId", "domainId", "rules",
    "once", "signers", "statements", "programs", "admissions", "definitions", "validFromMs", "validUntilMs"] v | throw invalid
  return {
    sources := ← list rowSource rs, takes := ← list rowTake ts, wants := ← list rowWant ws, freezes := ← list freeze fs, holders := ← list holder hs, asks := ← list ask as_,
    logId := ← digest l, domainId := ← domainId dom, rules := ← opt digest only, validFromMs := ← opt u64 a, validUntilMs := ← opt u64 z, once := ← once o,
    signers := ← list digest sig, statements := ← list digest sts, programs := ← list bytes progs,
    admissions := ← list admissionAct adms, definitions := ← list descriptor defs, shows := ← u32 sh }

def signature (v : CborVal) : Result ByteArray := do
  let b ← bytes v
  if b.size == 3309 then return b else throw invalid

def statement (v : CborVal) : Result SignedStatement := do
  let [c, sigs] ← record ["core", "signatures"] v | throw invalid
  let [l, dom, ty, who, pay] ← record ["logId", "domainId", "typeId", "signers", "payload"] c | throw invalid
  return ⟨⟨← digest l, ← domainId dom, ← digest ty, ← list digest who, ← canonical pay⟩, ← list signature sigs⟩

/-- A transition as a fact carries it. -/
def transitionIntent (v : CborVal) : Result TransitionIntent := do
  let [b, sigs] ← record ["body", "signatures"] v | throw invalid
  return ⟨← intentBody b, ← list (opt signature) sigs⟩

def supply (resourceId : ResourceId) (v : CborVal) : Result SupplyRecord := do
  let [m, b, c] ← record ["totalMinted", "totalBurned", "circulating"] v | throw invalid
  return ⟨resourceId, (← amount m).val, (← amount b).val, (← amount c).val⟩

end Read

/-- Strict decoding of a whole value: any fault is `codec:invalid_cbor`. -/
def decodeAs {α : Type} (read : CborVal → Result α) (b : ByteArray) : Result α :=
  match decodeLedgerCbor b with
  | .ok v => read v
  | .error _ => .error Read.invalid
/-- The same for what has a size limit of its own: a transition, a statement, an import. -/
def decodePart {α : Type} (read : CborVal → Result α) (b : ByteArray) : Result α :=
  if b.size > maxPartBytes then .error Read.invalid else decodeAs read b

end ChronologLedger

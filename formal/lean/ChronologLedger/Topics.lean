import ChronologLedger.Rules

/-!
# The topics of a ledger, and what a transaction does to each (Spec 14 §2 and §3)

Every row lies in exactly one topic. Which topics a transaction uses, and how, follows from its signed bytes alone:
`topicsOf` sees no state. Whatever needs a topic that is not among them is refused.
-/

namespace ChronologLedger

/-- `account` is of a person or a contract, by the principal that is paid. -/
inductive Topic where
  | account (id : PrincipalId)
  | asset (id : ResourceId)
  /-- An object that can never change. -/
  | object (id : ObjectId)
  | program (ref : Digest32)
  /-- So much of something that belongs to somebody, and under which terms it may leave them. -/
  | row (id : Digest32)
  | supply (id : ResourceId)
  deriving DecidableEq

def Topic.name : Topic → String
  | .account id => "account/" ++ lowerHex id
  | .asset id => "asset/" ++ lowerHex id
  | .object id => "object/" ++ lowerHex id
  | .program id => "program/" ++ lowerHex id
  | .row id => "row/" ++ lowerHex id
  | .supply id => "supply/" ++ lowerHex id

/-- Where an object lies. -/
def HeldRef.topic (r : HeldRef) : Topic := match r.holder with
  | some p => .account p
  | none => .object r.objectId

inductive How where
  /-- The outcome may depend on what is there. -/
  | read
  /-- What is there afterwards is new. -/
  | write
  /-- Something enters, and nothing depends on what was there. -/
  | add
  deriving DecidableEq

/-- What two uses of one topic come to: whatever is not the same is a write. -/
def How.with (a b : How) : How := if a = b then a else .write

abbrev Uses := List (Topic × How)

def Uses.use (all : Uses) (x : Topic × How) : Uses :=
  match all.find? (·.1 = x.1) with
  | none => all ++ [x]
  | some _ => all.map fun y => if y.1 = x.1 then (y.1, y.2.with x.2) else y
def Uses.how (all : Uses) (t : Topic) : Option How := (all.find? (·.1 = t)).map (·.2)
/-- Whether what is there may be looked at. -/
def Uses.sees (all : Uses) (t : Topic) : Bool := all.how t = some .read || all.how t = some .write

/-- A program's name: the hash of its bytes as Chronolog stores them. -/
def programName (raw : ByteArray) : Digest32 := match storedHash raw with
  | .ok id => id
  | .error _ => ByteArray.empty

/-- The object that output `j` of transaction `tx` makes, by its place; none if it is to be the next version of an input
    that is not there. -/
def IntentBody.outputObject (b : IntentBody) (tx : Digest32) (j : Nat) (o : ProposedObject) : Option ObjectId :=
  match o.identity with
  | .fresh => some (freshObjectId tx j)
  | .successor i => b.consumedInputs[i]?.map (·.objectId)

/-- What output `j` does: it enters the topic of whoever has it afterwards, unless it stays where its last version lay.
    A new capability has its record with its giver: a root one is new there, one that is passed on depends on those
    before it. -/
def outputUses (b : IntentBody) (tx : Digest32) (x : ProposedObject × Nat) : Uses :=
  match b.outputObject tx x.2 x.1 with
  | none => []
  | some id =>
    let to := (HeldRef.mk ⟨id, 0⟩ (x.1.ownership.holder id)).topic
    let stays : Bool := match x.1.identity with
      | .successor i => decide (b.consumedInputs[i]?.map (·.topic) = some to)
      | _ => false
    (if stays then [] else [(to, .add)]) ++
    match x.1.identity, x.1.capability with
    | .fresh, some c => [(.account c.giver, if c.lineage = [] then .add else .write)]
    | _, _ => []

/-- The programs it names: of its own definitions and outputs, and those whose word it needs for what is there already. -/
def IntentBody.namedPrograms (b : IntentBody) : List Digest32 :=
  b.definitions.filterMap (·.program) ++ b.proposedOutputs.filterMap (·.ownership.program?) ++ b.guards

/-- The id of the row that take `i` of a transaction lays. -/
def rowId (tx : Digest32) (i : Nat) : Digest32 := prefixedHash "chronolog-ledger/row/v1" (tx ++ uint32be i)
/-- Where a row lies. What there isn't yet lies nowhere: only the supply says how much it is. -/
def RowSource.topic : RowSource → Option Topic
  | .balance k => some (.account k.1)
  | .row id => some (.row id)
  | .supply _ => none
/-- Where a take arrives: with somebody, or as a row of its own if there are terms to it. -/
def IntentBody.lands (b : IntentBody) (tx : Digest32) (t : RowTake × Nat) : Option Topic :=
  if t.1.laid.isSome then some (.row (rowId tx t.2)) else match t.1.to_ with
    | .one p => some (.account p)
    | .output i => (b.proposedOutputs[i]?.bind (b.outputObject tx i)).map fun id => .account (objectPrincipal id)
    | .supply _ => none
/-- What a transaction makes or destroys some of. -/
def IntentBody.supplies (b : IntentBody) : List SupplyOf :=
  b.sources.filterMap (fun | .supply x => some x | _ => none) ++ b.takes.filterMap fun t => match t.to_ with | .supply x => some x | _ => none

/-- The topics of a transaction and what it does to each, from its bytes alone. `looks`: the objects of this ledger that
    steps of another rest on which it shows, and which only this ledger can look up. -/
def topicsOf (b : IntentBody) (tx : Digest32) (looks : List HeldRef) : Uses :=
  let brought := b.programs.map programName
  let account (p : PrincipalId) := (Topic.account p, How.write)
  let all : Uses :=
    [account b.once.at_] ++
    b.consumedInputs.map (·.topic, .write) ++
    b.readOnlyRefs.filterMap (fun | .object r => some (r.topic, .read) | _ => none) ++
    looks.map (·.topic, .read) ++
    b.sources.filterMap (·.topic.map (·, .write)) ++
    b.takes.zipIdx.filterMap (fun t => (b.lands tx t).map (·, .add)) ++
    b.supplies.flatMap (fun x => [(.asset x.resourceId, .read), (.supply x.resourceId, .write)]) ++
    brought.map (.program ·, .add) ++
    -- What it brings itself need not be read
    (b.namedPrograms.filter (· ∉ brought)).map (.program ·, .read) ++
    b.definitions.flatMap (fun d => let id := d.resourceId; [(.asset id, .write), (.supply id, .write)]) ++
    b.proposedOutputs.zipIdx.flatMap (outputUses b tx) ++
    b.capabilityUses.map (account ·.capRef.giver) ++
    b.revocations.map (account ·.giver)
  all.foldl Uses.use []

/-- The kinds of rows in a topic, each under a first byte of its own. -/
inductive Slot where
  | balances | definitions | grants | intentions | marks | marksEven | marksOdd | objects | programs | rows | supply
  deriving DecidableEq
def Slot.tag : Slot → UInt8
  -- 3 is that of the devices of people
  | .balances => 1 | .definitions => 2 | .grants => 4 | .intentions => 5 | .marks => 6 | .marksEven => 7 | .marksOdd => 8
  | .objects => 9 | .programs => 10 | .rows => 11 | .supply => 12
/-- Where a row is in its topic. -/
def Slot.key (t : Slot) (key : ByteArray) : ByteArray := ByteArray.empty.push t.tag ++ key

/-! ## What can happen once -/

/-- Something that can happen once in a topic, and has. -/
inductive Mark where
  /-- An intention was carried out in the name of this account. -/
  | once (id : Digest32)
  /-- This version of an object was used up, which lay here. -/
  | used (r : ObjectRef)
  /-- Something of another ledger was used here: by an object, its account, or an asset. -/
  | imported (actor id : Digest32)
  /-- This unit of the collection was made. It can be destroyed, and is never made again. -/
  | unit (u : Digest32)
  deriving DecidableEq

/-- The first byte says what of the four it is, since people choose the ids of what they carry out. -/
def Mark.key : Mark → ByteArray
  | .once id => ⟨#[0]⟩ ++ id
  | .used r => ⟨#[1]⟩ ++ r.objectId ++ bigEndian 8 r.version
  | .imported actor id => ⟨#[2]⟩ ++ actor ++ id
  | .unit u => ⟨#[3]⟩ ++ u

/-- By which transaction. `said`: the hash of the object that was used up, so that what it said can still be told
    (`Disputes.lean`). -/
structure Marked where
  txId : Digest32
  said : Option Digest32 := none
  deriving DecidableEq
def Marked.encode (m : Marked) : CborVal := fields [("txId", .bytes m.txId), ("said", nullable .bytes m.said)]

/-- How long marks lie together, in minutes: 32 days. Nothing can be tried for longer. -/
def oncePeriod : Nat := 32 * 24 * 60

/-- The half of the timed marks where this one lies, whether that of the odd periods, and its period, if the mark goes some
    time. -/
def Mark.half : Mark → Option (Bool × Nat)
  | .once id => (untilMinute id).map fun n => (n / oncePeriod % 2 = 1, n / oncePeriod)
  | _ => none

/-- Marks that go together, once the next period but one begins. -/
structure TimedMarks where
  period : Nat
  done : List (Mark × Marked)

end ChronologLedger

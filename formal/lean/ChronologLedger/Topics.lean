import ChronologLedger.Rules
import ChronologLedger.StateTreeLayout

/-!
# The topics of a ledger, and what a transaction does to each (Spec 14 §2 and §3)

Every row lies in exactly one topic. Which topics a transaction uses, and how, follows from its signed bytes alone:
`topicsOf` sees no state.
-/

namespace ChronologLedger

/-- `account` is of a person or a thing, by the principal that is paid. -/
inductive Topic where
  | account (id : PrincipalId)
  | admitted (id : Digest32)
  | asset (id : ResourceId)
  /-- Whether somebody is frozen in an asset (`frozenId`). -/
  | frozen (id : Digest32)
  | program (ref : Digest32)
  /-- So much of something that belongs to somebody, and under which terms it may leave them. -/
  | row (id : Digest32)
  | supply (id : ResourceId)
  deriving DecidableEq

def Topic.name : Topic → String
  | .account id => "account/" ++ lowerHex id
  | .admitted id => "admitted/" ++ lowerHex id
  | .asset id => "asset/" ++ lowerHex id
  | .frozen id => "frozen/" ++ lowerHex id
  | .program id => "program/" ++ lowerHex id
  | .row id => "row/" ++ lowerHex id
  | .supply id => "supply/" ++ lowerHex id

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

/-- A program's name: the hash of its bytes as Chronolog stores them. -/
def programName (raw : ByteArray) : Digest32 := match storedHash raw with
  | .ok id => id
  | .error _ => ByteArray.empty

/-- How many takes a transition may have, and how many rows of each kind one ask may name. -/
def maxTakes : Nat := 32
def maxOfAsk : Nat := 16
/-- The thing that ask `i` is for. One that begins here is called by the transaction and its place. -/
def Ask.id (a : Ask) (tx : Digest32) (i : Nat) : PrincipalId := a.thing.getD (thingId tx i)
/-- The number that the `j`th row which ask `i` lays has among all of the transaction: first come those of its signers. -/
def laidPlace (i j : Nat) : Nat := maxTakes + maxOfAsk * i + j

/-- Where a row lies. What there isn't yet lies nowhere: only the supply says how much it is. -/
def RowSource.topic : RowSource → Option Topic
  | .balance k => some (.account k.1)
  | .row id => some (.row id)
  | .supply _ => none
/-- Where a signer's take arrives: with somebody, as one row, or across `min k maxLanes` lane rows. -/
def RowTake.landTopics (tx : Digest32) (t : RowTake × Nat) : List Topic :=
  match t.1.laid with
  | some l => match l.lanes with
    | some k => (List.range (min k maxLanes)).map fun lane => .row (laneRowId tx t.2 lane)
    | none => [.row (rowId tx t.2)]
  | none => match t.1.to_ with
    | .one p => [.account p]
    | .ask i => [.account (thingId tx i)]
    | .supply _ => []
/-- What a transaction makes or destroys some of. -/
def IntentBody.supplies (b : IntentBody) : List SupplyOf := b.sources.filterMap (·.supply?) ++ b.takes.filterMap (·.to_.supply?)

/-- The accounts whose freezes it looks at: those that it takes from in an asset that can be frozen. -/
def IntentBody.looksFrozen (b : IntentBody) : List AccountKey :=
  (b.sources.filterMap (fun | .balance k => some k | _ => none) ++ b.holders).filter (canFreeze ·.2)
def frozenTopic (k : AccountKey) : Topic := .frozen (frozenId k.1 k.2)
/-- What a question to a thing does: it may change the thing, looks at other states, pays accounts and lays rows, no more of them than
    its form allows. -/
def Ask.uses (tx : Digest32) (a : Ask × Nat) : Uses :=
  let me := a.1.id tx a.2
  [(.account me, .write)] ++ a.1.reads.filterMap (·.at_.map (.account ·, .read)) ++ a.1.pays.map (fun p => (.account (p.to_.getD me), .add)) ++
  (List.range (min a.1.lays maxOfAsk)).map fun j => (.row (rowId tx (laidPlace a.2 j)), .add)

/-- The topics of a transaction and what it does to each, from its bytes alone. `looks`: the things of this ledger whose state
    the evidence rests on. -/
def topicsOf (b : IntentBody) (tx : Digest32) (looks : List PrincipalId) : Uses :=
  let brought := b.programs.map programName
  let all : Uses :=
    [(.account b.once.at_, .write)] ++
    looks.map (.account ·, .read) ++
    b.sources.filterMap (·.topic.map (·, .write)) ++
    b.looksFrozen.map (frozenTopic ·, .read) ++
    b.freezes.flatMap (fun f => [(frozenTopic f.key, .write), (.asset f.of_.resourceId, .read)]) ++
    (b.takes.zipIdx.flatMap (RowTake.landTopics tx)).map (·, .add) ++
    b.asks.zipIdx.flatMap (Ask.uses tx) ++
    b.asks.flatMap (fun a => a.named.flatMap fun laws => (.admitted (admittedId laws a.own), .read) :: brought.map fun id => (.admitted (admittedId laws id), .read)) ++
    b.admissions.map (fun a => (.admitted a.target, .write)) ++
    b.supplies.flatMap (fun x => [(.asset x.resourceId, .read), (.supply x.resourceId, .write)]) ++
    brought.map (.program ·, .add) ++
    -- What it brings itself need not be read
    ((b.asks.map (·.program)).filter (· ∉ brought)).map (.program ·, .read) ++
    b.definitions.flatMap fun d => let id := d.resourceId; [(.asset id, .write), (.supply id, .write)]
  all.foldl Uses.use []
/-- How many topics a transaction may name. What names more is refused. -/
def maxNamed : Nat := 512

/-! ## What others are told of this -/

/-- One of a transaction's topics as whoever puts entries in order has to know it: in which turn it is decided there, too. -/
structure TopicUse where
  name : String
  how : String
  turn : Nat

/-- Of all uses that an entry has with this transaction. First come the accounts of the signers and whoever pays, then the things that are asked one after the other by their names, then all else
    together. A program and an asset never change once they are there. Whoever pays from an account of theirs can do so with more
    in it as well, but nobody can say beforehand what a thing does with more, or whoever looks at an account. -/
def toldUses (all : Uses) (b : IntentBody) (tx : Digest32) (looks : List PrincipalId) : List TopicUse :=
  let asked := b.asks.zipIdx.map fun (a, i) => lowerHex (a.id tx i)
  let sensitive := asked ++ (looks ++ b.asks.flatMap (·.reads.filterMap (·.at_))).map lowerHex
  let one : Topic × How → TopicUse := fun (t, how) =>
    let last := asked.eraseDups.length + 1
    let turn := match t with
      | .account id => if lowerHex id ∈ asked then (asked.eraseDups.filter (· < lowerHex id)).length + 1 else 0
      | _ => last
    match how, t with
    | .add, _ => ⟨t.name, "add", 0⟩
    | .read, .asset _ | .read, .program _ => ⟨t.name, "fixed", 0⟩
    | .read, _ => ⟨t.name, "read", 0⟩
    | .write, .account id => ⟨t.name, if lowerHex id ∈ sensitive then "write" else "spend", turn⟩
    | .write, _ => ⟨t.name, "spend", turn⟩
  if all.length ≤ maxNamed then (all.map one).mergeSort (·.name ≤ ·.name) else []

/-- The tables that a topic can have. -/
inductive Table where
  | balances | definitions | marks | marksEven | marksOdd | programs | rows | state | supply | admitted | frozen
  deriving DecidableEq
def Table.name : Table → String
  | .balances => "balances" | .definitions => "definitions" | .marks => "marks" | .marksEven => "marks/even" | .marksOdd => "marks/odd" | .programs => "programs" | .rows => "rows"
  | .state => "state" | .supply => "supply" | .admitted => "admitted" | .frozen => "frozen"
/-- Whether it is the one row of its topic, which has no key. -/
def Table.isRow : Table → Bool
  | .definitions | .programs | .rows | .supply | .frozen => true
  | _ => false
open StateTree in
/-- The steps to a row from the top of its topic: the table's name, and then its key if there can be several. Amounts stand under keys of a kind of their own. -/
def Table.path (t : Table) (key : ByteArray) : List ByteArray := match t with
  | .balances => [amountsStep (textStep t.name), amountStep (bytesStep key)]
  | _ => if t.isRow then [textStep t.name] else [textStep t.name, bytesStep key]

/-! ## What can happen once -/

/-- Something that can happen once in a topic, and has. -/
inductive Mark where
  /-- An intention was carried out in the name of this account. -/
  | once (id : Digest32)
  /-- This unit of the collection was made. It can be destroyed, and is never made again. -/
  | unit (u : Digest32)
  deriving DecidableEq

/-- The first byte says what of the two it is, since people choose the ids of what they carry out. -/
def Mark.key : Mark → ByteArray
  | .once id => ⟨#[0]⟩ ++ id
  | .unit u => ⟨#[2]⟩ ++ u

/-- By which transaction. -/
structure Marked where
  txId : Digest32
  deriving DecidableEq
def Marked.encode (m : Marked) : CborVal := fields [("txId", .bytes m.txId)]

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

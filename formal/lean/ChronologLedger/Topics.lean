import ChronologLedger.Rules
import ChronologLedger.StateTreeLayout

/-!
# The topics of a ledger, and what a transaction does to each (Spec 14 §2–§3, Spec 05 §1)

Every row lies in exactly one topic in the ledger's tree:
- Layer 1 (`rules`): `frozen/<id>`
- Layer 2 (`book`): `book/account/<id>`, `book/asset/<id>`, `book/row/<id>`, `book/supply/<id>`
- Layer 3 (`contracts`): `book/thing/<id>` (each contract owns its own state topic)
-/

namespace ChronologLedger

/-- Topics of a ledger. `account` is of a person or a thing; `thing` is a contract's own topic. -/
inductive Topic where
  | account (id : PrincipalId)
  | asset (id : ResourceId)
  /-- Whether somebody is frozen in an asset (`frozenId`), owned by the rules. -/
  | frozen (id : Digest32)
  /-- So much of something that belongs to somebody, and under which terms it may leave them. -/
  | row (id : Digest32)
  | supply (id : ResourceId)
  /-- A contract's own state topic (`book/thing/<id>`), owned by contracts. -/
  | thing (id : PrincipalId)
  deriving DecidableEq

/-- Full relative topic name below the ledger's domain topic (Spec 05 §1). -/
def Topic.name : Topic → String
  | .account id => "book/account/" ++ lowerHex id
  | .asset id => "book/asset/" ++ lowerHex id
  | .frozen id => "frozen/" ++ lowerHex id
  | .row id => "book/row/" ++ lowerHex id
  | .supply id => "book/supply/" ++ lowerHex id
  | .thing id => "book/thing/" ++ lowerHex id

/-- Path segments below the domain topic. -/
def Topic.segments : Topic → List String
  | .account id => ["book", "account", lowerHex id]
  | .asset id => ["book", "asset", lowerHex id]
  | .frozen id => ["frozen", lowerHex id]
  | .row id => ["book", "row", lowerHex id]
  | .supply id => ["book", "supply", lowerHex id]
  | .thing id => ["book", "thing", lowerHex id]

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
/-- What a deal makes or destroys some of. -/
def Deal.supplies (d : Deal) : List SupplyOf := d.sources.filterMap (·.supply?) ++ d.takes.filterMap (·.to_.supply?)

/-- The accounts whose freezes the rules look at: those that the deal takes from in a freezable asset. -/
def looksFrozen (d : Deal) (o : Own) : List AccountKey :=
  (d.sources.filterMap (fun | .balance k => some k | _ => none) ++ o.holders).filter (canFreeze ·.2)
def frozenTopic (k : AccountKey) : Topic := .frozen (frozenId k.1 k.2)

/-- What a question to a thing touches: its own contract topic, cross-thing reads, accounts it may pay, and rows it may lay. -/
def Ask.uses (tx : Digest32) (a : Ask × Nat) : Uses :=
  let me := a.1.id tx a.2
  [(.thing me, .write)] ++ a.1.reads.map (fun k => (.thing k.at_, .read)) ++
  a.1.pays.map (fun p => (.account (p.to_.getD me), .add)) ++
  (List.range (min a.1.lays maxOfAsk)).map fun j => (.row (rowId tx (laidPlace a.2 j)), .add)

/-- The topics below `book` that a `Deal` touches, from its bytes alone. -/
def bookTopicsOf (d : Deal) (tx : Digest32) : Uses :=
  let all : Uses :=
    [(.account d.once.at_, .write)] ++
    d.sources.filterMap (·.topic.map (·, .write)) ++
    (d.takes.zipIdx.flatMap (RowTake.landTopics tx)).map (·, .add) ++
    d.asks.zipIdx.flatMap (Ask.uses tx) ++
    d.supplies.flatMap (fun x => [(.asset x.resourceId, .read), (.supply x.resourceId, .write)]) ++
    d.definitions.flatMap fun def_ => let id := def_.resourceId; [(.asset id, .write), (.supply id, .write)]
  all.foldl Uses.use []

/-- All topics of a full ledger entry (`rules` + `book` + `contracts`), from its bytes alone. -/
def topicsOf (d : Deal) (o : Own) (tx : Digest32) : Uses :=
  let extra : Uses :=
    (looksFrozen d o).map (frozenTopic ·, .read) ++
    o.freezes.flatMap (fun f => [(frozenTopic f.key, .write), (.asset f.of_.resourceId, .read)])
  (bookTopicsOf d tx ++ extra).foldl Uses.use []
/-- Those that the rules use themselves. Of an entry whose deal the book can't take it is all. -/
def ownTopicsOf (d : Deal) (o : Own) : Uses :=
  ((looksFrozen d o).map (frozenTopic ·, How.read) ++ o.freezes.map (frozenTopic ·.key, How.write)).foldl Uses.use []

/-- How many topics a transaction may name. What names more is refused. -/
def maxNamed : Nat := 512

/-! ## What others are told of this -/

/-- One of an entry's topics as whoever puts entries in order has to know it: in which turn it is decided there, too. -/
structure TopicUse where
  name : String
  how : String
  turn : Nat

/-- All topics of an entry in the order of their names. Each layer comes after all that the one above it uses, as Chronolog's runner has it: first what the rules use, then what the book does,
where an account that is asked comes after those that aren't, and what a contract itself has last. -/
def toldUses (all : Uses) (d : Deal) (tx : Digest32) : List TopicUse :=
  let asked := (d.asks.zipIdx.map fun (a, i) => lowerHex (a.id tx i)).eraseDups
  let looked := (d.asks.flatMap (·.reads.map (·.at_))).map lowerHex
  let ofBook : Topic × How → Option Nat
    | (.frozen _, _) | (.thing _, .write) => none
    | (.account id, .write) => some (if lowerHex id ∈ asked then (asked.filter (· < lowerHex id)).length + 2 else 1)
    | (_, .write) => some (asked.length + 2)
    | _ => some 1
  let contracts := (all.filterMap ofBook).foldl max 1 + 1
  let one : Topic × How → TopicUse := fun (t, how) =>
    let word := match how, t with
      | .add, _ => "add"
      | .read, .asset _ => "fixed"
      | .read, _ => "read"
      | .write, .account id => if lowerHex id ∈ asked ++ looked then "write" else "spend"
      | .write, .thing _ | .write, .frozen _ => "write"
      | .write, _ => "spend"
    let turn := match t with
      | .frozen _ => 0
      | _ => (ofBook (t, how)).getD contracts
    ⟨t.name, word, turn⟩
  if all.length ≤ maxNamed then (all.map one).mergeSort (·.name ≤ ·.name) else []

/-- The tables that a topic can have. -/
inductive Table where
  | balances | definitions | marks | marksEven | marksOdd | rows | state | supply | frozen
  deriving DecidableEq
def Table.name : Table → String
  | .balances => "balances" | .definitions => "definitions" | .marks => "marks" | .marksEven => "marks/even" | .marksOdd => "marks/odd"
  | .rows => "rows" | .state => "state" | .supply => "supply" | .frozen => "frozen"
/-- Whether it is the one row of its topic, which has no key. -/
def Table.isRow : Table → Bool
  | .definitions | .rows | .supply | .frozen => true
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

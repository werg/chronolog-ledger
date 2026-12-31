import ChronologLedger.Rules
import ChronologLedger.StateTreeLayout

/-!
# The topics of a ledger, and what a transaction does to each (Spec 14 §2–§3, Spec 05 §1)

Every row lies in exactly one topic in the ledger's tree:
- Layer 1 (`rules`): `frozen/<id>`
- Layer 2 (`book`): `book/account/<id>`, `book/asset/<id>`, `book/supply/<id>`
- Layer 3 (`contracts`): `book/state/<id>` (an account's program and what that keeps)
-/

namespace ChronologLedger

/-- Topics of a ledger. `account` is where money lies; `state` is what an account's program keeps. -/
inductive Topic where
  | account (id : PrincipalId)
  | asset (id : ResourceId)
  /-- Whether somebody is frozen in an asset (`frozenId`), owned by the rules. -/
  | frozen (id : Digest32)
  /-- The money book's own topic (`book`), written by rules when announcing the next book (`own.book`). -/
  | book
  | supply (id : ResourceId)
  /-- What an account's program keeps (`book/state/<id>`). -/
  | state (id : PrincipalId)
  deriving DecidableEq

/-- Full relative topic name below the ledger's domain topic (Spec 05 §1). -/
def Topic.name : Topic → String
  | .account id => "book/account/" ++ lowerHex id
  | .asset id => "book/asset/" ++ lowerHex id
  | .frozen id => "frozen/" ++ lowerHex id
  | .book => "book"
  | .supply id => "book/supply/" ++ lowerHex id
  | .state id => "book/state/" ++ lowerHex id

/-- Path segments below the domain topic. -/
def Topic.segments : Topic → List String
  | .account id => ["book", "account", lowerHex id]
  | .asset id => ["book", "asset", lowerHex id]
  | .frozen id => ["frozen", lowerHex id]
  | .book => ["book"]
  | .supply id => ["book", "supply", lowerHex id]
  | .state id => ["book", "state", lowerHex id]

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

/-- How many gives a deal or a word may have, and how many rows of each kind one ask may name. -/
def maxGives : Nat := 32
def maxOfAsk : Nat := 16

/-- Where what a deal gives from lies. What there isn't yet lies nowhere: only the supply says how much it is. -/
def Source.topic : Source → Option Topic
  | .account k => some (.account k.1)
  | .supply _ => none
/-- What a deal makes or destroys some of. -/
def Deal.supplies (d : Deal) : List SupplyOf := d.sources.filterMap (·.supply?) ++ d.gives.filterMap (·.to_.supply?)

/-- The accounts whose freezes the rules look at: those that the deal gives from in a freezable asset. -/
def looksFrozen (d : Deal) : List AccountKey :=
  (d.sources.filterMap (fun | .account k => some k | _ => none)).filter (canFreeze ·.2)
def frozenTopic (k : AccountKey) : Topic := .frozen (frozenId k.1 k.2)

/-- What a question to a contract touches: its own contract topic, reads of other states, and accounts it may pay. -/
def Ask.uses (a : Ask) : Uses :=
  [(.state a.at_, .write)] ++ a.reads.map (fun k => (.state k.at_, .read)) ++ a.pays.map (fun p => (.account p.to_, .add))

/-- The topics below `book` that a `Deal` touches, from its bytes alone. -/
def bookTopicsOf (d : Deal) : Uses :=
  let all : Uses :=
    [(.account d.once.at_, .write)] ++
    d.sources.filterMap (·.topic.map (·, .write)) ++
    d.gives.filterMap (fun g => match g.to_ with | .account p => some (.account p, .add) | .supply _ => none) ++
    d.asks.flatMap Ask.uses ++
    d.supplies.flatMap (fun x => [(.asset x.resourceId, .read), (.supply x.resourceId, .write)]) ++
    d.definitions.flatMap fun def_ => let id := def_.resourceId; [(.asset id, .write), (.supply id, .write)]
  all.foldl Uses.use []

/-- All topics of a full ledger entry (`rules` + `book` + `contracts`), from its bytes alone. -/
def topicsOf (d : Deal) (o : Own) : Uses :=
  let extra : Uses :=
    (if o.book then [(.book, .write)] else []) ++
    (looksFrozen d).map (frozenTopic ·, .read) ++
    o.freezes.flatMap (fun f => [(frozenTopic f.key, .write), (.asset f.of_.resourceId, .read)])
  (bookTopicsOf d ++ extra).foldl Uses.use []
/-- Those that the rules use themselves. Of an entry whose deal the book can't take it is all. -/
def ownTopicsOf (d : Deal) (o : Own) : Uses :=
  ((if o.book then [(Topic.book, How.write)] else []) ++
    (looksFrozen d).map (frozenTopic ·, How.read) ++ o.freezes.map (frozenTopic ·.key, How.write)).foldl Uses.use []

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
def toldUses (all : Uses) (d : Deal) : List TopicUse :=
  let asked := (d.asks.map fun a => lowerHex a.at_).eraseDups
  let looked := (d.asks.flatMap (·.reads.map (·.at_))).map lowerHex
  let ofBook : Topic × How → Option Nat
    | (.frozen _, _) | (.book, _) | (.state _, .write) => none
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
      | .write, .state _ | .write, .frozen _ | .write, .book => "write"
      | .write, _ => "spend"
    let turn := match t with
      | .frozen _ | .book => 0
      | _ => (ofBook (t, how)).getD contracts
    ⟨t.name, word, turn⟩
  if all.length ≤ maxNamed then (all.map one).mergeSort (·.name ≤ ·.name) else []

/-- The tables that a topic can have. -/
inductive Table where
  | balances | definitions | marks | marksEven | marksOdd | state | supply | frozen
  deriving DecidableEq
def Table.name : Table → String
  | .balances => "balances" | .definitions => "definitions" | .marks => "marks" | .marksEven => "marks/even" | .marksOdd => "marks/odd"
  | .state => "state" | .supply => "supply" | .frozen => "frozen"
/-- Whether it is the one row of its topic, which has no key. -/
def Table.isRow : Table → Bool
  | .definitions | .supply | .frozen => true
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

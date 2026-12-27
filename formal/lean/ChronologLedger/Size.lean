import ChronologLedger.Work
import ChronologLedger.Rules
import ChronologLedger.Shown

/-!
# How large a step is for somebody who has to be shown it (Spec 07 §7.2; `crates/ledger/src/size.rs`)

A ledger whose steps others check refuses what they could not be shown. A step counts as what it could take at most: its bytes, each topic it names, and each row it can
reach at the greatest that a row of its table can have, whatever others keep beside them. Nothing but that sum decides, so no order of the rows is needed here.

Of the state it needs two things: how long the programs are that it asks, and of what asset a laid row is that it takes from. Neither ever changes (`size_stays`).
-/

namespace ChronologLedger

/-- The most a step of a checkable ledger may take. -/
def maxStepBytes : Nat := 512 * 1024
/-- The way to one row, crowded at each of its 256 levels, with the key of its place in a private state. -/
def wayToRow : Nat := 9030
/-- The way to a topic among all, with its name, its root before and after, and the key of its own top. -/
def wayToTopic : Nat := 9300

/-- A row by its topic, its table and its key. -/
abbrev RowKey := Topic × Table × ByteArray

/-- The most a row can take (Spec 05 §1). Of a program it is what is there, counted apart. The empty key of a thing's state is which program and laws it has. -/
def greatest : RowKey → Nat
  | (_, .balances, _) => 18
  | (_, .definitions, _) => 486
  | (_, .marks, _) | (_, .marksEven, _) | (_, .marksOdd, _) => 40
  | (_, .supply, _) => 138
  | (_, .rows, _) => 817
  | (_, .state, key) => if key = .empty then 66 else 4099
  | (_, .programs, _) => 0
  | (_, .admitted, _) => 4096
  | (_, .frozen, _) => 141

/-- What the size rests on of a state. -/
structure Sizes where
  /-- How long a program is. -/
  program : Digest32 → Nat
  /-- Of what a laid row is, if it is there. -/
  laidOf : Digest32 → Option ResourceId

/-! ## The rows it can reach -/

/-- A mark. One that goes some time lies in a map of its own, with the period under the empty key. -/
def markRows (t : Topic) (m : Mark) : List RowKey := match m.half with
  | none => [(t, .marks, m.key)]
  | some (odd, _) => let half : Table := if odd then .marksOdd else .marksEven; [(t, half, .empty), (t, half, m.key)]
def supplyRows (r : ResourceId) : List RowKey := [(.asset r, .definitions, .empty), (.supply r, .supply, .empty)]
def RowSource.reached : RowSource → List RowKey
  | .balance k => [(.account k.1, .balances, k.2)]
  | .row id => [(.row id, .rows, .empty)]
  -- That a unit was made. What destroys one neither reads nor writes it
  | .supply x => x.unit.toList.flatMap fun u => markRows (.supply x.resourceId) (.unit u)
/-- What lies at a source. -/
def RowSource.of_ (z : Sizes) : RowSource → Option ResourceId
  | .balance k => some k.2
  | .row id => z.laidOf id
  | .supply x => some x.what
/-- Where a signer's take arrives: as rows, or in a balance. -/
def RowTake.reached (z : Sizes) (b : IntentBody) (tx : Digest32) (t : RowTake × Nat) : List RowKey :=
  (RowTake.landTopics tx t).flatMap fun topic =>
    if t.1.laid.isSome then [(topic, .rows, .empty)] else ((b.sources[t.1.row]?).bind (·.of_ z)).toList.map (topic, .balances, ·)
def Ask.reached (tx : Digest32) (brought : List Digest32) (x : Ask × Nat) : List RowKey :=
  let me := x.1.id tx x.2
  [(.account me, .state, .empty), (.program x.1.program, .programs, .empty)] ++
  x.1.reads.map (fun k => (.account (k.at_.getD me), .state, k.key)) ++
  x.1.pays.map (fun p => (.account (p.to_.getD me), .balances, p.of_)) ++
  (List.range x.1.lays).map (fun j => (.row (rowId tx (laidPlace x.2 j)), .rows, .empty)) ++
  x.1.named.flatMap fun laws => (x.1.own :: brought).map fun id => (.admitted (admittedId laws id), .admitted, .empty)
def AdmissionAct.reached (a : AdmissionAct) : List RowKey :=
  (.admitted a.target, .admitted, .empty) :: match a with
    | .commit _ _ checker _ => [(.admitted a.target, .admitted, admitCommitKey checker)]
    | .letIn _ _ _ cs => cs.map fun c => (.admitted a.target, .admitted, admitCommitKey c.checker)
    | .convict .. => []

/-- Every row that a transition can reach, whether or not what it is for turns out right. Some more than once. -/
def reached (z : Sizes) (b : IntentBody) (tx : Digest32) : List RowKey :=
  let brought := b.programs.map programName
  markRows (.account b.once.at_) (.once b.once.id) ++
  b.supplies.flatMap (fun x => supplyRows x.resourceId) ++
  b.definitions.flatMap (fun d => supplyRows d.resourceId) ++
  brought.map (fun id => (.program id, .programs, .empty)) ++
  b.sources.flatMap (·.reached) ++
  b.looksFrozen.map (fun k => (frozenTopic k, .frozen, .empty)) ++
  b.freezes.flatMap (fun f => [(.asset f.of_.resourceId, .definitions, .empty), (frozenTopic f.key, .frozen, .empty)]) ++
  b.takes.zipIdx.flatMap (RowTake.reached z b tx) ++
  b.asks.zipIdx.flatMap (Ask.reached tx brought) ++
  b.admissions.flatMap (·.reached)

/-! ## The sum -/

/-- `bytes`: all that it brings. `topics`: how many it names. -/
def stepSize (z : Sizes) (b : IntentBody) (tx : Digest32) (bytes topics : Nat) : Nat :=
  let brought := b.programs.map programName
  bytes + wayToTopic * topics +
  -- Marks that go some time are a map of their own, and this is the way there
  (if b.once.until_.isSome then wayToRow else 0) +
  ((reached z b tx).eraseDups.map fun k => wayToRow + greatest k).sum +
  -- The programs that it asks, once each. What it brings itself is counted with its bytes
  ((((b.asks.map (·.program)).filter (· ∉ brought)).eraseDups).map z.program).sum

/-- The size rests on nothing of the state but how long the programs are that it asks and doesn't bring, and of what the laid rows are that it takes from. So it doesn't matter what
    anybody else keeps, or puts into the rows it names. -/
theorem size_rests_on {y z : Sizes} {b : IntentBody} {tx : Digest32} {bytes topics : Nat} (programs : ∀ a ∈ b.asks, a.program ∉ b.programs.map programName → y.program a.program = z.program a.program)
    (laid : ∀ id, RowSource.row id ∈ b.sources → y.laidOf id = z.laidOf id) : stepSize y b tx bytes topics = stepSize z b tx bytes topics := by
  have lands : RowTake.reached y b tx = RowTake.reached z b tx := by
    funext t
    simp only [RowTake.reached]
    congr 1; funext topic
    split
    · rfl
    · cases h : b.sources[t.1.row]? with
      | none => rfl
      | some s => cases s with
        | row id => simp only [Option.bind_some, RowSource.of_, laid id (List.mem_of_getElem? h)]
        | _ => rfl
  have long : (((b.asks.map (·.program)).filter (· ∉ b.programs.map programName)).eraseDups).map y.program =
      (((b.asks.map (·.program)).filter (· ∉ b.programs.map programName)).eraseDups).map z.program := by
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨asked, own⟩ := List.mem_filter.mp (List.mem_eraseDups.mp hp)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp asked
    exact programs a ha (by simpa using own)
  simp only [stepSize, reached, lands, long]

/-! ## What such a ledger takes of the ledger that checks it -/

/-- The ledger where others check this one's steps, as it is named among what a fact shows. -/
structure Home where
  logId : Digest32
  domainId : String
  source : Option String := none
def Home.isOf (h : Home) : ShownFrom → Bool
  | .log logId domainId => logId = h.logId ∧ domainId = h.domainId
  | .source name => h.source = some name
  | .none => false

/-- What stands before the names of a ledger's own topics in the tree of its log: where it stands, and nothing at the root. -/
def namesUnder (domainId : String) : List Char := if domainId = "/" then [] else domainId.toList ++ ['/']
/-- Whether a path leads to a row of an account's state in the ledger that stands at `domainId`. -/
def isStatePath (domainId : String) : List PathStep → Bool
  | [.text "tree", .text topic, .text "state", .bytes _] =>
    let before := namesUnder domainId ++ "account/".toList
    let id := topic.toList.drop before.length
    before.isPrefixOf topic.toList && id.length = 64 && id.all (fun x => x.isDigit || ('a' ≤ x && x ≤ 'f'))
  | _ => false
/-- Of its home it takes only rows of accounts' states, with what they say: those the home can look up later. -/
def homeCanLook (h : Home) (shown : List ShownPart) : Prop :=
  ∀ p ∈ shown, h.isOf p.of_ = true → ∀ r ∈ p.rows, r.value.isSome ∧ isStatePath h.domainId r.path = true
instance (h : Home) (shown : List ShownPart) : Decidable (homeCanLook h shown) := by unfold homeCanLook; infer_instance

end ChronologLedger

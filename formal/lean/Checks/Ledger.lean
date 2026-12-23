import Checks.Trees

/-!
# Imports and disputes, applied

A small ledger `away` whose state has a root of the state tree, and a ledger `home` that takes two rows from it and checks
its steps. The committee's certificate, the witnesses, the transitions and the evidence are made here as a client makes
them.
-/

open Lean
open ChronologLedger hiding Use
open ChronologLedger.StateTree (one_root_one_ledger)
open ChronologLedger.Disputes
namespace Checks

/-! ## People, and what they sign -/

def named (what : String) : Digest32 := sha256 what.toUTF8
/-- As long as a key of ML-DSA-65, and a signature. The check itself is a parameter of the theorems. -/
def padded (size : Nat) (end_ : ByteArray) : ByteArray := ⟨Array.replicate (size - end_.size) 0⟩ ++ end_
def keyOf (name : String) : ByteArray := padded 1952 (named name)
def signed (key message : ByteArray) : ByteArray := padded 3309 (sha256 (key ++ message))
def verify : VerifySignature := fun key message signature => signature == signed key message
def whoIs (name : String) : PrincipalId := principalId (keyOf name)
def sortedBy {α : Type} (id : α → Digest32) (xs : List α) : List α := xs.mergeSort fun a b => !bytesLT (id b) (id a)

def done {α : Type} [Inhabited α] : Result α → α
  | .ok a => a
  | .error _ => default

/-! ## A transition with imports, and one without -/

/-- Lets everything through. -/
def lets : CRL.Program := { datumTy := .u64, redeemerTy := .u64, body := .accept }
def letsRef : Digest32 := done lets.ref
def number_ (n : Nat) : ByteArray := done (encodeLedgerCbor (.uint n))
def door (log : Digest32) (name : String) : VersionedObject := {
  ref := ⟨named name, 0⟩, domainId := "ledger", ownership := .ownedByPredicate letsRef (named "nothing") false, resources := [], datum := number_ 1,
  originLogId := log, originDomainId := "ledger", createdTxId := named "genesis" }

def commits : Commitment := StateTree.commitment limits
def rootOf (s : LedgerState) : Digest32 := done (s.root commits)

def bodyOf (log : Digest32) (uses : VersionedObject) (reads : List ReadOnlyRef) : IntentBody := {
  logId := log, domainId := "ledger", authorityCutMs := 5, requiredSigners := [whoIs "alice"], consumedInputs := [uses.ref], readOnlyRefs := reads,
  proposedOutputs := [{ ownership := .ownedByPrincipal (whoIs "alice"), datum := number_ 2 }, { ownership := .ownedByPrincipal (whoIs "bob"), datum := number_ 3 }],
  redeemersByTarget := [⟨.input 0, number_ 0, 1000⟩], declaredBounds := { maxFuel := 1000 } }
def signedBy (body : IntentBody) (names : List String) : TransitionIntent :=
  ⟨body, names.map fun name => signed (keyOf name) (sigPayload body.logId body.domainId (done (txId body)))⟩

def accepted (o : Outcome) : Option Accepted := match o with
  | .accepted a => some a
  | .rejected .. => none
deriving instance Inhabited for ObjectRef, LedgerState, Prepared, Authority, Loaded, Authorized, Balance, Accepted
def ran (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) : Accepted := (accepted (transition c s tx)).getD default
theorem ran_ok {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} (h : (accepted (transition c s tx)).isSome = true) : transition c s tx = .accepted (ran c s tx) := by
  unfold ran
  cases e : transition c s tx with
  | accepted a => rfl
  | rejected => rw [e] at h; cases h

/-! ### The ledger the rows are from -/

def awayLog := named "away"
def away : LedgerState := {
  logId := awayLog, domainId := "ledger", objects := [door awayLog "gate", door awayLog "hatch", door awayLog "cellar"],
  accounts := [((whoIs "bob", named "coin"), ⟨7, by decide⟩)], programs := [(letsRef, lets)],
  imports := [((named "someone", named "used"), ⟨named "tx", 3, named "home", "ledger"⟩)] }

def committee : CommitteeConfig := sortedBy (·.principalId) (["ann", "ben", "cem", "dot"].map fun name => ⟨whoIs name, keyOf name, 1⟩)
def committeeHeld : Digest32 := done (committeeConfigHash committee)
def attested (s : LedgerState) : ExecutionAttestation := {
  logId := s.logId, domainId := "ledger", contractHash := named "contract", committeeConfigHash := committeeHeld, executedThroughMs := 100,
  executedInputFrontierHash := named "inputs", executionFrontierHash := named "executions", domainStateRoot := rootOf s }
/-- An import as a client makes it: three of the four signed, and the witness shows the row. -/
def importOf (s : LedgerState) (row : ImportedRow) : LedgerImport := {
  attestation := attested s, committee, row
  certificate := {
    committeeConfigHash := committeeHeld, signerBitmap := ByteArray.empty.push 7
    signatures := (committee.take 3).map fun m => signed m.pubKey (done (signableDigest (attested s).context committeeHeld (attested s).signable)) }
  proof := match row.entry "ledger" with
    | .ok (table, key, _) => shows (get (StateTree.tablesTree (done s.tables))) [StateTree.textStep table, StateTree.bytesStep key]
    | .error _ => ByteArray.empty }
def awayTables : Tables := done away.tables
/-- An object that is there, and a row that is not. -/
def isThere := importOf away (.object (door awayLog "hatch"))
def isUnused := importOf away (.unused (named "someone") (named "fresh"))

/-! ### The ledger that takes them -/

def homeLog := named "home"
def home : LedgerState := { logId := homeLog, domainId := "ledger", objects := [door homeLog "gate", door homeLog "hatch"], programs := [(letsRef, lets)] }
def nameOf (x : LedgerImport) : Digest32 := done x.id
def taking : TransitionIntent := signedBy (bodyOf homeLog (door homeLog "gate") [.imported (nameOf isThere) (.input 0), .imported (nameOf isUnused) (.input 0)]) ["alice"]
def bytesOf (tx : TransitionIntent) : ByteArray := done (encodeLedgerCbor (fields [("body", encodeIntentBody tx.body), ("signatures", byteStrings tx.signatures)]))
/-- How many bytes a transition brings, with its keys. Those of an import are not worked out here: it is one of a mebibyte. -/
def brings (tx : TransitionIntent) (keys : List ByteArray) (imports : List LedgerImport) : Nat :=
  (bytesOf tx).size + (keys.map (·.size)).sum + imports.length * maxPartBytes
def context : BatchContext := {
  effectiveTimeMs := 50, factId := named "fact", authorityCutMs := 5, keys := [(whoIs "alice", keyOf "alice")], remainingFuel := maxCheckable, verify, commits,
  effectId := named, imports := [isThere, isUnused], bytes := brings taking [keyOf "alice"] [isThere, isUnused] }

/-! ### What it counts -/

/-- No transition counts more than its ledger allows, once its first stage let it pass: an accepted one, and one refused for a wrong signature. -/
def unsigned : TransitionIntent := { taking with signatures := [ByteArray.empty] }
applies fuel_bounded by fun (later : (transition context home taking).stage ≠ 1) => fuel_bounded later
applies fuel_bounded by fun (later : (transition context home unsigned).stage ≠ 1) => fuel_bounded later
#guard (transition context home taking).stage = 6 && (transition context home unsigned).stage = 2 && 0 < (transition context home unsigned).fuel

/-- One that goes through, one that is no transition, and one whose bytes alone are too many. -/
def raw : ByteArray := bytesOf taking
def tooMany : BatchContext := { context with bytes := maxCheckable + 1 }
applies bound_holds by bound_holds (c := context) (s := home) (intent := raw) (whole := true)
applies bound_holds by bound_holds (c := context) (s := home) (intent := named "nothing") (whole := true)
applies bound_holds by bound_holds (c := tooMany) (s := home) (intent := raw) (whole := true)
#guard (receive context home raw true).stage = 6 && (receive context home (named "nothing") true).stage = 0 && (receive tooMany home raw true).stage = 0

def Goes (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) : Prop := (accepted (transition c s tx)).isSome = true
instance (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) : Decidable (Goes c s tx) := inferInstanceAs (Decidable (_ = true))

applies imports_attested by fun h : Goes context home taking => imports_attested (ran_ok h)

-- The same state and committee, once as the ledger's and once as a fork's of it
def original : QcContext := isThere.attestation.context
def forked : QcContext := { original with logId := named "fork" }
def stringOf (c : QcContext) : ByteArray := done (signedString c isThere.attestation.committeeConfigHash isThere.attestation.signable)
instance {c : QcContext} {cfg : Digest32} {s : Signable} {x : ByteArray} : Decidable (signedString c cfg s = .ok x) :=
  match h : signedString c cfg s with
  | .ok y => if e : y = x then isTrue (by rw [e]) else isFalse fun w => e (Except.ok.inj w)
  | .error _ => isFalse nofun
applies signed_one_way by fun h : signedString original isThere.attestation.committeeConfigHash isThere.attestation.signable = .ok (stringOf original) => signed_one_way h h
applies fork_non_redemption by fun (d : forked.logId ≠ original.logId) h h' a =>
  @fork_non_redemption original forked isThere.attestation.committeeConfigHash isThere.attestation.committeeConfigHash isThere.attestation.signable
    isThere.attestation.signable (stringOf original) (stringOf forked) d h h' a

def took : List ImportUse := (ran context home taking).authorized.imports
def nothingTaken : ImportUse := ⟨ByteArray.empty, ByteArray.empty, .input 0, isThere⟩
def first := took.getD 0 nothingTaken
def second := took.getD 1 nothingTaken
#guard (first.carried.row matches .object _) && (second.carried.row matches .unused ..)
theorem taken {i : Nat} (h : i < took.length) : took.getD i nothingTaken ∈ took := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h
def rowOf (u : ImportUse) : String × ByteArray × Option ByteArray := done (u.carried.row.entry u.carried.attestation.domainId)
instance (tables : Tables) (root : Digest32) (table : String) (key : ByteArray) (value : Option ByteArray) (proof : ByteArray) :
    Decidable (context.commits.Apart tables root table key value proof) := inferInstanceAs (Decidable (StateTree.NoCollision _))
-- The rows are in every state with the root the committee signed: here the one they are from
applies import_is_a_row by fun (h : Goes context home taking) (i : 0 < took.length) => import_is_a_row (ran_ok h) (u := first) (taken i) (table := (rowOf first).1) (key := (rowOf first).2.1)
  (value := (rowOf first).2.2) (tables := awayTables)
applies import_is_a_row by fun (h : Goes context home taking) (i : 1 < took.length) => import_is_a_row (ran_ok h) (u := second) (taken i) (table := (rowOf second).1) (key := (rowOf second).2.1)
  (value := (rowOf second).2.2) (tables := awayTables)

/-- The same rows in another order, as another history would leave them. -/
def otherwise : LedgerState := { away with objects := away.objects.reverse }
applies StateTree.one_root_one_ledger by one_root_one_ledger (a := awayTables) (b := done otherwise.tables) (t := get (StateTree.tablesTree awayTables)) (u := get (StateTree.tablesTree (done otherwise.tables)))
  (table := (rowOf first).1) (key := (rowOf first).2.1) (value := (rowOf first).2.2)

/-! ## Steps of `away`, claimed and checked at home -/

def awayRules : Rules := {
  logId := awayLog, domainId := "ledger", authorityCutMs := 5, maxFuel := maxCheckable, openPrograms := false, revokedPrincipals := [], sources := [], holders := [],
  homeLog, homeDomain := "ledger" }
def told (xs : List CborVal) : Digest32 := sha256 (done (encodeLedgerCbor (.array xs)))
/-- What a judge is before it has states and evidence. -/
def bare : Judge := {
  verify, commits
  evidence := fun _ => none
  opened := fun _ _ => none
  opened_root := fun h => by cases h
  fits := fun _ _ => true
  bytes := fun t => brings t.intent t.keys t.imports
  others := fun _ _ _ => false
  nameRules := fun r => told [.bytes r.logId, .text r.domainId, .uint r.maxFuel]
  nameTransaction := fun t => done (txId t.intent.body)
  nameInput := fun i => told [.bytes (done (txId i.transaction.intent.body)), .uint i.atMs, .bytes i.factId]
  leaf := fun l => told [.bytes l.input, .bytes l.after, .uint l.clockMs]
  node := fun a b => told [.bytes a, .bytes b]
  effectId := fun _ _ => named
  known := fun _ _ => False }

/-- The second step takes an object from home. -/
def fromHome := importOf home (.object (door homeLog "hatch"))
def transactionOf (uses : String) (reads : List LedgerImport) : Transaction :=
  ⟨signedBy (bodyOf awayLog (door awayLog uses) (reads.map fun x => .imported (nameOf x) (.input 0))) ["alice"], [keyOf "alice"], [], reads⟩
def firstStep : StepInput := ⟨transactionOf "gate" [], 10, named "one", "alice", "one", ""⟩
def inputs : List StepInput := [firstStep, ⟨transactionOf "hatch" [fromHome], 20, named "two", "alice", "two", ""⟩]
def contextOf (i : StepInput) : BatchContext := awayRules.context bare i.transaction i.atMs i.factId (bare.effectId awayRules i) (isSo home)
def states : List LedgerState := inputs.foldl (fun sofar i => sofar ++ [(ran (contextOf i) (sofar.getLastD away) i.transaction.intent).next]) [away]
def roots : List Digest32 := states.map rootOf
def leaves : List Leaf := inputs.zipIdx.map fun (i, n) => ⟨bare.nameInput i, roots.getD (n + 1) default, i.atMs⟩
def leafNames : List Digest32 := leaves.map bare.leaf

def claim : Claim := {
  rules := bare.nameRules awayRules, start := roots.getD 0 default, startMs := 0, to := roots.getD 2 default, toMs := 20, throughMs := 100, count := 2
  steps := bare.node (leafNames.getD 0 default) (leafNames.getD 1 default) }
deriving instance Inhabited for Leaf
deriving instance DecidableEq for Leaf
def evidence (n : Nat) : StepEvidence := {
  rules := awayRules, input := inputs.getD n firstStep, after := (leaves.getD n default).after, clockMs := (leaves.getD n default).clockMs
  path := [leafNames.getD (1 - n) default], before := if n = 0 then none else some (leaves.getD 0 default, [leafNames.getD 1 default]), witness := ByteArray.empty }

/-- The judge of the example: it knows these states, and there is this evidence. -/
def judge : Judge := { bare with
  opened := fun _ root => states.find? fun s => decide (s.root commits = .ok root)
  opened_root := fun {_ root _} h => of_decide_eq_true (List.find?_some (p := fun s : LedgerState => decide (s.root commits = .ok root)) h)
  known := fun i e => i < 2 ∧ e = evidence i }
/-- No two of these nodes have one hash. -/
def NodesApart (n m : Nat) : Prop := ∀ a ∈ (evidence n).nodes judge n, ∀ b ∈ (evidence m).nodes judge m, judge.node a.1 a.2 = judge.node b.1 b.2 → a = b
instance (n m : Nat) : Decidable (NodesApart n m) := List.decidableBAll _ _
theorem known_is {i : Nat} {e : StepEvidence} (k : judge.known i e) : i < 2 ∧ e = evidence i := k
theorem apart_of (leaf : ∀ n < 2, ∀ m < 2, ∀ a ∈ (evidence n).leaves judge, ∀ b ∈ (evidence m).leaves judge, judge.leaf a = judge.leaf b → a = b)
    (node : ∀ n < 2, ∀ m < 2, NodesApart n m) : judge.Apart :=
  ⟨fun k k' => by obtain ⟨⟨hn, rfl⟩, hm, rfl⟩ := And.intro (known_is k) (known_is k'); exact leaf _ hn _ hm,
    fun k k' => by obtain ⟨⟨hn, rfl⟩, hm, rfl⟩ := And.intro (known_is k) (known_is k'); exact node _ hn _ hm⟩

applies claim_true by fun l n (all : ∀ i < claim.count, judge.stepHolds claim i (evidence i) home = true) =>
  claim_true (j := judge) (So := fun x => isSo home x = true) (c := claim) (apart_of l n) (by intro h; cases h) fun i lt => ⟨evidence i, home, (show i < 2 ∧ _ from ⟨lt, rfl⟩), all i lt, fun _ so => so⟩
-- The claim leads somewhere, and what the second step took home is checked at home
#guard claim.start != claim.to && isSo home fromHome

/-- Time does not go back over steps by the rules. -/
theorem time_goes_on {j : Judge} {So : LedgerImport → Prop} {rules : Digest32} {x y : Digest32 × Nat} (h : Lead j So rules x y) : x.2 ≤ y.2 := by
  induction h with
  | start => exact Nat.le_refl _
  | more _ next ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, at_, _⟩ := next
    rw [at_]
    exact Nat.le_trans ih (Nat.le_max_left _ _)
/-- The same steps, said to end before they began. -/
def lie : Claim := { claim with startMs := 5, toMs := 4 }
applies false_claim by fun l n (back : ¬ lie.startMs ≤ lie.toMs) =>
  false_claim (j := judge) (So := fun x => isSo home x = true) (c := lie) (apart_of l n) (by intro h; cases h) fun lead => back (time_goes_on lead)

/-- After the first step, the same transaction is refused. -/
def again_ : Transaction := transactionOf "gate" []
applies refused_by_rules by refused_by_rules (j := judge) (So := fun x yes => isSo home x = yes) (rules := claim.rules) (root := roots.getD 1 default) (atMs := 30) (input := judge.nameTransaction again_)
  (r := awayRules) (t := again_) (w := ByteArray.empty) (here := home) fun _ => rfl

/-! ## Rows of the state tree -/

open ChronologLedger.StateTree in
-- A row of a ledger's tables, one that is there and one that is not
def tables : Tables := [("objects", [("one".toUTF8, "row one".toUTF8), ("two".toUTF8, ⟨Array.replicate 4100 7⟩)]), ("supply", []), ("units", [("one".toUTF8, "unit".toUTF8)])]
def tablesHeld : Tree := get (tablesTree tables)
def rowPath (key : String) : List ByteArray := [textStep "objects", bytesStep key.toUTF8]
def rowShown (key : String) (value : Option ByteArray) : Tree := get (showsRow (tablesHeld.digest blake) (shows tablesHeld (rowPath key)) limits "objects" key.toUTF8 value)
applies row_sound by row_sound (root := tablesHeld.digest blake) (witness := shows tablesHeld (rowPath "one")) (limits := limits) (table := "objects") (key := "one".toUTF8)
  (value := some "row one".toUTF8) (w := rowShown "one" (some "row one".toUTF8)) (t := tablesHeld) (tables := tables)
applies row_sound by row_sound (root := tablesHeld.digest blake) (witness := shows tablesHeld (rowPath "three")) (limits := limits) (table := "objects") (key := "three".toUTF8)
  (value := none) (w := rowShown "three" none) (t := tablesHeld) (tables := tables)

end Checks

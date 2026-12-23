import ChronologLedger.Escrow

/-!
# The vault's guard, an ordinary program

`packages/kit/src/bridge.ts` transcribed: the program that guards vaults, what a ledger knows of
another (peers), and the messages between ledgers. `crl-oracle vault-ref` prints `vaultGuard.ref`,
which `conformance/golden-vectors.test.ts` compares with the kit's `VAULT_REF`, so the program the
theorems of `VaultProofs.lean` speak about is the one the kit ships.

Fields are named by their place in their record, as the program does; `Vault.Fields` below lists them.
-/

namespace ChronologLedger

open CRL

/-! ## More of the builder -/

namespace Build

def u256 (n : Nat) : Term := fun _ => .litU256 n
def ite (c a b : Term) : Term := fun s => .ite (c s) (a s) (b s)
/-- Checked: none on overflow. -/
def add (a b : Term) : Term := fun s => .addChecked (a s) (b s)
def mul (a b : Term) : Term := fun s => .mulChecked (a s) (b s)
/-- A `u64` as an amount. -/
def wide (a : Term) : Term := fun s => .widenU64ToU256 (a s)
def someOf (t : Term) : Term := fun s => .someOf (t s)
def noneOf (t : Ty) : Term := fun _ => .noneOf t
def isNone (t : Term) : Term := matchOpt t yes fun _ => no
def record (ty : Ty) (xs : List Term) : Term := fun s => .mkRecord ty (xs.map fun x => x s)
def variant (ty : Ty) (i : Nat) (x : Term) : Term := fun s => .mkVariant ty i (x s)
/-- The SHA-256 of a value's canonical encoding. -/
def digestOf (t : Term) : Term := fun s => .sha256 (.encodeCanonical (t s))
def hasRole (who : Term) (role : String) : Term := fun s => .ctxHasCap (who s) (.litBytes role.toUTF8 64)
/-- How much the entries `resources` hold of a resource. -/
def heldOf (resources resource : Term) : Term := fold resources (u256 0) fun r n => ite (eq (get r 1) resource) (get r 0) n

def inputs : Term := const .ctxInputs
def refs : Term := const .ctxRefInputs
def outputs : Term := const .ctxOutputs
def deltas : Term := const .ctxResourceDeltas
def imports : Term := const .ctxImports
def accounts : Term := const .ctxAccounts
def now : Term := const .ctxEffectiveTimeMs
/-- The digest of the running program. -/
def self : Term := const .ctxProgramRef

end Build

/-! ## Its data -/

def depositTy : Ty := .record [("amount", .u256), ("from", .bytes32), ("to", .bytes32), ("vault", .bytes32)]
def exitTy : Ty := .record [("amount", .u256), ("claim", .bytes32), ("to", .bytes32), ("vault", .bytes32)]
def stateTy : Ty := .record [("root", .bytes32), ("throughMs", .u64)]
def peerTy : Ty := .record [("base", .option stateTy), ("domain", .bytes32), ("era", .u64), ("log", .bytes32), ("trust", .bytes32)]
def closingTy : Ty := .record [("sinceMs", .u64), ("state", .option stateTy)]
def vaultTy : Ty := .record [("asset", .bytes32), ("away", peerTy), ("claim", .bytes32), ("closing", .option closingTy), ("limit", .u256), ("waitMs", .u64)]
def bridgeDatumTy : Ty := .variant [("Deposit", depositTy), ("Exit", exitTy), ("Peer", peerTy), ("Vault", vaultTy)]

/-! What a committee signs to hand over: who it is, member by member, and who follows. -/
def handoverType : Digest32 := statementType "chronolog-ledger/kit/bridge/handover/v1"
def memberRowTy : Ty := .record [("id", .bytes32), ("weight", .u64)]
def committeeTy : Ty := .vec memberRowTy maxCommittee
def handoverTy : Ty := .record [("contract", .bytes32), ("era", .u64), ("from", committeeTy), ("last", stateTy), ("to", .bytes32)]
def namedCommitteeTy : Ty := .record [(committeeTag, committeeTy)]

def importTag : String := "chronolog-ledger/import/v2"
def objectNameTy : Ty := .record [("objectId", .bytes32), ("version", .u64)]
def rowNameTy : Ty := .variant [("Account", .record [("owner", .bytes32), ("resourceId", .bytes32), ("throughMs", .u64)]),
  ("Object", objectNameTy), ("Unused", .record [("actor", .bytes32), ("importId", .bytes32)])]
def importNameTy : Ty := .record [("row", rowNameTy), ("sourceDomainIdHash", .bytes32), ("sourceLogId", .bytes32)]
def importIdTy : Ty := .record [(importTag, importNameTy)]

/-! ## The program -/

namespace VaultProgram
open Build

def closingSlackMs : UInt64 := 600000

/-- Only case `k` of a variant of `n` cases, by `test`. -/
def only (n k : Nat) (test : Term → Term) : List (Term → Term) := (List.range n).map fun j => if j = k then test else fun _ => no

/-- Whether the bridge guards an object and judged its creation: only then does its datum mean anything. -/
def guardedIn (own guard : Term) : Term := cases own (only 4 1 fun g => and2 (eq (get g 2) guard) (get g 0))
/-- The datum `raw` of an object with ownership `own` is case `k` of the bridge's, and passes `test`. -/
def says (raw own : Term) (k : Nat) (guard : Term) (test : Term → Term) : Term :=
  and2 (guardedIn own guard) (has (decode bridgeDatumTy raw) fun d => cases d (only 4 k test))
def objectSays (o : Term) (k : Nat) (test : Term → Term) : Term := says (get o 0) (get o 4) k self test

def total (xs : Term) (of : Term → Term) : Term := fold xs (u256 0) fun x n => matchOpt (add n (of x)) n fun sum => sum
def count (xs : Term) (test : Term → Term) : Term := fold xs (u64 0) fun x n => ite (test x) (matchOpt (add n (u64 1)) n fun m => m) n
def bare (o : Term) : Term := and2 (eq (len (get o 7)) (u64 0)) (not (get o 3))
def isFresh (o : Term) : Term := cases (get o 4) (only 2 0 fun _ => yes)
def change (direction : Nat) (resource : Term) : Term := total deltas fun d =>
  ite (and2 (eq (get (get d 2) 1) resource) (cases (get d 1) (only 2 direction fun _ => yes))) (get (get d 2) 0) (u256 0)
def paidTo (to resource : Term) : Term := total outputs fun o => ite (paysTo o to) (heldOf (get o 7) resource) (u256 0)

/-- The transition's one import, for this very predicate to act on. -/
def theImport (test : Term → Term) : Term :=
  and2 (eq (len imports) (u64 1)) (has (at_ imports (u64 0)) fun x => and2 (eq (get x 7) (const .ctxTarget)) (test x))
def objectIn (x : Term) (test : Term → Term) : Term := cases (get x 3) (only 3 1 test)
/-- What the statements of the transition say, if all of them say the same handover. -/
def said : Term := matchOpt (at_ (const .ctxStatements) (u64 0)) (noneOf handoverTy) fun s =>
  ite (every (const .ctxStatements) fun x => and2 (eq (get x 3) (const (.litBytes32 handoverType))) (eq (get x 1) (get s 1))) (decode handoverTy (get s 1)) (noneOf handoverTy)
def weight (m : Term) : Term := wide (get m 1)
def signedIt (m : Term) : Term := any (const .ctxStatements) fun s => contains (get s 2) (get m 0)
/-- Members of more than two thirds of the weight signed a statement here. -/
def twoThirds (members : Term) : Term := has (mul (total members weight) (u256 2)) fun two =>
  has (mul (total members fun m => ite (signedIt m) (weight m) (u256 0)) (u256 3)) fun three => lt two three
/-- `next` with the handover said here, `otherwise` if none is; one that is not for this contract, or not by those it believes, is refused. -/
def handover (contract trust era otherwise : Term) (next : Term → Term) : Term := matchOpt said otherwise fun h =>
  ite (all [eq (get h 0) contract, eq (get h 1) era, le (get (get h 3) 1) now, eq (digestOf (record namedCommitteeTy [get h 2])) trust, twoThirds (get h 2)]) (next h) (reject 1512)
def stateOf (x : Term) : Term := record stateTy [get x 6, get x 8]
def source (x p : Term) : Term := and2 (eq (get x 5) (get p 3)) (eq (get x 4) (get p 1))
/-- From exactly the state `s`, whoever signed the proof. -/
def fromState (x p s : Term) : Term := and2 (source x p) (eq s (stateOf x))
/-- What the committee believed now signed after `base`, and `base` itself. -/
def known (x p : Term) : Term := and2 (source x p) (or2 (is (get p 0) (stateOf x))
  (and2 (eq (get x 0) (get p 4)) (matchOpt (get p 0) yes fun s => lt (get s 1) (get x 8))))
/-- A state a vault notes is not from the future. -/
def isPast (x : Term) : Term := le (get x 8) now
/-- Whether `s` is a later state than the one noted, or none was. -/
def later (noted s : Term) : Term := matchOpt noted yes fun n => lt (get n 1) (get s 1)
def notEarlier (noted s : Term) : Term := or2 (is noted s) (later noted s)
/-- `q` is what `p` becomes by the handover `h`, whose state is no older than the one noted. -/
def handedOver (h p q : Term) : Term := and2 (notEarlier (get p 0) (get h 3)) (has (add (get p 2) (u64 1)) fun era =>
  eq q (record peerTy [someOf (get h 3), get p 1, era, get p 3, get h 4]))
def handed (i p otherwise : Term) (next : Term → Term) : Term := matchOpt (at_ inputs i) (reject 1501) fun own => handover (get own 3) (get p 4) (get p 2) otherwise next

/-- No output is allocated to an input, so nothing paid here settles what another guard's object owes. -/
def settlesNothing : Term := every outputs fun o => isNone (get o 0)
def deposited (m : Term) : Term := rules [
  (any refs fun r => and2 (eq (get r 3) (get m 3)) (objectSays r 3 fun v => isNone (get v 3)), 1509),
  (and2 settlesNothing (any refs fun r => and2 (eq (get r 3) (get m 3)) (objectSays r 3 fun v => any accounts fun a => all [is (get a 1) (get m 3),
    eq (get a 4) (get v 0), eq (get a 5) (u256 0), eq (get a 3) (get m 0), has (add (get a 0) (get m 0)) fun n => le n (get v 4)])), 1505)]
def burned (m : Term) : Term := rules [(and2 (eq (change 1 (get m 1)) (u256 0)) (eq (change 0 (get m 1)) (get m 0)), 1505)]
def announced (o sound truth : Term) : Term := ite (not (all [bare o, sound, isFresh o])) (reject 1503)
  (ite (eq (count outputs fun x => guardedIn (get x 6) self) (u64 1)) truth (reject 1504))
def goesOn (o : Term) (k : Nat) : Term := cases (get o 4) (only 2 1 fun i => has (at_ inputs i) fun p => objectSays p k fun _ => yes)
def opened (o v : Term) : Term := rules [(all [bare o, lt (u256 0) (get v 4),
  or2 (all [isFresh o, isNone (get v 3), isNone (get (get v 1) 0)]) (goesOn o 3)], 1503)]

def before (v c : Term) : Term := matchOpt (add (get c 0) (get v 5)) yes fun ends => lt now ends
def mayClose (v vault c : Term) : Term := or2
  (all [eq (len imports) (u64 0), eq (get c 1) (get (get v 1) 0),
    any refs fun r => objectSays r 0 fun m => and2 (eq (get m 3) vault) (signedBy (get m 1))])
  (theImport fun x => all [known x (get v 1), isPast x, is (get c 1) (stateOf x),
    cases (get x 3) (only 3 0 fun a => and2 (eq (get a 2) (get v 2)) (signedBy (get a 1)))])
def near (t : Term) : Term := and2 (has (add t (u64 closingSlackMs)) fun l => le now l) (has (add now (u64 closingSlackMs)) fun l => le t l)
def afterShowing (was s : Term) : Term := ite (and2 (later (get was 1) s) (le (get was 0) (get s 1))) (noneOf closingTy)
  (someOf (record closingTy [get was 0, someOf s]))
def shown (v was becomes : Term) : Term :=
  and2 (before v was) (theImport fun x => all [known x (get v 1), isPast x, later (get was 1) (stateOf x), eq becomes (afterShowing was (stateOf x))])
def follows (h v w : Term) : Term := and2 (handedOver h (get v 1) (get w 1)) (matchOpt (get v 3) (isNone (get w 3)) fun was =>
  all [before v was, notEarlier (get was 1) (get h 3), eq (get w 3) (afterShowing was (get h 3))])
/-- What an object becomes: the same under the same guard, but for what `test` allows. -/
def becomes (i : Term) (test : Term → Term → Term) : Term := rules [(has (at_ inputs i) fun own => any outputs fun o =>
  all [cases (get o 4) (only 2 1 fun j => eq j i), eq (get o 6) (get own 4), has (decode bridgeDatumTy (get o 1)) fun d => test own d], 1511)]
def sameTerms (v w : Term) : Term := all [eq (get w 0) (get v 0), eq (get w 2) (get v 2), eq (get w 4) (get v 4), eq (get w 5) (get v 5)]
def vaultStep (own v w : Term) : Term := all [sameTerms v w, eq (get w 1) (get v 1),
  matchOpt (get v 3) (has (get w 3) fun c => and2 (near (get c 0)) (mayClose v (get own 3) c)) fun was => shown v was (get w 3)]
def moves (i v : Term) : Term := handed i (get v 1) (becomes i fun own d => cases d (only 4 3 fun w => vaultStep own v w)) fun h =>
  becomes i fun _ d => cases d (only 4 3 fun w => and2 (sameTerms v w) (follows h v w))
def peerMoves (i p : Term) : Term := handed i p (reject 1511) fun h => becomes i fun _ d => cases d (only 4 2 fun q => handedOver h p q)

/-- `m`, an amount and whom to pay it (at `to`), is paid by this very withdrawal. -/
def exact (v a m : Term) (to : Nat) : List Term := [eq (get m 0) (get a 5), le (get a 5) (paidTo (get m to) (get v 0))]
def isExit (v vault a x : Term) : Term := objectIn x fun o => objectSays o 1 fun m =>
  all ([eq (get m 3) vault, eq (get m 1) (get v 2)] ++ exact v a m 2)
def isClaim (v a x : Term) : Term := cases (get x 3) [
  fun r => all [eq (get r 2) (get v 2), eq (get r 0) (get a 5), signedBy (get r 1)],
  fun o => cases (get o 4) (only 4 2 fun who => and2 (signedBy who) (eq (heldOf (get o 5) (get v 2)) (get a 5))),
  fun _ => no]
/-- The `importId` of version 0 of an object of this ledger. -/
def objectImportId (o : Term) : Term := digestOf (record importIdTy [record importNameTy [
  variant rowNameTy 1 (record objectNameTy [o, u64 0]), const .ctxDomainIdHash, const .ctxLogId]])
def returned (v vault a state : Term) : Term := and2 (eq (len inputs) (u64 1)) (has (at_ inputs (u64 0)) fun o => objectSays o 0 fun m =>
  all ([eq (get m 3) vault] ++ exact v a m 1 ++ [matchOpt state (eq (len imports) (u64 0)) fun s => theImport fun x =>
    and2 (fromState x (get v 1) s) (cases (get x 3) (only 3 2 fun u => and2 (eq (get u 0) (get v 2)) (eq (get u 1) (objectImportId (get o 3)))))]))
def pays (v vault a : Term) : Term := rules [
  (all [eq (get a 4) (get v 0), eq (len deltas) (u64 0),
    every accounts fun x => or2 (eq (get x 5) (u256 0)) (and2 (eq (get x 2) (get a 2)) (eq (get x 4) (get a 4)))], 1501),
  (matchOpt (get v 3) yes fun c => not (before v c), 1510),
  (matchOpt (get v 3) (and2 (eq (len inputs) (u64 0)) (theImport fun x => and2 (known x (get v 1)) (isExit v vault a x))) fun c =>
    ite (eq (len inputs) (u64 0)) (has (get c 1) fun s => theImport fun x => and2 (fromState x (get v 1) s) (or2 (isExit v vault a x) (isClaim v a x)))
      (returned v vault a (get c 1)), 1508)]

def positive (m : Term) : Term := lt (u256 0) (get m 0)
def body : Term :=
  let d := bound 0
  let wrong := fun _ : Term => reject 1501
  -- `TargetView`: Grant, Input, OutputInit, ResourceDelta, Revocation, Withdrawal
  cases (const .ctxTarget) [
    wrong,
    fun i => cases d [
      fun m => rules [(any accounts fun a => and2 (is (get a 1) (get m 3)) (lt (u256 0) (get a 5)), 1501)],
      wrong, peerMoves i, moves i],
    fun i => matchOpt (at_ outputs i) (reject 1501) fun o => cases d [
      fun m => announced o (positive m) (deposited m),
      fun m => announced o (positive m) (burned m),
      fun _ => rules [(and2 (bare o) (goesOn o 2), 1503)],
      opened o],
    wrong, wrong,
    fun i => matchOpt (at_ accounts i) (reject 1501) fun a => matchOpt (get a 1) (reject 1501) fun own => cases d [
      wrong, wrong, wrong, fun v => pays v own a]]

end VaultProgram

def vaultGuard : Program := { datumTy := bridgeDatumTy, redeemerTy := unitTy, body := VaultProgram.body 2 }

end ChronologLedger

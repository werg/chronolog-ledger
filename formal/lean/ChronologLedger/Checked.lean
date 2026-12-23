import ChronologLedger.Vault

/-!
# The guards of a checked vault and of its posts, ordinary programs

`packages/kit/src/checked.ts` and `posts.ts` transcribed. `crl-oracle checked-refs` prints their
references, which `conformance/golden-vectors.test.ts` compares with the kit's, so the programs the
theorems of `CheckedProofs.lean` speak about are the ones the kit ships.

Each names others by reference: posts name the guard of requests and tickets (`notes.ts`), the vault
names that guard and the posts'. Here those references are arguments.
-/

namespace ChronologLedger

open CRL

/-! ## Their data -/

def claimTy : Ty := .record [("count", .u64), ("from", .bytes32), ("fromMs", .u64), ("rules", .bytes32), ("steps", .bytes32), ("throughMs", .u64), ("to", .bytes32), ("toMs", .u64)]
def refusedTy : Ty := .record [("atMs", .u64), ("input", .bytes32), ("root", .bytes32), ("rules", .bytes32)]
def signedTy : Ty := .record [("committee", .bytes32), ("domain", .bytes32), ("log", .bytes32), ("root", .bytes32), ("throughMs", .u64)]
def stepTy : Ty := .record [("claim", claimTy), ("index", .u64)]
def findingTy : Ty := .variant [("Carried", .bytes32), ("Data", claimTy), ("Refused", refusedTy), ("Signed", signedTy), ("Step", stepTy)]

def requestTy : Ty := .record [("atMs", .u64), ("input", .bytes32), ("vault", .bytes32)]
def ticketTy : Ty := .record [("holder", .bytes32), ("vault", .bytes32)]
def notesDatumTy : Ty := .variant [("Request", requestTy), ("Ticket", ticketTy)]

def termsTy : Ty := .record [("answerMs", .u64), ("askMs", .u64), ("asset", .bytes32), ("bond", .u256), ("closeMs", .u64), ("fee", .u256), ("finalMs", .u64),
  ("gate", .option .bytes32), ("includeMs", .u64)]
def awayTy : Ty := .record [("domain", .bytes32), ("era", .u64), ("log", .bytes32), ("rules", .bytes32), ("trust", .bytes32)]
def tipTy : Ty := .record [("clockMs", .u64), ("post", .bytes32), ("root", .bytes32), ("throughMs", .u64)]
def payeeTy : Ty := .variant [("Account", .bytes32), ("Ticket", .bytes32)]
def checkedExitTy : Ty := .record [("amount", .u256), ("claim", .bytes32), ("to", payeeTy), ("vault", .bytes32)]
def checkedVaultTy : Ty := .record [("away", awayTy), ("claim", .bytes32), ("closing", .option .u64), ("founder", .bytes32), ("limit", .u256), ("terms", termsTy), ("tip", .option tipTy)]
def checkedDatumTy : Ty := .variant [("Deposit", depositTy), ("Exit", checkedExitTy), ("Vault", checkedVaultTy)]

def postTy : Ty := .record [("atMs", .u64), ("away", awayTy), ("base", .bytes32), ("by", .bytes32), ("claim", claimTy), ("madeMs", .u64), ("shown", .bool), ("terms", termsTy), ("vault", .bytes32)]
def asksTy : Ty := .variant [("Data", unitTy), ("Omitted", .bytes32), ("Step", .u64)]
def questionTy : Ty := .record [("asks", asksTy), ("atMs", .u64), ("backMs", .u64), ("by", .bytes32), ("post", .bytes32)]
def postsDatumTy : Ty := .variant [("Post", postTy), ("Question", questionTy)]

def objectPrincipalTy : Ty := .record [("chronolog-ledger/object-principal/v1", .bytes32)]

namespace CheckedProgram
open Build VaultProgram

/-! ## What both use -/

def digest (b : ByteArray) : Term := const (.litBytes32 b)
/-- A guarded object's datum is case `k` of the `n` of `ty`, and passes `test`. -/
def inCase (ty : Ty) (n k : Nat) (raw own guard : Term) (test : Term → Term) : Term :=
  and2 (guardedIn own guard) (has (decode ty raw) fun d => cases d (only n k test))
/-- The ledger found this itself: a statement nobody signed. -/
def found (k : Nat) (test : Term → Term) : Term := any (const .ctxStatements) fun s => all [eq (get s 3) (digest findingType), eq (len (get s 2)) (u64 0),
  has (decode findingTy (get s 1)) fun f => cases f (only 5 k test)]
/-- Whether `ms` have gone by since `t`. -/
def passed (t ms : Term) : Term := has (add t ms) fun e => le e now
/-- The object `who` of a list passes `test`. -/
def named (list who : Term) (test : Term → Term) : Term := any list fun o => and2 (eq (get o 3) who) (test o)
/-- Which program guards the vault does not matter to its posts. -/
def vaultIn (raw : Term) (test : Term → Term) : Term := has (decode checkedDatumTy raw) fun d => cases d (only 3 2 test)
def twice (amount : Term) (test : Term → Term) : Term := has (add amount amount) test
def succeeds (o i : Term) : Term := cases (get o 4) (only 2 1 fun j => eq j i)
def principalOf (o : Term) : Term := digestOf (record objectPrincipalTy [o])

/-! ## Posts and questions -/

def postSays (o : Term) (k : Nat) (test : Term → Term) : Term := inCase postsDatumTy 2 k (get o 0) (get o 4) self test
def bonded (o t amount : Term) : Term := and2 (not (get o 3)) (twice amount fun n => eq (heldOf (get o 7) (get t 2)) n)
/-- What input `i` leaves to `who`: at least `amount`. -/
def leaves (i who t amount : Term) : Term := le amount (fold outputs (u256 0) fun o n =>
  ite (and2 (is (get o 0) i) (paysTo o who)) (matchOpt (add n (heldOf (get o 7) (get t 2))) n fun sum => sum) n)
def halves (i who p amount : Term) : Term := and2 (leaves i who (get p 7) amount) (leaves i (principalOf (get p 8)) (get p 7) amount)
def whole (i who t amount : Term) : Term := twice amount fun n => leaves i who t n

def posted (o p : Term) : Term :=
  let c := get p 4
  let t := get p 7
  rules [
    (all [bonded o t (get t 3), near (get p 0), eq (get p 5) (get p 0), not (get p 6), le (get c 5) (get p 0),
      has (add (get c 5) (get t 8)) fun until_ => le (get p 0) until_,
      or2 (lt (u64 0) (get c 0)) (and2 (eq (get c 1) (get c 6)) (eq (get c 2) (get c 7)))], 1601),
    (named refs (get p 8) fun r => vaultIn (get r 0) fun v =>
      let a := get v 0
      all [eq (get v 5) t, eq a (get p 1), eq (get a 3) (get c 3),
        found 3 fun x => all [eq (get x 0) (get a 4), eq (get x 1) (get a 0), eq (get x 2) (get a 2), eq (get x 3) (get c 6), eq (get x 4) (get c 5)],
        or2 (has (get v 6) fun s => all [eq (get s 1) (get p 2), eq (get s 2) (get c 1), eq (get s 0) (get c 2)])
          (named refs (get p 2) fun q => postSays q 0 fun b => all [eq (get b 8) (get p 8), eq (get (get b 4) 6) (get c 1), eq (get (get b 4) 7) (get c 2)])], 1602)]

def isRequest (notesRef : Digest32) (o : Term) (test : Term → Term) : Term := inCase notesDatumTy 2 0 (get o 0) (get o 4) (digest notesRef) test

def asked (notesRef : Digest32) (o q : Term) : Term := and2 (near (get q 1)) (named refs (get q 4) fun r => postSays r 0 fun p =>
  let t := get p 7
  all [bonded o t (get t 5), not (passed (get p 0) (get t 1)), matchOpt (get t 7) yes signedBy,
    has (add (get t 6) (get t 6)) fun ms => has (add (get p 0) ms) fun over => le over (get q 2),
    cases (get q 0) [fun _ => not (get p 6),
      fun input => any refs fun x => isRequest notesRef x fun m => all [eq (get m 2) (get p 8), eq (get m 1) input, has (add (get m 0) (get t 8)) fun due => le due (get p 5)],
      fun i => lt i (get (get p 4) 0)]])

def overdue (q p : Term) : Term := passed (get q 1) (get (get p 7) 0)
def isData (q : Term) : Term := cases (get q 0) (only 3 0 fun _ => yes)
def paid (i q p : Term) : Term := and2 (not (overdue q p)) (halves i (get p 3) p (get (get p 7) 5))
def answered (q p : Term) : Term :=
  let c := get p 4
  cases (get q 0) [fun _ => get p 6,
    fun input => found 2 fun x => all [eq (get x 0) (get c 5), eq (get x 1) input, eq (get x 2) (get c 6), eq (get x 3) (get c 3)],
    fun n => found 4 fun x => all [eq (get x 0) c, eq (get x 1) n]]
def noPosts : Term := every outputs fun o => matchOpt (decode postsDatumTy (get o 1)) yes fun d => cases d [fun _ => no, fun _ => yes]
def settledQuestion (i q : Term) : Term := rules [(or2
  (named refs (get q 4) fun r => postSays r 0 fun p => and2 (paid i q p) (answered q p))
  (or2 (named inputs (get q 4) fun r => postSays r 0 fun p => ite (overdue q p)
      (and2 (whole i (get q 3) (get p 7) (get (get p 7) 5)) noPosts)
      (all [isData q, paid i q p, found 1 fun c => eq c (get p 4)]))
    (and2 (signedBy (get q 3)) (le (get q 2) now))), 1605)]

def asks (own : Term) (test : Term → Term) : Term := any inputs fun x => postSays x 1 fun q => and2 (eq (get q 4) own) (test q)
def stood (own p : Term) : Term := any outputs fun o => and2 (cases (get o 4) (only 2 1 fun j => has (at_ inputs j) fun v => eq (get v 3) (get p 8)))
  (vaultIn (get o 1) fun w => has (get w 6) fun s => eq (get s 1) own)
/-- No vault goes by the post here, whichever it is. -/
def idle (own : Term) : Term := every outputs fun o => matchOpt (decode checkedDatumTy (get o 1)) yes fun d => cases d [fun _ => yes, fun _ => yes, fun w => matchOpt (get w 6) yes fun s => not (eq (get s 1) own)]
def ends (i : Term) : Term := every outputs fun o => cases (get o 4) [fun _ => yes, fun j => not (eq j i)]
/-- The post goes on as it is, but for its time and that all its steps were shown. -/
def shows (i p : Term) : Term := any outputs fun o => all [and2 (guardedIn (get o 6) self) (succeeds o i), bonded o (get p 7) (get (get p 7) 3),
  has (decode postsDatumTy (get o 1)) fun d => cases d (only 2 0 fun n => and2 (near (get n 0)) (all [eq (get n 1) (get p 1), eq (get n 2) (get p 2),
    eq (get n 3) (get p 3), eq (get n 4) (get p 4), eq (get n 5) (get p 5), eq (get n 7) (get p 7), eq (get n 8) (get p 8), eq (get n 0) (get n 0), eq (get n 6) yes]))]
def settledPost (i own p : Term) : Term :=
  let t := get p 7
  rules [(ite (passed (get p 0) (get t 6))
    (and2 (ends i) (or2 (and2 (stood own p) (whole i (get p 3) t (get t 3)))
      (and2 (signedBy (get p 3)) (has (add (get t 6) (get t 0)) fun ms => passed (get p 0) ms))))
    (and2 (idle own) (or2 (and2 (ends i) (asks own fun q => and2 (overdue q p) (halves i (get q 3) p (get t 3))))
      (all [not (get p 6), asks own fun q => and2 (isData q) (not (overdue q p)), shows i p]))), 1606)]

def posts (notesRef : Digest32) : Term :=
  let d := bound 0
  let wrong := fun _ : Term => reject 1600
  cases (const .ctxTarget) [
    wrong,
    fun i => matchOpt (at_ inputs i) (reject 1600) fun o => cases d [settledPost i (get o 3), settledQuestion i],
    fun i => matchOpt (at_ outputs i) (reject 1600) fun o => cases d [
      fun p => ite (isFresh o) (posted o p) (rules [(cases (get o 4) (only 2 1 fun j => has (at_ inputs j) fun b => postSays b 0 fun _ => yes), 1600)]),
      fun q => rules [(isFresh o, 1600), (asked notesRef o q, 1603)]],
    wrong, wrong, wrong]

/-! ## The vault -/

/-- What the first tip names in place of a post. -/
def noPost : Digest32 := ⟨(List.replicate 32 0).toArray⟩
def leastMs : UInt64 := 3600000
def vaultSays (raw own : Term) (k : Nat) (test : Term → Term) : Term := inCase checkedDatumTy 3 k raw own self test
def isPost (postsRef : Digest32) (o : Term) (test : Term → Term) : Term := inCase postsDatumTy 2 0 (get o 0) (get o 4) (digest postsRef) test
def isTicket (notesRef : Digest32) (o : Term) (test : Term → Term) : Term := inCase notesDatumTy 2 1 (get o 0) (get o 4) (digest notesRef) test
/-- The transition's one import, for this very predicate to act on, shown from the last state that stood. -/
def inTip (v : Term) (test : Term → Term) : Term := and2 (eq (len imports) (u64 1)) (has (at_ imports (u64 0)) fun x => all [eq (get x 7) (const .ctxTarget),
  eq (get x 5) (get (get v 0) 2), eq (get x 4) (get (get v 0) 0), has (get v 6) fun s => and2 (eq (get s 2) (get x 6)) (eq (get s 3) (get x 8)), test (get x 3)])

def message (o m truth : Term) : Term := rules [(all [bare o, isFresh o, lt (u256 0) (get m 0), eq (count outputs fun x => guardedIn (get x 6) self) (u64 1)], 1503), (truth, 1505)]
def deposited (m : Term) : Term := and2 settlesNothing (any refs fun r => and2 (eq (get r 3) (get m 3)) (vaultSays (get r 0) (get r 4) 2 fun v => all [isNone (get v 2), not (isNone (get v 6)),
  any accounts fun a => all [is (get a 1) (get m 3), eq (get a 4) (get (get v 5) 2), eq (get a 5) (u256 0), eq (get a 3) (get m 0),
    has (add (get a 0) (get m 0)) fun n => le n (get v 4)]]))
def burned (m : Term) : Term := and2 (eq (change 1 (get m 1)) (u256 0)) (eq (change 0 (get m 1)) (get m 0))
def sum (a b limit : Term) : Term := has (add a b) fun n => le n limit
def opened (o v : Term) : Term :=
  let t := get v 5
  let least := u64 leastMs
  rules [(and2 (bare o) (or2 (cases (get o 4) (only 2 1 fun i => has (at_ inputs i) fun b => vaultSays (get b 0) (get b 4) 2 fun _ => yes))
    (all [isFresh o, lt (u256 0) (get v 4), isNone (get v 2), isNone (get v 6), le least (get t 1), le least (get t 0),
      has (add (get t 0) (get t 0)) fun n => sum n (get t 1) (get t 6), sum (get t 6) (get t 6) (get t 4)])), 1503)]

/-- `w` is `v` in its first `n` fields but for those named, which pass their tests. -/
def changes (n : Nat) (v w : Term) (changed : List (Nat × (Term → Term))) : Term :=
  all ((List.range n).map fun k => match changed.lookup k with | some test => test (get w k) | none => eq (get w k) (get v k))
def closed (v : Term) : Term := has (get v 2) fun c => passed c (get (get v 5) 4)
def stands (postsRef : Digest32) (own v w : Term) : Term := any inputs fun p => isPost postsRef p fun q =>
  let c := get q 4
  all [eq (get q 8) own, eq (get q 7) (get v 5), passed (get q 0) (get (get v 5) 6), eq (get q 1) (get v 0), has (get v 6) fun s => eq (get s 1) (get q 2),
    changes 7 v w [(6, fun x => is x (record tipTy [get c 7, get p 3, get c 6, get c 5])),
      (2, fun x => matchOpt (get v 2) (isNone x) fun since => ite (le since (get c 5)) (isNone x) (is x since))]]
def begins (v w : Term) : Term := all [isNone (get v 6), signedBy (get v 3),
  changes 7 v w [(6, fun x => has x fun s => all [eq (get s 1) (digest noPost), near (get s 3), near (get s 0)])]]
/-- The next committee, by a handover of the one believed; the state it names does not matter here, since a post of it has to stand. -/
def follows (h v w : Term) : Term := and2 (not (closed v)) (changes 7 v w [(0, fun x => changes 5 (get v 0) x [(1, fun n => is (add (get h 1) (u64 1)) n), (4, fun n => eq n (get h 4))])])
def closes (own v w : Term) : Term := all [isNone (get v 2), has (get v 6) fun s => passed (get s 3) (get (get v 5) 4), changes 7 v w [(2, fun x => has x near)],
  or2 (and2 (eq (len imports) (u64 0)) (any refs fun r => vaultSays (get r 0) (get r 4) 0 fun m => and2 (eq (get m 3) own) (signedBy (get m 1))))
    (inTip v fun row => cases row (only 3 0 fun a => and2 (eq (get a 2) (get v 1)) (signedBy (get a 1))))]
def moves (postsRef : Digest32) (own v w : Term) : Term :=
  and2 (not (closed v)) (or2 (begins v w) (or2 (stands postsRef own v w) (closes own v w)))

/-- The same vault under the same guard, but for what `test` allows. -/
def becomes (i own : Term) (test : Term → Term) : Term := rules [(any outputs fun o => all [succeeds o i, eq (get o 6) (get own 4),
  has (decode checkedDatumTy (get o 1)) fun e => cases e (only 3 2 test)], 1511)]

def pays (notesRef : Digest32) (v vault a : Term) : Term :=
  let amount := get a 5
  let asset := get (get v 5) 2
  let gets := fun who : Term => le amount (paidTo who asset)
  let noInputs := eq (len inputs) (u64 0)
  let exit := fun row : Term => cases row (only 3 1 fun o => vaultSays (get o 0) (get o 4) 1 fun m => all [eq (get m 3) vault, eq (get m 1) (get v 1), eq (get m 0) amount,
    cases (get m 2) [fun who => and2 noInputs (gets who),
      fun t => and2 (eq (len inputs) (u64 1)) (has (at_ inputs (u64 0)) fun i => and2 (eq (get i 3) t) (isTicket notesRef i fun k => and2 (eq (get k 1) vault) (gets (get k 0))))]])
  let claimed := fun row : Term => and2 noInputs (cases row [
    fun r => all [eq (get r 2) (get v 1), eq (get r 0) amount, signedBy (get r 1)],
    fun o => cases (get o 4) (only 4 2 fun who => and2 (signedBy who) (eq (heldOf (get o 5) (get v 1)) amount)),
    fun _ => no])
  let returned := and2 (eq (len inputs) (u64 1)) (has (at_ inputs (u64 0)) fun o => vaultSays (get o 0) (get o 4) 0 fun m => all [eq (get m 3) vault, eq (get m 0) amount, gets (get m 1),
    inTip v fun row => cases row (only 3 2 fun u => and2 (eq (get u 0) (get v 1)) (eq (get u 1) (objectImportId (get o 3))))])
  rules [
    (all [eq (get a 4) asset, eq (len deltas) (u64 0), every accounts fun x => or2 (eq (get x 5) (u256 0)) (and2 (eq (get x 2) (get a 2)) (eq (get x 4) (get a 4)))], 1501),
    (or2 (isNone (get v 2)) (closed v), 1510),
    (or2 (inTip v exit) (and2 (closed v) (or2 (inTip v claimed) returned)), 1508)]

def checkedVault (notesRef postsRef : Digest32) : Term :=
  let d := bound 0
  let wrong := fun _ : Term => reject 1501
  cases (const .ctxTarget) [
    wrong,
    fun i => matchOpt (at_ inputs i) (reject 1501) fun own => cases d [
      fun m => rules [(any accounts fun a => and2 (is (get a 1) (get m 3)) (lt (u256 0) (get a 5)), 1501)],
      wrong,
      fun v => handover (get own 3) (get (get v 0) 4) (get (get v 0) 1) (becomes i own fun w => moves postsRef (get own 3) v w) fun h => becomes i own (follows h v)],
    fun i => matchOpt (at_ outputs i) (reject 1501) fun o => cases d [fun m => message o m (deposited m), fun m => message o m (burned m), opened o],
    wrong, wrong,
    fun i => matchOpt (at_ accounts i) (reject 1501) fun a => matchOpt (get a 1) (reject 1501) fun own => cases d [wrong, wrong, fun v => pays notesRef v own a]]

end CheckedProgram

def postsGuard (notesRef : Digest32) : Program := { datumTy := postsDatumTy, redeemerTy := unitTy, body := CheckedProgram.posts notesRef 2 }
def checkedVaultGuard (notesRef postsRef : Digest32) : Program :=
  { datumTy := checkedDatumTy, redeemerTy := unitTy, body := CheckedProgram.checkedVault notesRef postsRef 2 }

end ChronologLedger

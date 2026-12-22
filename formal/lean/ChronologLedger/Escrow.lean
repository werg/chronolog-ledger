import ChronologLedger.CrlEval
import ChronologLedger.Objects

/-!
# Escrow, an ordinary program

The kernel does not know it: this is `packages/kit/src/escrow.ts` transcribed, over a transcription
of the builder that makes it (`packages/kit/src/dsl.ts`). `crl-oracle escrow-ref` prints
`escrow.ref`, which `conformance/transition-parity.test.ts` compares with the kit's `ESCROW_REF`, so
the program the theorems speak about is the one the kit ships.

A buyer locks one asset under an agreement buyer and seller signed. Until the deadline the buyer or
the agreement's arbiter releases it to the seller; from the deadline on, or whenever the seller
signs, it returns to the buyer. Each escrow is settled by the outputs allocated to it.
-/

namespace ChronologLedger

open CRL

/-! ## The builder -/

namespace Build

/-- A term under a number of binders: binders are functions, indices are computed. -/
abbrev Term := Nat → Expr

/-- The variable a binder introduces at scope `depth`. -/
def bound (depth : Nat) : Term := fun s => .var (s - 1 - depth)
def get (t : Term) (i : Nat) : Term := fun s => .getField (t s) i
def eq (a b : Term) : Term := fun s => .eq (a s) (b s)
def lt (a b : Term) : Term := fun s => .lt (a s) (b s)
def le (a b : Term) : Term := fun s => .le (a s) (b s)
def not (a : Term) : Term := fun s => .not (a s)
def and2 (a b : Term) : Term := fun s => .and (a s) (b s)
def or2 (a b : Term) : Term := fun s => .or (a s) (b s)
def yes : Term := fun _ => .litBool true
def no : Term := fun _ => .litBool false
def u64 (n : UInt64) : Term := fun _ => .litU64 n
def const (e : Expr) : Term := fun _ => e
def all : List Term → Term
  | [] => yes
  | [x] => x
  | x :: xs => and2 x (all xs)
def matchOpt (t none : Term) (some : Term → Term) : Term := fun s => .matchOption (t s) (none s) (some (bound s) (s + 1))
def has (t : Term) (test : Term → Term) : Term := matchOpt t no test
def is (t v : Term) : Term := has t fun x => eq x v
/-- One arm per case, in the variant's order. -/
def cases (t : Term) (arms : List (Term → Term)) : Term :=
  fun s => .matchVariant (t s) (arms.map fun arm => arm (bound s) (s + 1))
def len (v : Term) : Term := fun s => .vecLen (v s)
def at_ (v i : Term) : Term := fun s => .vecGet (v s) (i s)
def fold (v init : Term) (step : Term → Term → Term) : Term :=
  fun s => .fold (v s) (init s) (step (bound (s + 1)) (bound s) (s + 2))
def any (v : Term) (test : Term → Term) : Term := fold v no fun x found => or2 found (test x)
def every (v : Term) (test : Term → Term) : Term := fold v yes fun x held => and2 held (test x)
def contains (v x : Term) : Term := any v fun y => eq y x
def decode (t : Ty) (raw : Term) : Term := fun s => .decodeDatum t (raw s)
def reject (code : UInt32) : Term := const (.reject code)
/-- Accept when every rule holds; otherwise refuse with the first broken rule's code. -/
def rules : List (Term × UInt32) → Term
  | [] => const .accept
  | (c, code) :: rest => fun s => .ite (c s) (rules rest s) (.reject code)

def signedBy (p : Term) : Term := contains (const .ctxSigners) p
/-- `p` signed, or someone used an `ActCap` that `p` granted for `scope` on this target and amount. -/
def actsFor (p : Term) (scope : String) (amount agreement : Term) : Term :=
  or2 (signedBy p) (any (const .ctxActs) fun a => all [eq (get a 2) p, eq (get a 4) (const (.litBytes scope.toUTF8 64)),
    eq (get a 5) (const .ctxTarget), eq (get a 0) amount, matchOpt (get a 1) yes fun d => eq d agreement])
/-- An output belongs to `owner` alone and carries no capability. -/
def paysTo (o owner : Term) : Term :=
  and2 (not (get o 3)) (cases (get o 6) [fun _ => no, fun _ => no, fun p => eq p owner, fun _ => no])
/-- An output holds exactly one resource entry, `asset`. -/
def holdsExactly (o asset : Term) : Term := and2 (eq (len (get o 7)) (u64 1)) (is (at_ (get o 7) (u64 0)) asset)
/-- At least one output is allocated to input `i`, and every one that is passes `test`. -/
def allocated (i : Term) (test : Term → Term) : Term :=
  and2 (any (const .ctxOutputs) fun o => is (get o 0) i) (every (const .ctxOutputs) fun o => or2 (not (is (get o 0) i)) (test o))

end Build

/-! ## The program -/

def escrowAgreementType : Digest32 := statementType "chronolog-ledger/kit/escrow/agreement/v1"
def escrowReleaseScope : String := "escrow.release"

def escrowDatumTy : Ty := .record [("agreement", .bytes32), ("arbiter", .option .bytes32), ("asset", resourceTy),
  ("buyer", .bytes32), ("deadlineMs", .u64), ("seller", .bytes32)]
def escrowAgreementTy : Ty := .record [("arbiter", .option .bytes32), ("asset", resourceTy), ("buyer", .bytes32),
  ("deadlineMs", .u64), ("documentDigest", .bytes32), ("seller", .bytes32)]
def escrowRedeemerTy : Ty := .variant [("Lock", unitTy), ("Refund", unitTy), ("Release", unitTy)]

namespace EscrowProgram
open Build

def agreed (d : Term) : Term := any (const .ctxStatements) fun s => all [eq (get s 0) (get d 0),
  eq (get s 3) (const (.litBytes32 escrowAgreementType)), contains (get s 2) (get d 3), contains (get s 2) (get d 5),
  has (decode escrowAgreementTy (get s 1)) fun a => all [eq (get a 0) (get d 1), eq (get a 1) (get d 2),
    eq (get a 2) (get d 3), eq (get a 3) (get d 4), eq (get a 5) (get d 5)]]

/-- The outputs allocated to input `i` each pay `who` (a field of the datum) exactly the asset. -/
def pays (d i : Term) (who : Nat) : Term := allocated i fun o => and2 (paysTo o (get d who)) (holdsExactly o (get d 2))

def lock (d i : Term) : Term := rules [
  (all [not (eq (get (get d 2) 0) (const (.litU256 0))), not (eq (get d 3) (get d 5)),
    lt (const .ctxEffectiveTimeMs) (get d 4), signedBy (get d 3)], 1002),
  (agreed d, 1003),
  (has (at_ (const .ctxOutputs) i) fun o => all [not (get o 3), holdsExactly o (get d 2),
    cases (get o 6) [fun _ => no, fun _ => no, fun _ => no, fun _ => eq (get o 8) (u64 0)]], 1004)]

def release (d i : Term) : Term := rules [
  (lt (const .ctxEffectiveTimeMs) (get d 4), 1005),
  (or2 (signedBy (get d 3)) (has (get d 1) fun a => actsFor a escrowReleaseScope (get (get d 2) 0) (get d 0)), 1006),
  (pays d i 5, 1008)]

def refund (d i : Term) : Term := rules [
  (or2 (le (get d 4) (const .ctxEffectiveTimeMs)) (signedBy (get d 5)), 1007),
  (pays d i 3, 1008)]

def body : Term :=
  let d := bound 0
  let wrong := fun _ : Term => reject 1001
  -- `TargetView`: Grant, Input, OutputInit, ResourceDelta, Revocation, Withdrawal
  cases (bound 1) [
    fun _ => cases (const .ctxTarget) [wrong, wrong, lock d, wrong, wrong, wrong],
    fun _ => cases (const .ctxTarget) [wrong, refund d, wrong, wrong, wrong, wrong],
    fun _ => cases (const .ctxTarget) [wrong, release d, wrong, wrong, wrong, wrong]]

end EscrowProgram

def escrow : Program := { datumTy := escrowDatumTy, redeemerTy := escrowRedeemerTy, body := EscrowProgram.body 2 }

end ChronologLedger

import ChronologLedger.Treasury

/-!
# An office, an ordinary program

`packages/kit/src/office.ts` transcribed. `crl-oracle office-ref` prints its reference, which
`conformance/golden-vectors.test.ts` compares with the kit's `OFFICE_REF`, so the program the theorem of
`OfficeProofs.lean` speaks about is the one the kit ships.

An office is a treasury whose members are whoever has a role on the log when the transition is made.
So many of them must have signed the transition or approved its plan, each counted once.
-/

namespace ChronologLedger

open CRL

def officeDatumTy : Ty := .record [("role", .bytes 64), ("threshold", .u64)]

namespace OfficeProgram
open Build TreasuryProgram

def hasRoleOf (who role : Term) : Term := fun s => .ctxHasCap (who s) (role s)
/-- `s` is one person's approval of this very plan. -/
def approval (s : Term) : Term := all [eq (get s 3) (const (.litBytes32 treasuryApprovalType)), eq (len (get s 2)) (u64 1),
  has (decode approvalTy (get s 1)) fun a => eq (get a 0) (const .ctxPlanId)]
def signerOf (s : Term) : Term := at_ (get s 2) (u64 0)
def countFrom (among start : Term) (test : Term → Term) : Term := fold among start fun x n => ite (test x) (matchOpt (add n (u64 1)) n fun m => m) n
/-- `s` approves for someone who has the role and did not sign the transition itself. -/
def approved (d s : Term) : Term := and2 (approval s) (has (signerOf s) fun who => and2 (hasRoleOf who (get d 0)) (not (signedBy who)))

def body : Term :=
  let agreed := fun _ : Term => rules [
    (every (const .ctxStatements) fun s => or2 (not (approval s))
      (eq (countFrom (const .ctxStatements) (u64 0) fun t => and2 (approval t) (eq (signerOf t) (signerOf s))) (u64 1)), 1322),
    (le (get (bound 0) 1) (countFrom (const .ctxStatements) (countFrom (const .ctxSigners) (u64 0) fun who => hasRoleOf who (get (bound 0) 0)) (approved (bound 0))), 1323)]
  let wrong := fun _ : Term => reject 1321
  cases (const .ctxTarget) [agreed, agreed, wrong, wrong, agreed, agreed]

end OfficeProgram

def office : Program := { datumTy := officeDatumTy, redeemerTy := unitTy, body := OfficeProgram.body 2 }

end ChronologLedger

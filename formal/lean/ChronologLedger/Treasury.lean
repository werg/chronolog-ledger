import ChronologLedger.Vesting

/-!
# Treasuries and motions, two ordinary programs

`packages/kit/src/treasury.ts` transcribed. `crl-oracle treasury-ref` and `motion-ref` print their
references, which `conformance/golden-vectors.test.ts` compares with the kit's, so the programs the
theorems of `TreasuryProofs.lean` speak about are the ones the kit ships.

A treasury is spent, and acted for, when members of enough weight signed the transition or approved its
plan apart. A motion holds money for someone until members of enough weight consent, or it goes back.
-/

namespace ChronologLedger

open CRL

def memberTy : Ty := .record [("weight", .u64), ("who", .bytes32)]
def membersTy : Ty := .vec memberTy 16
def treasuryApprovalType : Digest32 := statementType "chronolog-ledger/kit/treasury/approval/v1"
def approvalTy : Ty := .record [("plan", .bytes32)]
def treasuryDatumTy : Ty := .record [("members", membersTy), ("threshold", .u64)]
def motionConsentType : Digest32 := statementType "chronolog-ledger/kit/motion/consent/v1"
def consentTy : Ty := .record [("motion", .bytes32), ("version", .u64)]
def motionDatumTy : Ty := .record [("closesMs", .u64), ("members", membersTy), ("payee", .bytes32), ("returnTo", .bytes32), ("threshold", .u64)]
def motionRedeemerTy : Ty := .variant [("Carry", unitTy), ("Return", unitTy)]

namespace TreasuryProgram
open Build

/-- The weight of the members `test` holds for. -/
def weigh (members : Term) (test : Term → Term) : Term := fold members (u64 0) fun m sum =>
  ite (test (get m 1)) (matchOpt (add sum (get m 0)) sum fun x => x) sum
/-- Whether a statement of type `kind` that `who` signed says something `test` holds for. -/
def states (kind : Digest32) (ty : Ty) (who : Term) (test : Term → Term) : Term := any (const .ctxStatements) fun s =>
  all [eq (get s 3) (const (.litBytes32 kind)), contains (get s 2) who, has (decode ty (get s 1)) test]
def approvedBy (who : Term) : Term := states treasuryApprovalType approvalTy who fun a => eq (get a 0) (const .ctxPlanId)

def treasuryBody : Term :=
  let agreed := fun _ : Term => rules [(le (get (bound 0) 1) (weigh (get (bound 0) 0) fun who => or2 (signedBy who) (approvedBy who)), 1302)]
  let wrong := fun _ : Term => reject 1301
  cases (const .ctxTarget) [agreed, agreed, wrong, wrong, agreed, agreed]

/-- All the motion holds goes to `who`, a field of the datum, in one output. -/
def paysAll (d i : Term) (who : Nat) : Term := has (at_ inputs i) fun m =>
  allocated i fun o => and2 (paysTo o (get d who)) (eq (get o 7) (get m 6))
def consents (m who : Term) : Term := states motionConsentType consentTy who fun c => and2 (eq (get c 0) (get m 3)) (eq (get c 1) (get m 7))

def carry (d i : Term) : Term := rules [(lt now (get d 0), 1312),
  (has (at_ inputs i) fun m => le (get d 4) (weigh (get d 1) fun who => or2 (signedBy who) (consents m who)), 1313), (paysAll d i 2, 1314)]
def giveBack (d i : Term) : Term := rules [(or2 (le (get d 0) now) (signedBy (get d 2)), 1315), (paysAll d i 3, 1314)]

def motionBody : Term :=
  let wrong := fun _ : Term => reject 1311
  cases (const .ctxTarget) [wrong, fun i => cases (bound 1) [fun _ => carry (bound 0) i, fun _ => giveBack (bound 0) i], wrong, wrong, wrong, wrong]

end TreasuryProgram

def treasury : Program := { datumTy := treasuryDatumTy, redeemerTy := unitTy, body := TreasuryProgram.treasuryBody 2 }
def motion : Program := { datumTy := motionDatumTy, redeemerTy := motionRedeemerTy, body := TreasuryProgram.motionBody 2 }

end ChronologLedger

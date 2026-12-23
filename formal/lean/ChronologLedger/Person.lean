import ChronologLedger.Treasury

/-!
# A person's account, an ordinary program

`packages/kit/src/person.ts` transcribed. `crl-oracle person-ref` prints its reference, which
`conformance/golden-vectors.test.ts` compares with the kit's `PERSON_REF`, so the program the theorems of
`PersonProofs.lean` speak about is the one the kit ships.

One account for a person with several devices. Any device pays from it and adds devices. Every other
change waits for as long as the terms say, and any device or the people chosen for recovery can stop
it; a device and those people together change anything at once.
-/

namespace ChronologLedger

open CRL

def personRulesTy : Ty := .record [("devices", .vec .bytes32 16), ("members", membersTy), ("threshold", .u64), ("waitMs", .u64)]
def pendingTy : Ty := .record [("readyAtMs", .u64), ("rules", personRulesTy)]
def personDatumTy : Ty := .record [("pending", .option pendingTy), ("rules", personRulesTy)]
def personRedeemerTy : Ty := .variant [("Add", unitTy), ("Change", unitTy), ("Finish", unitTy), ("Propose", unitTy), ("Stop", unitTy), ("Use", unitTy)]

namespace PersonProgram
open Build TreasuryProgram

/-- Input `i` goes on under the same guard with a datum that passes `test`, and holds what it held unless `spends`. -/
def goesOn (i : Term) (test : Term → Term) (spends : Term := no) : Term := has (at_ inputs i) fun m => any outputs fun o => all [
  cases (get o 4) [fun _ => no, fun j => eq j i], eq (get o 6) (get m 4), or2 spends (eq (get o 7) (get m 6)), eq (get o 3) (get m 2),
  has (decode personDatumTy (get o 1)) test]
def agrees (who : Term) : Term := or2 (signedBy who) (approvedBy who)
def device (d : Term) : Term := any (get (get d 1) 0) agrees
def chosen (d : Term) : Term := le (get (get d 1) 2) (weigh (get (get d 1) 1) agrees)
def someone (r : Term) : Term := any (get r 0) fun _ => yes
def settled (n : Term) : Term := isNone (get n 0)
def kept (d n : Term) : Term := eq (get n 1) (get d 1)

def use (d i : Term) : Term := rules [(device d, 1332), (goesOn i (fun n => eq n d) yes, 1335)]
def add (d i : Term) : Term := rules [(device d, 1332), (goesOn i fun n => all [eq (get n 0) (get d 0), eq (get (get n 1) 1) (get (get d 1) 1),
  eq (get (get n 1) 2) (get (get d 1) 2), eq (get (get n 1) 3) (get (get d 1) 3), every (get (get d 1) 0) fun x => contains (get (get n 1) 0) x], 1335)]
def propose (d i : Term) : Term := rules [(or2 (device d) (chosen d), 1333),
  (goesOn i fun n => and2 (kept d n) (has (get n 0) fun p => someone (get p 1)), 1335),
  (goesOn i fun n => has (get n 0) fun p => has (Build.add now (get (get d 1) 3)) fun t => le t (get p 0), 1334)]
def stop (d i : Term) : Term := rules [(or2 (device d) (chosen d), 1333), (goesOn i fun n => and2 (kept d n) (settled n), 1335)]
def change (d i : Term) : Term := rules [(device d, 1332), (chosen d, 1333), (goesOn i fun n => and2 (settled n) (someone (get n 1)), 1335)]
def finish (d i : Term) : Term := rules [(has (get d 0) fun p => le (get p 0) now, 1334),
  (goesOn i fun n => and2 (settled n) (has (get d 0) fun p => eq (get p 1) (get n 1)), 1335)]

def body : Term :=
  let wrong := fun _ : Term => reject 1331
  let named := fun _ : Term => cases (bound 1) [wrong, wrong, wrong, wrong, wrong, fun _ => rules [(device (bound 0), 1332)]]
  cases (const .ctxTarget) [named, fun i => cases (bound 1) [fun _ => add (bound 0) i, fun _ => change (bound 0) i, fun _ => finish (bound 0) i,
    fun _ => propose (bound 0) i, fun _ => stop (bound 0) i, fun _ => use (bound 0) i], wrong, wrong, named, named]

end PersonProgram

def person : Program := { datumTy := personDatumTy, redeemerTy := personRedeemerTy, body := PersonProgram.body 2 }

end ChronologLedger

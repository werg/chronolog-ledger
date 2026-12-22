import ChronologLedger.Vault

/-!
# Vesting, an ordinary program

`packages/kit/src/vesting.ts` transcribed. `crl-oracle vesting-ref` prints `vesting.ref`, which
`conformance/golden-vectors.test.ts` compares with the kit's `VESTING_REF`, so the program the
theorems of `VestingProofs.lean` speak about is the one the kit ships.

An amount becomes the beneficiary's over time. The beneficiary claims what has vested and leaves the
rest under the same terms. A canceller, if the terms name one, may stop it, and pays out what has
vested by then.
-/

namespace ChronologLedger

open CRL

namespace Build

/-- Checked: none below zero. -/
def sub (a b : Term) : Term := fun s => .subChecked (a s) (b s)
/-- `a * b / d` over the exact product, rounded down: none when `d` is 0 or the result does not fit. -/
def mulDiv (a b d : Term) : Term := fun s => .mulDivFloor (a s) (b s) (d s)
def wide (a : Term) : Term := fun s => .widenU64ToU256 (a s)
/-- Evaluate once and use the value under `body`. -/
def letIn (a : Term) (body : Term → Term) : Term := fun s => .letBind (a s) (body (bound s) (s + 1))
/-- Whether output `o` continues input `i` under the same guard and terms, with one asset and no capability. -/
def continues (o i : Term) : Term := all [not (get o 3), eq (len (get o 7)) (u64 1), cases (get o 4) [fun _ => no, fun j => eq j i],
  has (at_ inputs i) fun x => and2 (eq (get x 4) (get o 6)) (eq (get x 1) (get o 2))]

end Build

def vestingDatumTy : Ty := .record [("beneficiary", .bytes32), ("canceller", .option .bytes32), ("cliffMs", .u64), ("endMs", .u64),
  ("resourceId", .bytes32), ("startMs", .u64), ("total", .u256)]
def vestingRedeemerTy : Ty := .variant [("Cancel", unitTy), ("Claim", unitTy)]

namespace VestingProgram
open Build

def unvested (d : Term) : Term := ite (le (get d 3) now) (u256 0) (ite (lt now (get d 2)) (get d 6)
  (matchOpt (sub now (get d 5)) (get d 6) fun gone => matchOpt (sub (get d 3) (get d 5)) (get d 6) fun span =>
    matchOpt (mulDiv (get d 6) (wide gone) (wide span)) (get d 6) fun vested => matchOpt (sub (get d 6) vested) (u256 0) fun rest => rest))

def claim (d i : Term) : Term := rules [(signedBy (get d 0), 1202),
  (letIn (unvested d) fun rest => or2 (eq rest (u256 0)) (any outputs fun o => and2 (continues o i) (le rest (heldOf (get o 7) (get d 4)))), 1203)]

def cancel (d i : Term) : Term := rules [(has (get d 1) signedBy, 1204),
  (has (at_ inputs i) fun x => matchOpt (sub (heldOf (get x 6) (get d 4)) (unvested d)) yes fun due => or2 (eq due (u256 0))
    (and2 (allocated i fun o => paysTo o (get d 0)) (any outputs fun o => and2 (is (get o 0) i) (le due (heldOf (get o 7) (get d 4))))), 1205)]

def body : Term :=
  let wrong := fun _ : Term => reject 1201
  cases (const .ctxTarget) [wrong, fun i => cases (bound 1) [fun _ => cancel (bound 0) i, fun _ => claim (bound 0) i], wrong, wrong, wrong, wrong]

end VestingProgram

def vesting : Program := { datumTy := vestingDatumTy, redeemerTy := vestingRedeemerTy, body := VestingProgram.body 2 }

end ChronologLedger

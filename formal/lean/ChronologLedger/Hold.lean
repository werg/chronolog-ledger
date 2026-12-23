import ChronologLedger.Treasury

/-!
# A hold, an ordinary program

The `hold` program of `packages/kit/src/accounts.ts` transcribed. `crl-oracle hold-ref` prints its
reference, which `conformance/golden-vectors.test.ts` compares with the kit's `HOLD_REF`, so the program
the theorem of `HoldProofs.lean` speaks about is the one the kit ships.

An amount is set aside for a payee until it expires. Until then only the payee decides what becomes of
it; after that anyone may return all of it to the payer, and nothing else can happen to it. The program
does not read `reference`, which tells the payee what the amount is for.
-/

namespace ChronologLedger

open CRL

def holdDatumTy : Ty := .record [("expiresMs", .u64), ("payee", .bytes32), ("payer", .bytes32),
  ("reference", .option .bytes32)]

namespace HoldProgram
open Build TreasuryProgram

def settle (d i : Term) : Term := ite (lt now (get d 0)) (rules [(signedBy (get d 1), 1102)]) (rules [(paysAll d i 2, 1103)])
def body : Term :=
  let wrong := fun _ : Term => reject 1101
  cases (const .ctxTarget) [wrong, fun i => settle (bound 0) i, wrong, wrong, wrong, wrong]

end HoldProgram

def hold : Program := { datumTy := holdDatumTy, redeemerTy := unitTy, body := HoldProgram.body 2 }

end ChronologLedger

import ChronologLedger.Vesting

/-!
# Offers and orders, two ordinary programs

`packages/kit/src/offers.ts` transcribed. `crl-oracle offer-ref` and `order-ref` print their
references, which `conformance/golden-vectors.test.ts` compares with the kit's, so the programs the
theorems of `OfferProofs.lean` speak about are the ones the kit ships.

In an offer goods wait for whoever pays the maker the price. An order sells an amount at a rate, whole
or in parts, what is unsold staying on offer. Both are open until they expire, and their maker may
take back what is left at any time.
-/

namespace ChronologLedger

open CRL

def offerRedeemerTy : Ty := .variant [("Take", unitTy), ("Withdraw", unitTy)]
def offerDatumTy : Ty := .record [("expiresMs", .u64), ("maker", .bytes32), ("price", resourceTy)]
def orderDatumTy : Ty := .record [("den", .u256), ("expiresMs", .u64), ("maker", .bytes32), ("num", .u256), ("payIn", .bytes32), ("sells", .bytes32)]

namespace OfferProgram
open Build

/-- Taken before it expires, on `take`'s terms, or withdrawn by its maker. -/
def guard (expires maker : Term) (take : Term → Term) : Term :=
  let wrong := fun _ : Term => reject 1401
  cases (const .ctxTarget) [wrong, fun i => cases (bound 1) [fun _ => ite (lt now expires) (take i) (reject 1402),
    fun _ => rules [(signedBy maker, 1404)]], wrong, wrong, wrong, wrong]

def takeOffer (d i : Term) : Term := rules [(allocated i fun o => and2 (paysTo o (get d 1)) (holdsExactly o (get d 2)), 1403)]
def offerBody : Term := guard (get (bound 0) 0) (get (bound 0) 1) (takeOffer (bound 0))

/-- What stays on offer: what the output that continues input `i` holds. -/
def unsold (d i : Term) : Term := fold outputs (u256 0) fun o n => ite (continues o i) (heldOf (get o 7) (get d 5)) n
/-- An output allocated to input `i` pays the maker alone at least what `sold` costs. -/
def covers (d i sold : Term) : Term := any outputs fun o => all [is (get o 0) i, paysTo o (get d 2),
  has (mulDiv (heldOf (get o 7) (get d 4)) (get d 0) (get d 3)) fun paidFor => le sold paidFor]
def takeOrder (d i : Term) : Term := matchOpt (at_ inputs i) (reject 1401) fun x =>
  matchOpt (sub (heldOf (get x 6) (get d 5)) (unsold d i)) (reject 1405) fun sold => rules [(lt (u256 0) sold, 1405), (covers d i sold, 1403)]
def orderBody : Term := guard (get (bound 0) 1) (get (bound 0) 2) (takeOrder (bound 0))

end OfferProgram

def offer : Program := { datumTy := offerDatumTy, redeemerTy := offerRedeemerTy, body := OfferProgram.offerBody 2 }
def order : Program := { datumTy := orderDatumTy, redeemerTy := offerRedeemerTy, body := OfferProgram.orderBody 2 }

end ChronologLedger

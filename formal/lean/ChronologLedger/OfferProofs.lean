import ChronologLedger.TreasuryProofs
import ChronologLedger.Offers

/-!
# What offers and orders guarantee

For every accepted transition that consumes one, whatever else it does. The maker signed, or it was
taken before it expired and the maker was paid: for an offer its price exactly (`offer_pays`), for an
order at least what the part that was sold costs at its rate, the rest staying on offer under the same
terms (`order_pays`).

A payment counts for the one input it is allocated to, so two offers of one maker taken together are
paid twice.
-/

namespace ChronologLedger

open CRL Build Bridge Kit

/-! ## The terms -/

/-- One resource entry: so much of a fungible resource, or these units of another. -/
structure Price where
  asset : ResourceId
  amount : Nat
  units : List Digest32
def Price.Is (p : Price) (x : Val) : Prop := FieldIs x "amount" (AmountIs p.amount) ∧ FieldIs x "resourceId" (BytesIs p.asset) ∧
  FieldIs x "units" fun y => y = byteStrings p.units

structure Offer where
  maker : PrincipalId
  price : Price
  expiresMs : Nat
def Offer.Is (o : Offer) (x : Val) : Prop := FieldIs x "maker" (BytesIs o.maker) ∧ FieldIs x "price" o.price.Is ∧ FieldIs x "expiresMs" (NatIs o.expiresMs)

/-- `num` of `payIn` for every `den` of `sells`. -/
structure Order where
  maker : PrincipalId
  sells : ResourceId
  payIn : ResourceId
  num : Nat
  den : Nat
  expiresMs : Nat
def Order.Is (o : Order) (x : Val) : Prop := FieldIs x "maker" (BytesIs o.maker) ∧ FieldIs x "sells" (BytesIs o.sells) ∧ FieldIs x "payIn" (BytesIs o.payIn) ∧
  FieldIs x "num" (AmountIs o.num) ∧ FieldIs x "den" (AmountIs o.den) ∧ FieldIs x "expiresMs" (NatIs o.expiresMs)

theorem read_units {d n : Nat} {x : Val} (h : conformsAt (d+2) (.vec .bytes32 n) x = true) : ∃ us : List Digest32, x = byteStrings us := by
  cases x with
  | array xs =>
    have each := (conforms_each h).2
    clear h
    suffices ∃ us : List Digest32, xs = us.map .bytes by obtain ⟨us, e⟩ := this; exact ⟨us, by rw [e]; rfl⟩
    induction xs with
    | nil => exact ⟨[], rfl⟩
    | cons y ys ih =>
      obtain ⟨b, hb⟩ := read_bytes (each y List.mem_cons_self)
      obtain ⟨us, e⟩ := ih fun z hz => each z (List.mem_cons_of_mem _ hz)
      exact ⟨b :: us, by rw [e, show y = .bytes b from hb]; rfl⟩
  | _ => simp [conformsAt] at h

theorem Price.read {d : Nat} {x : Val} (h : conformsAt (d+3) resourceTy x = true) : ∃ p : Price, p.Is x := by
  obtain ⟨n, hn⟩ := read_field h (name := "amount") (t := .u256) (by simp) read_amount
  obtain ⟨r, hr⟩ := read_field h (name := "resourceId") (t := .bytes32) (by simp) read_bytes
  obtain ⟨us, hu⟩ := read_field h (name := "units") (t := .vec .bytes32 16) (P := fun (us : List Digest32) y => y = byteStrings us) (by simp) read_units
  exact ⟨⟨r, n, us⟩, hn, hr, hu⟩

theorem Offer.read {d : Nat} {x : Val} (h : conformsAt (d+4) offerDatumTy x = true) : ∃ o : Offer, o.Is x := by
  obtain ⟨m, hm⟩ := read_field h (name := "maker") (t := .bytes32) (by simp) read_bytes
  obtain ⟨p, hp⟩ := read_field h (name := "price") (t := resourceTy) (by simp) Price.read
  obtain ⟨e, he⟩ := read_field h (name := "expiresMs") (t := .u64) (by simp) read_nat
  exact ⟨⟨m, p, e⟩, hm, hp, he⟩

theorem Order.read {d : Nat} {x : Val} (h : conformsAt (d+3) orderDatumTy x = true) : ∃ o : Order, o.Is x := by
  obtain ⟨m, hm⟩ := read_field h (name := "maker") (t := .bytes32) (by simp) read_bytes
  obtain ⟨s, hs⟩ := read_field h (name := "sells") (t := .bytes32) (by simp) read_bytes
  obtain ⟨p, hp⟩ := read_field h (name := "payIn") (t := .bytes32) (by simp) read_bytes
  obtain ⟨n, hn⟩ := read_field h (name := "num") (t := .u256) (by simp) read_amount
  obtain ⟨k, hk⟩ := read_field h (name := "den") (t := .u256) (by simp) read_amount
  obtain ⟨e, he⟩ := read_field h (name := "expiresMs") (t := .u64) (by simp) read_nat
  exact ⟨⟨m, s, p, n, k, e⟩, hm, hs, hp, hn, hk, he⟩

namespace OfferProgram
open TreasuryProgram (shown)

/-- Taken before it expired, its price paid: an output is allocated to it, and every one that is belongs
    to the maker alone, carries no capability and holds the price and nothing else. -/
def OfferPaid (t : CheckedTx) (i : Nat) (v : Offer) : Prop := t.effectiveTimeMs < v.expiresMs ∧
  (∃ p ∈ t.loaded.outputs.zip t.body.proposedOutputs, p.2.allocatedTo = some i) ∧
  ∀ p ∈ t.loaded.outputs.zip t.body.proposedOutputs, p.2.allocatedTo = some i →
    p.1.ownership = .ownedByPrincipal v.maker ∧ p.1.capability = none ∧ p.1.resources.map shown = [(v.price.asset, v.price.amount, v.price.units)]

/-- Taken before it expired: `sold` of what it held was sold, and `left` stays on offer under the same
    guard and terms. An output allocated to it belongs to the maker alone, carries no capability and
    holds at least `sold * num / den` of what the maker asks for, nothing rounded in the taker's favour. -/
def OrderPaid (t : CheckedTx) (i : Nat) (own : VersionedObject) (v : Order) : Prop := t.effectiveTimeMs < v.expiresMs ∧
  ∃ sold left, 0 < sold ∧ sold + left = quantityOf v.sells own.resources ∧ (left = 0 ∨ Stays t i own v.sells left) ∧
    0 < v.num ∧ ∃ p ∈ t.loaded.outputs.zip t.body.proposedOutputs, p.2.allocatedTo = some i ∧ p.1.ownership = .ownedByPrincipal v.maker ∧
      p.1.capability = none ∧ sold * v.num ≤ quantityOf v.payIn p.1.resources * v.den

section rules
variable {ctx : TransitionContext} {red : Ty} {Δ : Scope} {a b d it : Term} {dv w : Val} {t : CheckedTx} {place : PredicateTarget} {ref : Digest32}

theorem is_price {n : Nat} {e : ResourceEntry} {p : Price} {x : Val} (small : e.quantity < 2 ^ 256) (is : p.Is x)
    (h : valEq (n + 3) (entryView e) x = true) : shown e = (p.asset, p.amount, p.units) := by
  obtain ⟨⟨_, ha, ab, rfl, amount⟩, ⟨_, hr, rfl⟩, ⟨_, hu, rfl⟩⟩ := is
  obtain ⟨x1, h1, sameId⟩ := valEq_look h (name := "resourceId") (a := .bytes e.resourceId) (by simp [entryView, fields, CborVal.field?])
  obtain ⟨x2, h2, sameAmount⟩ := valEq_look h (name := "amount") (a := amountBytes e.quantity) (by simp [entryView, fields, CborVal.field?])
  obtain ⟨x3, h3, sameUnits⟩ := valEq_look h (name := "units") (a := byteStrings e.unitIds) (by simp [entryView, fields, CborVal.field?])
  rw [hr] at h1; rw [ha] at h2; rw [hu] at h3
  cases h1; cases h2; cases h3
  have i := valEq_bytes sameId
  have q := valEq_bytes (x := bigEndian 32 e.quantity) sameAmount
  have u := valEq_byteStrings sameUnits
  simp only [CborVal.bytes.injEq] at i q
  have q : p.amount = e.quantity := by rw [← amount, q, fromBigEndian_bigEndian, Nat.mod_eq_of_lt small]
  have u : p.units = e.unitIds := (List.map_inj_right (f := CborVal.bytes) (fun a b e => by simpa using e)).mp (CborVal.array.inj u)
  simp [shown, i, q, u]

theorem holds_exactly {o : VersionedObject} {q : ProposedObject} {p : Price} {x : Val} (small : ∀ e ∈ o.resources, e.quantity < 2 ^ 256)
    (ho : Is ctx red Δ a outputTy (outputView o q)) (hp : Is ctx red Δ b resourceTy x) (is : p.Is x) (h : CRL.Holds ctx red Δ (holdsExactly a b)) :
    o.resources.map shown = [(p.asset, p.amount, p.units)] := by
  obtain ⟨one, first⟩ := holds_and2 h
  have inR := is_get (i := 7) ho rfl (v := .array (o.resources.map entryView)) (by shows)
  have len : o.resources.length = 1 := by simpa using holds_len inR one
  obtain ⟨e, he⟩ := List.length_eq_one_iff.mp len
  obtain ⟨z, ez, same⟩ := holds_is (is_at inR is_u64) hp first
  rw [he] at ez
  have : z = entryView e := by simpa [optVal, someVal] using ez.symm
  subst this
  rw [he, List.map_cons, List.map_nil, is_price (n := 30) (small e (by rw [he]; exact List.mem_cons_self)) is same]

/-- What the guard of both programs comes to. -/
theorem accepts_guard {ty : Ty} {rv dv : Val} {expires maker : Term} {take : Term → Term} {n i : Nat} {who : PrincipalId} (s : Sees t (.input i) ref ctx)
    (he : Is ctx offerRedeemerTy [(offerRedeemerTy, rv), (ty, dv)] expires .u64 (.uint n))
    (hm : Is ctx offerRedeemerTy [(offerRedeemerTy, rv), (ty, dv)] maker .bytes32 (.bytes who))
    (h : CRL.Accepts ctx offerRedeemerTy [(offerRedeemerTy, rv), (ty, dv)] (guard expires maker take)) :
    (t.effectiveTimeMs < n ∧ ∃ p, CRL.Accepts ctx offerRedeemerTy (p :: (.u64, .uint i) :: [(offerRedeemerTy, rv), (ty, dv)]) (take (bound 2))) ∨
      who ∈ t.body.requiredSigners := by
  have at_ := is_target (ctx := ctx) (red := offerRedeemerTy) (Δ := [(offerRedeemerTy, rv), (ty, dv)])
  rw [s.target] at at_
  have run := gives_case doneNe at_ (k := 1) rfl (by decide) h rfl
  have hr := is_bound (ctx := ctx) (red := offerRedeemerTy) (Δ := [(ty, dv)]) (p := (offerRedeemerTy, rv))
  obtain ⟨k, name, σ, y, arm, _, hk, harm, run⟩ := gives_cases doneNe hr.push run
  match k, hk, harm with
  | 0, _, harm =>
    cases harm
    rcases gives_ite doneNe run with ⟨early, run⟩ | ⟨_, run⟩
    · exact .inl ⟨s.now ▸ holds_lt is_now he.push2 rfl rfl early, _, run⟩
    · exact (no_reject run).elim
  | 1, _, harm =>
    cases harm
    exact .inr (s.signers ▸ holds_signedBy hm.push2 (accepts_rules run))
  | k+2, hk, _ => simp at hk

theorem accepts_takeOffer (s : Sees t place ref ctx) {i : Nat} {v : Offer} (smallOut : ∀ p ∈ t.loaded.outputs.zip t.body.proposedOutputs, ∀ e ∈ p.1.resources, e.quantity < 2 ^ 256)
    (hd : Is ctx red Δ d offerDatumTy dv) (is : v.Is dv) (hi : Is ctx red Δ it .u64 (.uint i)) (early : t.effectiveTimeMs < v.expiresMs)
    (h : CRL.Accepts ctx red Δ (takeOffer d it)) : OfferPaid t i v := by
  have h : CRL.Holds ctx red Δ _ := accepts_rules h
  obtain ⟨maker, price, _⟩ := is
  obtain ⟨_, i1, rfl⟩ := is_field (i := 1) hd rfl maker
  obtain ⟨_, i2, isP⟩ := is_field (i := 2) hd rfl price
  obtain ⟨one, all_⟩ := holds_and2 h
  refine ⟨early, ?_, ?_⟩
  · obtain ⟨y, hy, p, h⟩ := holds_any is_outputs one
    rw [s.outputs] at hy
    obtain ⟨⟨o, q⟩, mem, rfl⟩ := List.mem_map.mp hy
    exact ⟨(o, q), mem, holds_allocatedTo (is_bound (p := (outputTy, outputView o q))) hi.push2 h⟩
  · intro p mem mine
    obtain ⟨under, h⟩ := holds_every is_outputs all_ (outputView p.1 p.2) (by rw [s.outputs]; exact List.mem_map.mpr ⟨p, mem, rfl⟩)
    have inO := is_bound (ctx := ctx) (red := red) (Δ := under :: Δ) (p := (outputTy, outputView p.1 p.2))
    rcases holds_or2 h with other | h
    · exact absurd mine (fails_allocatedTo inO hi.push2 (holds_not other))
    · obtain ⟨pays, exact_⟩ := holds_and2 h
      obtain ⟨owner, cap⟩ := holds_paysTo inO i1.push2 pays
      exact ⟨owner, cap, holds_exactly (smallOut p mem) inO i2.push2 isP exact_⟩

/-- What stays on offer is nothing, or is held by an output that continues the input. -/
theorem gives_unsold (s : Sees t place ref ctx) {i : Nat} {own : VersionedObject} {r : ResourceId} (hown : t.loaded.inputs[i]? = some own)
    (hs : Is ctx red Δ (get d 5) .bytes32 (.bytes r)) (hi : Is ctx red Δ it .u64 (.uint i)) (h : Gives ctx red Δ (unsold d it) (.ok w)) :
    ∃ left, asNat w = some left ∧ (left = 0 ∨ Stays t i own r left) := by
  obtain ⟨σ, acc, h0, folds⟩ := gives_fold is_outputs h
  have start := (is_u256 [] _ _ h0).2
  have goes : (∃ left, asNat acc = some left ∧ (left = 0 ∨ Stays t i own r left)) → ∃ left, asNat w = some left ∧ (left = 0 ∨ Stays t i own r left) := by
    have within : ∀ x ∈ ctx.outputs, ∃ p ∈ t.loaded.outputs.zip t.body.proposedOutputs, x = outputView p.1 p.2 := fun x hx => by
      rw [s.outputs] at hx
      obtain ⟨p, mem, rfl⟩ := List.mem_map.mp hx
      exact ⟨p, mem, rfl⟩
    clear h0 start h
    generalize ctx.outputs = xs at folds within
    induction folds with
    | nil acc => exact id
    | @cons x xs acc next out step _ ih =>
      intro before
      refine ih (fun y hy => within y (List.mem_cons_of_mem _ hy)) ?_
      obtain ⟨⟨o, q⟩, mem, rfl⟩ := within x List.mem_cons_self
      have inO := is_bound (ctx := ctx) (red := red) (Δ := (σ, acc) :: Δ) (p := (outputTy, outputView o q))
      rcases gives_ite okNe step with ⟨goes, g⟩ | ⟨_, g⟩
      · obtain ⟨next', prog, datum, cap, one⟩ := holds_continues s hown inO hi.push2 goes
        obtain ⟨m, e, le⟩ := heldOf_le (is_get (i := 7) inO rfl (by shows)) hs.push2 g
        exact ⟨m, e, .inr ⟨(o, q), mem, next', prog, datum, cap, one, le⟩⟩
      · rw [is_bound'.gives g]; exact before
  exact goes ⟨0, by rw [start, asNat_u256], .inl rfl⟩

theorem someVal_inj {x y : Val} (h : someVal x = someVal y) : x = y := by simpa [someVal] using h

/-- `a * b / d`, where it is a number at all: the exact quotient, rounded down. -/
theorem gives_mulDiv {x : Val} {τ : Ty} {k n : Nat} {y z : Val} {σ σ' : Ty} (hb : Is ctx red Δ b σ y) (hy : asNat y = some k) (hd : Is ctx red Δ d σ' z) (hz : asNat z = some n)
    (h : At ctx red Δ (mulDiv a b d) τ (.ok (someVal x))) : ∃ u m, Gives ctx red Δ a (.ok u) ∧ asNat u = some m ∧ 0 < n ∧ ∃ q, asNat x = some q ∧ q ≤ m * k / n := by
  obtain ⟨_, _, _, u, _, _, gx, gy, gz, _, e⟩ := inv_mulDiv h
  cases hb.gives ⟨_, gy⟩
  cases hd.gives ⟨_, gz⟩
  cases hu : asNat u with
  | none => simp [arith, hu] at e
  | some m =>
    by_cases pos : n = 0
    · simp [arith, hu, hy, hz, pos, someVal] at e
    refine ⟨u, m, ⟨_, gx⟩, hu, Nat.pos_of_ne_zero pos, ?_⟩
    simp only [arith, hu, hy, hz, beq_iff_eq, pos, ↓reduceIte, EvalResult.ok.injEq] at e
    cases u with
    | bytes _ =>
      simp only [↓reduceIte] at e
      split at e
      · cases someVal_inj e
        exact ⟨_, asNat_u256 _, Nat.mod_le _ _⟩
      · simp [someVal] at e
    | uint _ =>
      simp only [Bool.false_eq_true, ↓reduceIte] at e
      split at e
      · cases someVal_inj e
        exact ⟨_, rfl, Nat.le_refl _⟩
      · simp [someVal] at e
    | _ => simp [asNat] at hu

theorem holds_covers (s : Sees t place ref ctx) {i : Nat} {v : Order} {sold : Term} {m : Nat} {sv : Val} {σ : Ty} (hd : Is ctx red Δ d orderDatumTy dv) (is : v.Is dv)
    (hi : Is ctx red Δ it .u64 (.uint i)) (hs : Is ctx red Δ sold σ sv) (hm : asNat sv = some m) (h : CRL.Holds ctx red Δ (covers d it sold)) :
    0 < v.num ∧ ∃ p ∈ t.loaded.outputs.zip t.body.proposedOutputs, p.2.allocatedTo = some i ∧ p.1.ownership = .ownedByPrincipal v.maker ∧
      p.1.capability = none ∧ m * v.num ≤ quantityOf v.payIn p.1.resources * v.den := by
  obtain ⟨maker, _, payIn, num, den, _⟩ := is
  obtain ⟨_, i0, db, rfl, eden⟩ := is_field (i := 0) hd rfl den
  obtain ⟨_, i2, rfl⟩ := is_field (i := 2) hd rfl maker
  obtain ⟨_, i3, nb, rfl, enum⟩ := is_field (i := 3) hd rfl num
  obtain ⟨_, i4, rfl⟩ := is_field (i := 4) hd rfl payIn
  obtain ⟨y, hy, p, h⟩ := holds_any is_outputs h
  rw [s.outputs] at hy
  obtain ⟨⟨o, q⟩, mem, rfl⟩ := List.mem_map.mp hy
  have inO := is_bound (ctx := ctx) (red := red) (Δ := p :: Δ) (p := (outputTy, outputView o q))
  obtain ⟨mine, pays, buys⟩ := holds_all h
  obtain ⟨owner, cap⟩ := holds_paysTo inO i2.push2 pays
  obtain ⟨σ', h⟩ := gives_matchOpt okNe buys
  rcases h with ⟨_, h⟩ | ⟨x, g, h⟩
  · exact (no_holds h).elim
  obtain ⟨u, k, gu, eu, pos, n, ex, le⟩ := gives_mulDiv i0.push2 (by rw [asNat, eden]) i3.push2 (by rw [asNat, enum]) g
  obtain ⟨k', eu', le'⟩ := heldOf_le (is_get (i := 7) inO rfl (by shows)) i4.push2 gu
  rw [eu] at eu'
  cases eu'
  have fits := holds_le (hs.inside [_, _, _]) is_bound hm ex h
  refine ⟨pos, (o, q), mem, holds_allocatedTo inO hi.push2 mine, owner, cap, ?_⟩
  exact Nat.le_trans ((Nat.le_div_iff_mul_le pos).mp (Nat.le_trans fits le)) (Nat.mul_le_mul_right _ le')

theorem accepts_takeOrder (s : Sees t place ref ctx) {i : Nat} {own : VersionedObject} {v : Order} (hown : t.loaded.inputs[i]? = some own)
    (once : (own.resources.map (·.resourceId)).Nodup) (small : ∀ e ∈ own.resources, e.quantity < 2 ^ 256)
    (hd : Is ctx red Δ d orderDatumTy dv) (is : v.Is dv) (hi : Is ctx red Δ it .u64 (.uint i)) (early : t.effectiveTimeMs < v.expiresMs)
    (h : CRL.Accepts ctx red Δ (takeOrder d it)) : OrderPaid t i own v := by
  obtain ⟨_, i5, rfl⟩ := is_field (i := 5) hd rfl is.2.1
  rcases is_matchOpt doneNe (is_at is_inputs hi) h with ⟨_, h⟩ | ⟨y, e, h⟩
  · exact (no_reject h).elim
  rw [s.inputs, List.getElem?_map, hown] at e
  cases e
  have inX := is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (objectTy, objectView own))
  obtain ⟨σ, h⟩ := gives_matchOpt doneNe h
  rcases h with ⟨_, h⟩ | ⟨x, g, h⟩
  · exact (no_reject h).elim
  obtain ⟨_, _, _, _, gx, gy, _, e⟩ := inv_sub g
  obtain ⟨all_, rfl, whole⟩ := heldOf_is (is_get (i := 6) inX rfl (by shows)) i5.push once small ⟨_, gx⟩
  obtain ⟨left, el, stays⟩ := gives_unsold s hown i5.push hi.push ⟨_, gy⟩
  simp only [arith, show asNat (.bytes all_) = some (quantityOf v.sells own.resources) by rw [asNat, whole], el, show asNat (.uint 1) = some 1 from rfl, ↓reduceIte, EvalResult.ok.injEq] at e
  have bound_ := quantityOf_small (r := v.sells) once small
  split at e
  · simp [someVal] at e
  rename_i enough
  rw [ite_eq_left (by omega)] at e
  cases someVal_inj e
  have amount : asNat (.bytes (bigEndian 32 (quantityOf v.sells own.resources - left))) = some (quantityOf v.sells own.resources - left) := by
    rw [asNat_u256, Nat.mod_eq_of_lt (by omega)]
  have inS := is_bound (ctx := ctx) (red := red) (Δ := (objectTy, objectView own) :: Δ) (p := (σ, .bytes (bigEndian 32 (quantityOf v.sells own.resources - left))))
  obtain ⟨some_, pays⟩ : CRL.Holds ctx red _ _ ∧ CRL.Holds ctx red _ _ := accepts_rules h
  have pos := holds_lt is_u256 inS (asNat_u256 0) amount some_
  obtain ⟨num, paid⟩ := holds_covers s hd.push2 is hi.push2 inS amount pays
  exact ⟨early, _, left, by simpa using pos, by omega, stays, num, paid⟩

end rules

section accepted
variable {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} {o : VersionedObject} {ref : Digest32}

/-- **Whoever takes an offer pays its price.** In any accepted transition that consumes an object the
    offer program guards, its maker signed; or it had not expired, some output is allocated to it, and
    every one that is belongs to the maker alone and holds exactly the price its terms name.

    `known` says the ledger's program under the guard's reference is the offer program. -/
theorem offer_pays (h : transition c s tx = .accepted a) {i : Nat} (ho : a.authorized.loaded.inputs[i]? = some o)
    (guard : o.ownership.program = some ref) (known : (knownTo s tx.body a.authorized.published).program ref = some offer) :
    ∃ d v, decodeLedgerCbor o.datum = .ok d ∧ Offer.Is v d ∧ (v.maker ∈ tx.body.requiredSigners ∨ OfferPaid (seen c s tx a) i v) := by
  obtain ⟨judged, datum⟩ := TreasuryProgram.name_judged h (place := .input i) ho guard
  obtain ⟨ctx, raw, τ, sees, hraw, dec, ok, _, smallOut, res⟩ := ran_sees known judged
  cases datum.symm.trans hraw
  obtain ⟨v, is⟩ := Offer.read (d := 29) ok
  refine ⟨_, v, dec, is, ?_⟩
  have hd : Is ctx offerRedeemerTy [(offerRedeemerTy, ctx.redeemerVal), (offerDatumTy, ctx.targetDatumVal)] (bound 0) offerDatumTy ctx.targetDatumVal :=
    (is_bound (Δ := []) (p := (offerDatumTy, ctx.targetDatumVal))).push
  obtain ⟨_, i0, e0⟩ := is_field (i := 0) hd rfl is.2.2
  obtain ⟨_, i1, e1⟩ := is_field (i := 1) hd rfl is.1
  cases e0; cases e1
  rcases accepts_guard sees i0 i1 ⟨_, res⟩ with ⟨early, p, run⟩ | signed
  · exact .inr (accepts_takeOffer sees smallOut hd.push2 is is_bound' early run)
  · exact .inl signed

/-- **Whoever takes from an order pays for what they take.** In any accepted transition that consumes an
    object the order program guards, its maker signed; or it had not expired, a part of what it held was
    sold, the rest stays on offer under the same terms, and an output allocated to it holds, for the
    maker alone, at least what that part costs at the rate its terms name.

    `good` holds in every state a ledger comes to (`good_run`); `known` as in `offer_pays`. -/
theorem order_pays (good : Good s) (h : transition c s tx = .accepted a) {i : Nat} (ho : a.authorized.loaded.inputs[i]? = some o)
    (guard : o.ownership.program = some ref) (known : (knownTo s tx.body a.authorized.published).program ref = some order) :
    ∃ d v, decodeLedgerCbor o.datum = .ok d ∧ Order.Is v d ∧ (v.maker ∈ tx.body.requiredSigners ∨ OrderPaid (seen c s tx a) i o v) := by
  obtain ⟨judged, datum⟩ := TreasuryProgram.name_judged h (place := .input i) ho guard
  obtain ⟨ctx, raw, τ, sees, hraw, dec, ok, small, _, res⟩ := ran_sees known judged
  cases datum.symm.trans hraw
  obtain ⟨v, is⟩ := Order.read (d := 30) ok
  refine ⟨_, v, dec, is, ?_⟩
  have hd : Is ctx offerRedeemerTy [(offerRedeemerTy, ctx.redeemerVal), (orderDatumTy, ctx.targetDatumVal)] (bound 0) orderDatumTy ctx.targetDatumVal :=
    (is_bound (Δ := []) (p := (orderDatumTy, ctx.targetDatumVal))).push
  obtain ⟨_, i1, e1⟩ := is_field (i := 1) hd rfl is.2.2.2.2.2
  obtain ⟨_, i2, e2⟩ := is_field (i := 2) hd rfl is.1
  cases e1; cases e2
  rcases accepts_guard sees i1 i2 ⟨_, res⟩ with ⟨early, p, run⟩ | signed
  · exact .inr (accepts_takeOrder sees ho (good.entries o (inputs_live h ho).1) (small o (List.mem_of_getElem? ho)) hd.push2 is is_bound' early run)
  · exact .inl signed

end accepted
end OfferProgram
end ChronologLedger

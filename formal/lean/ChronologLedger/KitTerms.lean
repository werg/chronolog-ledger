import ChronologLedger.Vesting
import ChronologLedger.VaultProofs

/-!
# What the terms of the kit's programs say

More of `CrlTerms.lean`: checked subtraction, products and quotients, and `letIn`. Then what the
kit's helpers say of a transition once they hold: what an object holds of a resource (`heldOf_is`),
that an output goes on from an input (`holds_continues`), and whom the outputs allocated to an input
pay (`holds_paid`).
-/

namespace ChronologLedger.CRL

variable {ctx : TransitionContext} {red : Ty} {Γ : List Ty} {ρ : Env} {τ : Ty} {v : Val}

theorem inv_sub {a b : Expr} (h : Ev ctx red Γ ρ (.subChecked a b) τ v) :
    ∃ σ σ' x y, Ev ctx red Γ ρ a σ x ∧ Ev ctx red Γ ρ b σ' y ∧ τ = .option σ ∧ arith (.subChecked a b) x y = .ok v := by
  obtain ⟨n, m, x, hc, ht, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨p, hp, q, hq, _, _, rfl⟩ := hc
  obtain ⟨y, z, hy, hz, e⟩ := strict2 hv okNe
  exact ⟨p.ty, q.ty, y, z, ⟨n, m, p, hp, rfl, hy⟩, ⟨n, m, q, hq, rfl, hz⟩, ht.symm, e⟩

theorem strict3 {op : Expr} {ty : Ty} {p q o : Plan} {r : EvalResult} (h : ((strictPlan op ty [p, q, o]).run ctx ρ).value = r) (ne : r ≠ .typeErr) :
    ∃ v w u, (p.run ctx ρ).value = .ok v ∧ (q.run ctx ρ).value = .ok w ∧ (o.run ctx ρ).value = .ok u ∧ (evalOp ctx ρ op ty [v, w, u]).value = r := by
  rw [strict_value, args_cons, args_cons, args_cons, args_nil] at h
  cases hp : (p.run ctx ρ).value with
  | ok v =>
    cases hq : (q.run ctx ρ).value with
    | ok w =>
      cases ho : (o.run ctx ρ).value with
      | ok u => rw [hp, hq, ho] at h; exact ⟨v, w, u, rfl, rfl, rfl, h⟩
      | _ => rw [hp, hq, ho] at h; exact absurd h.symm ne
    | _ => rw [hp, hq] at h; exact absurd h.symm ne
  | _ => rw [hp] at h; exact absurd h.symm ne

theorem inv_mulDiv {a b d : Expr} (h : Ev ctx red Γ ρ (.mulDivFloor a b d) τ v) :
    ∃ σ σ' σ'' x y z, Ev ctx red Γ ρ a σ x ∧ Ev ctx red Γ ρ b σ' y ∧ Ev ctx red Γ ρ d σ'' z ∧ τ = .option σ ∧ arith (.mulDivFloor a b d) x y z = .ok v := by
  obtain ⟨n, m, x, hc, ht, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨p, hp, q, hq, o, ho, _, _, rfl⟩ := hc
  obtain ⟨y, z, u, hy, hz, hu, e⟩ := strict3 hv okNe
  exact ⟨p.ty, q.ty, o.ty, y, z, u, ⟨n, m, p, hp, rfl, hy⟩, ⟨n, m, q, hq, rfl, hz⟩, ⟨n, m, o, ho, rfl, hu⟩, ht.symm, e⟩

theorem inv_wide {a : Expr} (h : Ev ctx red Γ ρ (.widenU64ToU256 a) τ v) : ∃ σ k, Ev ctx red Γ ρ a σ (.uint k) ∧ τ = .u256 ∧ v = .bytes (bigEndian 32 k) := by
  obtain ⟨n, m, x, hc, ht, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨p, hp, _, _, rfl⟩ := hc
  obtain ⟨y, hy, e⟩ := strict1 hv okNe
  cases y with
  | uint k => exact ⟨_, k, ⟨n, m, p, hp, rfl, hy⟩, ht.symm, (EvalResult.ok.inj e).symm⟩
  | _ => cases e

theorem inv_let {a b : Expr} {r : EvalResult} (ne : r ≠ .typeErr) (h : Res ctx red Γ ρ (.letBind a b) τ r) :
    ∃ σ x, Ev ctx red Γ ρ a σ x ∧ Res ctx red (σ :: Γ) (x :: ρ) b τ r := by
  obtain ⟨n, m, x, hc, ht, hv⟩ := layer h ne
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨p, hp, hc⟩ := hc
  obtain ⟨_, _, y, hy, rfl⟩ := hc
  change (branch (.letBind a b) p.ty [compileAt m y] ctx ρ ((compileAt m p).run ctx ρ).value).value = _ at hv
  cases e : ((compileAt m p).run ctx ρ).value with
  | ok w => rw [e] at hv; exact ⟨_, w, ⟨n, m, p, hp, rfl, e⟩, n, m, y, hy, ht, hv⟩
  | _ => rw [e] at hv; exact absurd hv.symm ne

open Build
variable {Δ : Scope} {a b d : Term}

theorem gives_letIn {s : Term → Term} {r : EvalResult} (ne : r ≠ .typeErr) (h : Gives ctx red Δ (letIn a s) r) :
    ∃ σ x, Gives ctx red Δ a (.ok x) ∧ Gives ctx red ((σ, x) :: Δ) (s (bound Δ.length)) r := by
  obtain ⟨_, h⟩ := h
  obtain ⟨σ, x, g, h⟩ := inv_let ne h
  exact ⟨σ, x, ⟨_, g⟩, _, h⟩

theorem is_sub {p q : Nat} (small : p < 2 ^ 64) (ha : Is ctx red Δ a .u64 (.uint p)) (hb : Is ctx red Δ b .u64 (.uint q)) :
    Is ctx red Δ (sub a b) (.option .u64) (if p < q then .null else someVal (.uint (p - q))) := fun Δ' _ _ g => by
  obtain ⟨_, _, _, _, gx, gy, rfl, e⟩ := inv_sub g
  obtain ⟨rfl, rfl⟩ := ha Δ' _ _ gx
  obtain ⟨_, rfl⟩ := hb Δ' _ _ gy
  have fits : p - q < 2 ^ 64 := by omega
  refine ⟨rfl, ?_⟩
  simp only [arith, asNat, Bool.false_eq_true, ↓reduceIte, fits, EvalResult.ok.injEq] at e
  exact e.symm

theorem is_wide {k : Nat} (ha : Is ctx red Δ a .u64 (.uint k)) : Is ctx red Δ (wide a) .u256 (.bytes (bigEndian 32 k)) := fun Δ' _ _ g => by
  obtain ⟨_, _, gx, rfl, rfl⟩ := inv_wide g
  cases (ha Δ' _ _ gx).2
  exact ⟨rfl, rfl⟩

/-- A difference of amounts. -/
theorem is_sub_amounts {x y : ByteArray} (ha : Is ctx red Δ a .u256 (.bytes x)) (hb : Is ctx red Δ b σ (.bytes y)) (small : fromBigEndian x < 2 ^ 256) :
    Is ctx red Δ (sub a b) (.option .u256) (if fromBigEndian x < fromBigEndian y then .null
      else someVal (.bytes (bigEndian 32 (fromBigEndian x - fromBigEndian y)))) := fun Δ' _ _ g => by
  obtain ⟨_, _, _, _, gx, gy, rfl, e⟩ := inv_sub g
  obtain ⟨rfl, rfl⟩ := ha Δ' _ _ gx
  obtain ⟨_, rfl⟩ := hb Δ' _ _ gy
  have fits : fromBigEndian x - fromBigEndian y < 2 ^ 256 := by omega
  refine ⟨rfl, ?_⟩
  simp only [arith, asNat, ↓reduceIte, fits, EvalResult.ok.injEq] at e
  exact e.symm

theorem is_mulDiv {x y z : ByteArray} (ha : Is ctx red Δ a .u256 (.bytes x)) (hb : Is ctx red Δ b σ (.bytes y)) (hd : Is ctx red Δ d σ' (.bytes z))
    (some_ : fromBigEndian z ≠ 0) (small : fromBigEndian x * fromBigEndian y / fromBigEndian z < 2 ^ 256) :
    Is ctx red Δ (mulDiv a b d) (.option .u256) (someVal (.bytes (bigEndian 32 (fromBigEndian x * fromBigEndian y / fromBigEndian z)))) := fun Δ' _ _ g => by
  obtain ⟨_, _, _, _, _, _, gx, gy, gz, rfl, e⟩ := inv_mulDiv g
  obtain ⟨rfl, rfl⟩ := ha Δ' _ _ gx
  obtain ⟨_, rfl⟩ := hb Δ' _ _ gy
  obtain ⟨_, rfl⟩ := hd Δ' _ _ gz
  refine ⟨rfl, ?_⟩
  simp only [arith, asNat, ↓reduceIte, small, beq_iff_eq, some_, EvalResult.ok.injEq] at e
  exact e.symm

theorem fromBigEndian_lt {b : ByteArray} {n : Nat} (size : b.size = n) : fromBigEndian b < 256 ^ n := by
  have folds : ∀ (xs : List UInt8) (acc : Nat), xs.foldl (fun acc x => acc * 256 + x.toNat) acc < (acc + 1) * 256 ^ xs.length := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      have := ih (acc * 256 + x.toNat)
      have lt := x.toNat_lt
      refine Nat.lt_of_lt_of_le this ?_
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (256 ^ _) 256, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
  unfold fromBigEndian
  rw [← Array.foldl_toList]
  simpa [← size] using folds b.data.toList 0

end ChronologLedger.CRL

namespace ChronologLedger.Kit

open CRL Build Bridge

section rules
variable {ctx : TransitionContext} {red : Ty} {Δ : Scope} {d : Term} {w : Val}

theorem quantityOf_absent {r : ResourceId} : ∀ {es : List ResourceEntry}, r ∉ es.map (·.resourceId) → quantityOf r es = 0
  | [], _ => rfl
  | y :: ys, no => by
    simp only [List.map_cons, List.mem_cons, not_or] at no
    have := quantityOf_absent no.2
    simp only [quantityOf, List.map_cons, List.sum_cons] at this ⊢
    rw [ite_eq_right (fun e => no.1 e.symm), this]

theorem quantityOf_small {r : ResourceId} : ∀ {es : List ResourceEntry}, (es.map (·.resourceId)).Nodup → (∀ e ∈ es, e.quantity < 2 ^ 256) → quantityOf r es < 2 ^ 256
  | [], _, _ => by simp [quantityOf]
  | y :: ys, once, small => by
    obtain ⟨new, once⟩ := List.nodup_cons.mp once
    have rest := quantityOf_small (r := r) once fun e he => small e (List.mem_cons_of_mem _ he)
    have sum : quantityOf r (y :: ys) = (if y.resourceId = r then y.quantity else 0) + quantityOf r ys := by simp [quantityOf]
    rw [sum]
    split
    · rename_i is
      subst is
      rw [quantityOf_absent new]
      exact small y List.mem_cons_self
    · omega

/-- What a program finds in a list that names each resource once is what they hold. -/
theorem heldOf_is {a b : Term} {n : Nat} {es : List ResourceEntry} {r : ResourceId} (ha : Is ctx red Δ a (.vec resourceTy n) (.array (es.map entryView)))
    (hb : Is ctx red Δ b .bytes32 (.bytes r)) (once : (es.map (·.resourceId)).Nodup) (small : ∀ e ∈ es, e.quantity < 2 ^ 256)
    (h : Gives ctx red Δ (heldOf a b) (.ok w)) : ∃ x, w = .bytes x ∧ fromBigEndian x = quantityOf r es := by
  obtain ⟨σ, acc, hi, folds⟩ := gives_fold ha h
  have start := (is_u256 [] _ _ hi).2
  have finds : ∀ x, acc = .bytes x → ∃ y, w = .bytes y ∧ fromBigEndian y = if r ∈ es.map (·.resourceId) then quantityOf r es else fromBigEndian x := by
    clear ha hi start h
    generalize hxs : es.map entryView = xs at folds
    induction folds generalizing es with
    | nil acc => intro x hx; cases List.map_eq_nil_iff.mp hxs; exact ⟨x, hx, by simp⟩
    | @cons x xs acc next out step _ ih =>
      obtain ⟨e, es, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hxs
      rintro b rfl
      obtain ⟨new, once⟩ := List.nodup_cons.mp once
      have ih := ih once (fun y hy => small y (List.mem_cons_of_mem _ hy)) rfl
      have inE := is_bound (ctx := ctx) (red := red) (Δ := (σ, .bytes b) :: Δ) (p := (resourceTy, entryView e))
      have sum : quantityOf r (e :: es) = (if e.resourceId = r then e.quantity else 0) + quantityOf r es := by simp [quantityOf]
      rcases gives_ite okNe step with ⟨same, g⟩ | ⟨other, g⟩
      · have is := holds_eq_bytes (is_get (i := 1) inE rfl (by shows)) hb.push2 same
        have v := (is_get (i := 0) inE rfl (v := amountBytes e.quantity) (by shows)).gives g
        subst is
        obtain ⟨y, hy, q⟩ := ih _ v
        rw [ite_eq_right new] at q
        refine ⟨y, hy, ?_⟩
        rw [ite_eq_left (by simp), sum, ite_eq_left rfl, quantityOf_absent new, q, fromBigEndian_bigEndian, Nat.mod_eq_of_lt (small e List.mem_cons_self)]
        omega
      · have not_ : e.resourceId ≠ r := fun e' => by
          have := fails_eq (is_get (i := 1) (v := .bytes e.resourceId) inE rfl (by shows)) hb.push2 other
          rw [e'] at this
          simp [valEq] at this
        obtain ⟨y, hy, q⟩ := ih _ (is_bound'.gives g)
        refine ⟨y, hy, ?_⟩
        rw [q, sum, ite_eq_right not_]
        simp [show r ≠ e.resourceId from fun e' => not_ e'.symm]
  obtain ⟨y, hy, q⟩ := finds _ start
  refine ⟨y, hy, ?_⟩
  rw [q]
  split
  · rfl
  · rename_i no
    rw [fromBigEndian_bigEndian]
    simp [quantityOf_absent no]

variable {t : CheckedTx} {place : PredicateTarget} {ref : Digest32}

theorem same_program {n : Nat} {g g' : OwnershipGuard} (h : valEq (n + 3) (ownershipView g) (ownershipView g') = true) : g.program = g'.program := by
  cases g <;> cases g' <;> simp [ownershipView, variantVal, valEq, OwnershipGuard.program] at h ⊢
  all_goals
    simp [fields, CborVal.field?] at h
    simp [h]

/-- An output continues input `i`, `own`, under the same program and terms, with one asset, at least
    `least` of `asset`, and no capability. -/
def Stays (t : CheckedTx) (i : Nat) (own : VersionedObject) (asset : ResourceId) (least : Nat) : Prop :=
  ∃ p ∈ t.loaded.outputs.zip t.body.proposedOutputs, p.2.identity = .successor i ∧ p.1.ownership.program = own.ownership.program ∧
    sha256 p.1.datum = sha256 own.datum ∧ p.1.capability = none ∧ p.1.resources.length = 1 ∧ least ≤ quantityOf asset p.1.resources

/-- Every output allocated to input `i` is `who`'s alone, without a capability, and one holds at least `least` of `asset`. -/
def Paid (t : CheckedTx) (i : Nat) (who : PrincipalId) (asset : ResourceId) (least : Nat) : Prop :=
  (∀ p ∈ t.loaded.outputs.zip t.body.proposedOutputs, p.2.allocatedTo = some i → p.1.ownership = .ownedByPrincipal who ∧ p.1.capability = none) ∧
    ∃ p ∈ t.loaded.outputs.zip t.body.proposedOutputs, p.2.allocatedTo = some i ∧ least ≤ quantityOf asset p.1.resources

theorem holds_allocatedTo {a b : Term} {o : VersionedObject} {q : ProposedObject} {i : Nat} (ho : Is ctx red Δ a outputTy (outputView o q))
    (hi : Is ctx red Δ b .u64 (.uint i)) (h : CRL.Holds ctx red Δ (Build.is (get a 0) b)) : q.allocatedTo = some i := by
  obtain ⟨z, e, same⟩ := holds_is (is_get (i := 0) ho rfl (v := optVal .uint q.allocatedTo) (by shows)) hi h
  cases hq : q.allocatedTo with
  | none => rw [hq] at e; cases e
  | some j =>
    rw [hq] at e
    have : z = .uint j := by simpa [optVal, someVal] using e.symm
    subst this
    simpa using (valEq_uint (d := 32) same).symm

theorem fails_allocatedTo {a b : Term} {o : VersionedObject} {q : ProposedObject} {i : Nat} (ho : Is ctx red Δ a outputTy (outputView o q))
    (hi : Is ctx red Δ b .u64 (.uint i)) (h : Fails ctx red Δ (Build.is (get a 0) b)) : q.allocatedTo ≠ some i := fun hq => by
  rcases is_matchOpt (n := no) (s := fun x => eq x b) okNe (is_get (i := 0) ho rfl (v := optVal .uint q.allocatedTo) (by shows)) h with ⟨e, _⟩ | ⟨z, e, f⟩
  · rw [hq] at e; cases e
  · rw [hq] at e
    have : z = .uint i := by simpa [optVal, someVal] using e.symm
    subst this
    have := fails_eq is_bound hi.push f
    simp [valEq] at this

theorem holds_continues (s : Sees t place ref ctx) {a b : Term} {o : VersionedObject} {q : ProposedObject} {i : Nat} {own : VersionedObject}
    (hown : t.loaded.inputs[i]? = some own) (ho : Is ctx red Δ a outputTy (outputView o q)) (hi : Is ctx red Δ b .u64 (.uint i))
    (h : CRL.Holds ctx red Δ (continues a b)) : q.identity = .successor i ∧ o.ownership.program = own.ownership.program ∧ sha256 o.datum = sha256 own.datum ∧
      o.capability = none ∧ o.resources.length = 1 := by
  obtain ⟨cap, one, next, same⟩ := holds_all h
  refine ⟨?_, ?_⟩
  · obtain ⟨k, name, σ, x, arm, e, hk, harm, run⟩ := gives_cases okNe (is_get (i := 4) ho rfl (v := identityView q.identity) (by shows)) next
    match k, hk, harm with
    | 0, _, harm => cases harm; exact (no_holds run).elim
    | k+2, hk, _ => simp at hk
    | 1, hk, harm =>
      cases hk
      cases harm
      cases hq : q.identity with
      | successor j =>
        rw [hq] at e
        obtain ⟨_, rfl⟩ := variantVal_inj e
        rw [holds_eq_uint is_bound hi.push run]
      | _ => rw [hq] at e; simp [identityView, variantVal] at e
  · obtain ⟨y, e, h⟩ := holds_has (is_at is_inputs hi) same
    rw [s.inputs, List.getElem?_map, hown] at e
    cases e
    obtain ⟨g, d⟩ := holds_and2 h
    have inX := is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (objectTy, objectView own))
    refine ⟨(same_program (n := 30) (holds_eq (is_get (i := 4) inX rfl (v := ownershipView own.ownership) (by shows))
      (is_get (i := 6) ho.push rfl (v := ownershipView o.ownership) (by shows)) g)).symm,
      (holds_eq_bytes (is_get (i := 1) inX rfl (by shows)) (is_get (i := 2) ho.push rfl (by shows)) d).symm, ?_, ?_⟩
    · simpa using ((is_get (i := 3) (v := .bool o.capability.isSome) ho rfl (by shows)).gives (holds_not cap)).symm
    · simpa using holds_len (is_get (i := 7) ho rfl (v := .array (o.resources.map entryView)) (by shows)) one

theorem holds_paid (s : Sees t place ref ctx) {a b : Term} {i : Nat} {who : PrincipalId} (hi : Is ctx red Δ a .u64 (.uint i))
    (hw : Is ctx red Δ b .bytes32 (.bytes who)) (h : CRL.Holds ctx red Δ (allocated a fun o => paysTo o b)) :
    ∀ p ∈ t.loaded.outputs.zip t.body.proposedOutputs, p.2.allocatedTo = some i → p.1.ownership = .ownedByPrincipal who ∧ p.1.capability = none := by
  intro p mem mine
  obtain ⟨_, all_⟩ := holds_and2 h
  obtain ⟨under, h⟩ := holds_every is_outputs all_ (outputView p.1 p.2) (by rw [s.outputs]; exact List.mem_map.mpr ⟨p, mem, rfl⟩)
  have inO := is_bound (ctx := ctx) (red := red) (Δ := under :: Δ) (p := (outputTy, outputView p.1 p.2))
  rcases holds_or2 h with other | pays
  · exact absurd mine (fails_allocatedTo inO hi.push2 (holds_not other))
  · exact holds_paysTo inO hw.push2 pays

theorem zero_amount {n : Nat} {x : Val} {b : ByteArray} (e : x = .bytes b) (same : fromBigEndian b = n) {σ : Ty} (hx : Is ctx red Δ d σ x)
    (h : CRL.Holds ctx red Δ (eq d (u256 0))) : n = 0 := by
  subst e
  have := holds_eq_bytes hx is_u256 h
  rw [← same, this, fromBigEndian_bigEndian]

end rules
end ChronologLedger.Kit

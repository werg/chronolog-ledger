import ChronologLedger.Vesting
import ChronologLedger.VaultProofs

/-!
# What the vesting program guarantees

For every accepted transition that consumes an input the vesting program guards, whatever else it does
(`vesting_keeps`). Either the beneficiary signed, and what has not vested stays: an output continues that
input under the same guard and terms and holds at least that much. Or the canceller the terms name
signed, and what has vested goes to the beneficiary: every output allocated to that input is theirs
alone, and one of them holds at least that much.

`unvested_falls` and `unvested_before_cliff` say what "not vested" means over time.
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

namespace ChronologLedger

open CRL Build Bridge

/-! ## The terms -/

/-- Terms of a vesting: how much of what becomes whose, over which time, and who may stop it. -/
structure Vesting where
  beneficiary : PrincipalId
  canceller : Option PrincipalId
  asset : ResourceId
  total : Nat
  startMs : Nat
  cliffMs : Nat
  endMs : Nat

/-- What has not vested at `now`: all of it before the cliff or the start, nothing from the end on, and
    in between all but the part of `total` that the time gone is of the whole, rounded down. -/
def Vesting.unvested (v : Vesting) (now : Nat) : Nat :=
  if v.endMs ≤ now then 0 else if now < v.cliffMs ∨ now < v.startMs then v.total
  else v.total - v.total * (now - v.startMs) / (v.endMs - v.startMs)

theorem unvested_le (v : Vesting) (now : Nat) : v.unvested now ≤ v.total := by
  unfold Vesting.unvested
  split
  · omega
  · split
    · omega
    · exact Nat.sub_le _ _
theorem unvested_before_cliff {v : Vesting} {now : Nat} (early : now < v.cliffMs) (sound : v.cliffMs ≤ v.endMs) : v.unvested now = v.total := by
  unfold Vesting.unvested; rw [ite_eq_right (by omega), ite_eq_left (.inl early)]
theorem unvested_after_end {v : Vesting} {now : Nat} (late : v.endMs ≤ now) : v.unvested now = 0 := ite_eq_left late
/-- What has vested stays vested. -/
theorem unvested_falls (v : Vesting) {t u : Nat} (later : t ≤ u) : v.unvested u ≤ v.unvested t := by
  by_cases over : v.endMs ≤ u
  · rw [unvested_after_end over]; omega
  by_cases early : t < v.cliffMs ∨ t < v.startMs
  · rw [show v.unvested t = v.total by unfold Vesting.unvested; rw [ite_eq_right (by omega), ite_eq_left early]]
    exact unvested_le v u
  · unfold Vesting.unvested
    rw [ite_eq_right over, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right early]
    have := Nat.div_le_div_right (c := v.endMs - v.startMs) (Nat.mul_le_mul_left v.total (show t - v.startMs ≤ u - v.startMs by omega))
    omega

/-- The value `x` says the terms `v`. -/
def Vesting.Is (v : Vesting) (x : Val) : Prop := FieldIs x "beneficiary" (BytesIs v.beneficiary) ∧ FieldIs x "canceller" (OptIs BytesIs v.canceller) ∧
  FieldIs x "resourceId" (BytesIs v.asset) ∧ FieldIs x "total" (fun y => AmountIs v.total y ∧ v.total < 2 ^ 256) ∧
  FieldIs x "startMs" (NatIs v.startMs) ∧ FieldIs x "cliffMs" (NatIs v.cliffMs) ∧ FieldIs x "endMs" (fun y => NatIs v.endMs y ∧ v.endMs < 2 ^ 64)

theorem Vesting.read {d : Nat} {x : Val} (h : conformsAt (d+3) vestingDatumTy x = true) : ∃ v : Vesting, v.Is x := by
  obtain ⟨b, hb⟩ := read_field h (name := "beneficiary") (t := .bytes32) (by simp) read_bytes
  obtain ⟨c, hc⟩ := read_field h (name := "canceller") (t := .option .bytes32) (by simp) (read_opt read_bytes)
  obtain ⟨r, hr⟩ := read_field h (name := "resourceId") (t := .bytes32) (by simp) read_bytes
  obtain ⟨n, hn⟩ := read_field h (name := "total") (t := .u256) (P := fun n y => AmountIs n y ∧ n < 2 ^ 256) (by simp) (fun {y} ok => by
    cases y with
    | bytes b => exact ⟨_, ⟨b, rfl, rfl⟩, by simpa using fromBigEndian_lt (b := b) (n := 32) (by simpa [conformsAt] using ok)⟩
    | _ => simp [conformsAt] at ok)
  obtain ⟨s, hs⟩ := read_field h (name := "startMs") (t := .u64) (by simp) read_nat
  obtain ⟨k, hk⟩ := read_field h (name := "cliffMs") (t := .u64) (by simp) read_nat
  obtain ⟨e, he⟩ := read_field h (name := "endMs") (t := .u64) (P := fun n y => NatIs n y ∧ n < 2 ^ 64) (by simp) (fun {y} ok => by
    cases y with
    | uint n => exact ⟨n, rfl, by simpa [conformsAt] using ok⟩
    | _ => simp [conformsAt] at ok)
  exact ⟨⟨b, c, r, n, s, k, e⟩, hb, hc, hr, hn, hs, hk, he⟩

namespace VestingProgram

section rules
variable {ctx : TransitionContext} {red : Ty} {Δ : Scope} {d : Term} {dv w : Val} {v : Vesting}

theorem gives_unvested (hd : Is ctx red Δ d vestingDatumTy dv) (is : v.Is dv) (h : Gives ctx red Δ (unvested d) (.ok w)) :
    ∃ b, w = .bytes b ∧ fromBigEndian b = v.unvested ctx.effectiveTimeMs := by
  obtain ⟨_, _, _, total, start, cliff, ends⟩ := is
  obtain ⟨_, i3, rfl, small⟩ := is_field (i := 3) hd rfl ends
  obtain ⟨_, i2, rfl⟩ := is_field (i := 2) hd rfl cliff
  obtain ⟨_, i5, rfl⟩ := is_field (i := 5) hd rfl start
  obtain ⟨_, i6, ⟨tb, rfl, same⟩, fits⟩ := is_field (i := 6) hd rfl total
  have zero : fromBigEndian (bigEndian 32 0) = 0 := by simp [fromBigEndian_bigEndian]
  unfold Vesting.unvested
  rcases gives_ite okNe h with ⟨over, g⟩ | ⟨notOver, g⟩
  · rw [ite_eq_left (holds_le i3 is_now rfl rfl over)]
    exact ⟨_, is_u256.gives g, zero⟩
  have notOver : ¬ v.endMs ≤ ctx.effectiveTimeMs := by
    obtain ⟨_, f⟩ := notOver
    obtain ⟨_, _, _, _, p, q, gx, gy, ex, ey, e⟩ := inv_le f
    cases (i3 [] _ _ gx).2
    cases (is_now [] _ _ gy).2
    cases ex; cases ey
    simpa using e
  rw [ite_eq_right notOver]
  rcases gives_ite okNe g with ⟨early, g⟩ | ⟨notEarly, g⟩
  · rw [ite_eq_left (.inl (holds_lt is_now i2 rfl rfl early))]
    exact ⟨_, i6.gives g, same⟩
  have notEarly : ¬ ctx.effectiveTimeMs < v.cliffMs := by simpa using gives_lt is_now i2 rfl rfl notEarly
  rcases is_matchOpt okNe (is_sub (by omega) is_now i5) g with ⟨e, g⟩ | ⟨gone, e, g⟩
  · split at e
    · rename_i early
      rw [ite_eq_left (.inr early)]
      exact ⟨_, i6.gives g, same⟩
    · cases e
  split at e
  · cases e
  rename_i begun
  cases e
  rw [ite_eq_right (by omega)]
  rcases is_matchOpt okNe (is_sub small i3 i5).push g with ⟨e, _⟩ | ⟨span, e, g⟩
  · rw [ite_eq_right (by omega)] at e; cases e
  rw [ite_eq_right (by omega)] at e
  cases e
  have wideNat : ∀ k, k < 2 ^ 64 → fromBigEndian (bigEndian 32 k) = k := fun k lt => by
    rw [fromBigEndian_bigEndian, Nat.mod_eq_of_lt (Nat.lt_trans lt (by decide))]
  have g1 := wideNat (ctx.effectiveTimeMs - v.startMs) (by omega)
  have s1 := wideNat (v.endMs - v.startMs) (by omega)
  have part : v.total * (ctx.effectiveTimeMs - v.startMs) / (v.endMs - v.startMs) ≤ v.total :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega))
  have goneIs := is_bound' (ctx := ctx) (red := red) (Δ := Δ) (p := (.u64, .uint (ctx.effectiveTimeMs - v.startMs))) (q := (.u64, .uint (v.endMs - v.startMs)))
  have spanIs := is_bound (ctx := ctx) (red := red) (Δ := (.u64, .uint (ctx.effectiveTimeMs - v.startMs)) :: Δ) (p := (.u64, .uint (v.endMs - v.startMs)))
  have times := is_mulDiv i6.push2 (is_wide goneIs) (is_wide spanIs) (by rw [s1]; omega) (by rw [g1, s1, same]; omega)
  rw [g1, s1, same] at times
  rcases is_matchOpt okNe times g with ⟨e, _⟩ | ⟨vested, e, g⟩
  · cases e
  cases e
  have part' : fromBigEndian (bigEndian 32 (v.total * (ctx.effectiveTimeMs - v.startMs) / (v.endMs - v.startMs))) = v.total * (ctx.effectiveTimeMs - v.startMs) / (v.endMs - v.startMs) := by
    rw [fromBigEndian_bigEndian, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt part (by omega))]
  have left := is_sub_amounts (i6.inside [_, _, _]) (is_bound (Δ := (.u64, .uint (v.endMs - v.startMs)) :: (.u64, .uint (ctx.effectiveTimeMs - v.startMs)) :: Δ)
    (p := (.u256, .bytes (bigEndian 32 (v.total * (ctx.effectiveTimeMs - v.startMs) / (v.endMs - v.startMs)))))) (by rw [same]; exact fits)
  rw [same, part', ite_eq_right (by omega)] at left
  rcases is_matchOpt okNe left g with ⟨e, _⟩ | ⟨rest, e, g⟩
  · cases e
  cases e
  exact ⟨_, is_bound.gives g, by rw [fromBigEndian_bigEndian, Nat.mod_eq_of_lt (by omega)]⟩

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

/-- What a settled vesting came to: a claim, or a cancellation. -/
def Settled (t : CheckedTx) (i : Nat) (own : VersionedObject) (v : Vesting) : Prop :=
  (v.beneficiary ∈ t.body.requiredSigners ∧
    (v.unvested t.effectiveTimeMs = 0 ∨ Stays t i own v.asset (v.unvested t.effectiveTimeMs))) ∨
  ∃ c, v.canceller = some c ∧ c ∈ t.body.requiredSigners ∧
    (quantityOf v.asset own.resources ≤ v.unvested t.effectiveTimeMs ∨
      Paid t i v.beneficiary v.asset (quantityOf v.asset own.resources - v.unvested t.effectiveTimeMs))

theorem zero_amount {n : Nat} {x : Val} {b : ByteArray} (e : x = .bytes b) (same : fromBigEndian b = n) {σ : Ty} (hx : Is ctx red Δ d σ x)
    (h : CRL.Holds ctx red Δ (eq d (u256 0))) : n = 0 := by
  subst e
  have := holds_eq_bytes hx is_u256 h
  rw [← same, this, fromBigEndian_bigEndian]

theorem accepts_claim (s : Sees t place ref ctx) {i : Nat} {own : VersionedObject} {it : Term} (hown : t.loaded.inputs[i]? = some own)
    (hd : Is ctx red Δ d vestingDatumTy dv) (is : v.Is dv) (hi : Is ctx red Δ it .u64 (.uint i)) (h : CRL.Accepts ctx red Δ (claim d it)) :
    Settled t i own v := by
  obtain ⟨signs, keeps⟩ : CRL.Holds ctx red Δ _ ∧ CRL.Holds ctx red Δ _ := accepts_rules h
  obtain ⟨_, i0, rfl⟩ := is_field (i := 0) hd rfl is.1
  obtain ⟨_, i4, rfl⟩ := is_field (i := 4) hd rfl is.2.2.1
  refine .inl ⟨s.signers ▸ holds_signedBy i0 signs, ?_⟩
  dsimp only at signs keeps
  obtain ⟨σ, x, g, h⟩ := gives_letIn okNe keeps
  obtain ⟨b, rfl, same⟩ := gives_unvested hd is g
  rw [s.now] at same
  have inR := is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (σ, .bytes b))
  rcases holds_or2 h with none_ | h
  · exact .inl (zero_amount rfl same inR none_)
  · obtain ⟨y, hy, p, h⟩ := holds_any is_outputs h
    rw [s.outputs] at hy
    obtain ⟨⟨o, q⟩, mem, rfl⟩ := List.mem_map.mp hy
    have inO := is_bound (ctx := ctx) (red := red) (Δ := p :: (σ, .bytes b) :: Δ) (p := (outputTy, outputView o q))
    obtain ⟨goes, enough⟩ := holds_and2 h
    obtain ⟨next, prog, datum, cap, one⟩ := holds_continues s hown inO (hi.inside [_, _, _]) goes
    obtain ⟨_, _, m, n, gx, gy, ex, ey, le⟩ := holds_le_of enough
    cases (inR.inside [_, _]).gives gx
    obtain ⟨n', e, le'⟩ := heldOf_le (is_get (i := 7) inO rfl (by shows)) (i4.inside [_, _, _]) gy
    rw [e] at ey
    cases ey
    simp only [asNat, Option.some.injEq] at ex
    exact .inr ⟨(o, q), mem, next, prog, datum, cap, one, by change _ ≤ quantityOf v.asset o.resources; omega⟩

theorem accepts_cancel (s : Sees t place ref ctx) {i : Nat} {own : VersionedObject} {it : Term} (hown : t.loaded.inputs[i]? = some own)
    (once : (own.resources.map (·.resourceId)).Nodup) (small : ∀ e ∈ own.resources, e.quantity < 2 ^ 256)
    (hd : Is ctx red Δ d vestingDatumTy dv) (is : v.Is dv) (hi : Is ctx red Δ it .u64 (.uint i)) (h : CRL.Accepts ctx red Δ (cancel d it)) :
    Settled t i own v := by
  obtain ⟨signs, pays⟩ : CRL.Holds ctx red Δ _ ∧ CRL.Holds ctx red Δ _ := accepts_rules h
  obtain ⟨_, i0, rfl⟩ := is_field (i := 0) hd rfl is.1
  obtain ⟨cv, i1, c⟩ := is_field (i := 1) hd rfl is.2.1
  obtain ⟨_, i4, rfl⟩ := is_field (i := 4) hd rfl is.2.2.1
  dsimp only at signs pays
  obtain ⟨x, e, signs⟩ := holds_has i1 signs
  cases hc : v.canceller with
  | none => rw [hc] at c; subst e; cases c
  | some who =>
    rw [hc] at c
    obtain ⟨_, e', rfl⟩ := c
    rw [e] at e'
    cases e'
    refine .inr ⟨who, hc, s.signers ▸ holds_signedBy is_bound signs, ?_⟩
    obtain ⟨y, e, h⟩ := holds_has (is_at is_inputs hi) pays
    rw [s.inputs, List.getElem?_map, hown] at e
    cases e
    have inX := is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (objectTy, objectView own))
    obtain ⟨σ, h⟩ := gives_matchOpt okNe h
    have diff : ∀ r, At ctx red ((objectTy, objectView own) :: Δ) (sub (heldOf (get (bound Δ.length) 6) (get d 4)) (unvested d)) (.option σ) (.ok r) →
        (r = .null ∧ quantityOf v.asset own.resources < v.unvested t.effectiveTimeMs) ∨
          ∃ b, r = someVal (.bytes b) ∧ fromBigEndian b = quantityOf v.asset own.resources - v.unvested t.effectiveTimeMs := fun r g => by
      obtain ⟨_, _, _, _, gx, gy, _, e⟩ := inv_sub g
      obtain ⟨p, rfl, ep⟩ := heldOf_is (is_get (i := 6) inX rfl (by shows)) i4.push once small ⟨_, gx⟩
      obtain ⟨q, rfl, eq_⟩ := gives_unvested hd.push is ⟨_, gy⟩
      rw [s.now] at eq_
      simp only [arith, asNat, ep, eq_, ↓reduceIte, EvalResult.ok.injEq] at e
      split at e
      · exact .inl ⟨e.symm, by assumption⟩
      · split at e
        · rename_i fits
          exact .inr ⟨_, e.symm, by rw [fromBigEndian_bigEndian, Nat.mod_eq_of_lt (by simpa using fits)]⟩
        · rename_i big
          exfalso
          exact big (by have := quantityOf_small (r := v.asset) once small; simpa using (by omega : quantityOf v.asset own.resources - v.unvested t.effectiveTimeMs < 2 ^ 256))
    rcases h with ⟨g, _⟩ | ⟨x, g, h⟩
    · rcases diff _ g with ⟨_, lt⟩ | ⟨_, e, _⟩
      · exact .inl (by omega)
      · cases e
    · rcases diff _ g with ⟨e, _⟩ | ⟨b, e, same⟩
      · cases e
      · cases e
        have inDue := is_bound (ctx := ctx) (red := red) (Δ := (objectTy, objectView own) :: Δ) (p := (σ, .bytes b))
        rcases holds_or2 h with none_ | h
        · exact .inl (by have := zero_amount rfl same inDue none_; omega)
        · obtain ⟨all_, one⟩ := holds_and2 h
          refine .inr ⟨holds_paid s (hi.push2) i0.push2 all_, ?_⟩
          obtain ⟨y, hy, p, h⟩ := holds_any is_outputs one
          rw [s.outputs] at hy
          obtain ⟨⟨o, q⟩, mem, rfl⟩ := List.mem_map.mp hy
          have inO := is_bound (ctx := ctx) (red := red) (Δ := p :: (σ, .bytes b) :: (objectTy, objectView own) :: Δ) (p := (outputTy, outputView o q))
          obtain ⟨mine, enough⟩ := holds_and2 h
          obtain ⟨_, _, m, n, gx, gy, ex, ey, le⟩ := holds_le_of enough
          cases (inDue.inside [_, _]).gives gx
          obtain ⟨n', e, le'⟩ := heldOf_le (is_get (i := 7) inO rfl (by shows)) (i4.inside [_, _, _, _]) gy
          rw [e] at ey
          cases ey
          simp only [asNat, Option.some.injEq] at ex
          exact ⟨(o, q), mem, holds_allocatedTo inO (hi.inside [_, _, _, _]) mine, by change _ ≤ quantityOf v.asset o.resources; omega⟩

theorem accepts_vesting {i : Nat} {own : VersionedObject} {τ : Ty} (s : Sees t (.input i) ref ctx) (hown : t.loaded.inputs[i]? = some own)
    (once : (own.resources.map (·.resourceId)).Nodup) (small : ∀ e ∈ own.resources, e.quantity < 2 ^ 256) (is : v.Is ctx.targetDatumVal)
    (h : Res ctx vestingRedeemerTy [vestingRedeemerTy, vestingDatumTy] [ctx.redeemerVal, ctx.targetDatumVal] (body 2) τ (.done .accept)) :
    Settled t i own v := by
  have run : CRL.Accepts ctx vestingRedeemerTy [(vestingRedeemerTy, ctx.redeemerVal), (vestingDatumTy, ctx.targetDatumVal)] body := ⟨_, h⟩
  have it := is_target (ctx := ctx) (red := vestingRedeemerTy) (Δ := [(vestingRedeemerTy, ctx.redeemerVal), (vestingDatumTy, ctx.targetDatumVal)])
  rw [s.target] at it
  have run := gives_case doneNe it (k := 1) rfl (by decide) run rfl
  have hd : Is ctx vestingRedeemerTy [(vestingRedeemerTy, ctx.redeemerVal), (vestingDatumTy, ctx.targetDatumVal)] (bound 0) vestingDatumTy ctx.targetDatumVal :=
    (is_bound (Δ := []) (p := (vestingDatumTy, ctx.targetDatumVal))).push
  have hr := is_bound (ctx := ctx) (red := vestingRedeemerTy) (Δ := [(vestingDatumTy, ctx.targetDatumVal)]) (p := (vestingRedeemerTy, ctx.redeemerVal))
  have hi := is_bound (ctx := ctx) (red := vestingRedeemerTy) (Δ := [(vestingRedeemerTy, ctx.redeemerVal), (vestingDatumTy, ctx.targetDatumVal)]) (p := (.u64, .uint i))
  obtain ⟨k, name, σ, y, arm, _, hk, harm, run⟩ := gives_cases doneNe hr.push run
  match k, hk, harm with
  | 0, _, harm => cases harm; exact accepts_cancel s hown once small hd.push2 is hi.push run
  | 1, _, harm => cases harm; exact accepts_claim s hown hd.push2 is hi.push run
  | k+2, hk, _ => simp at hk

end rules

/-- **What has not vested stays, and what has goes to the beneficiary.** In any accepted transition, with
    whatever other inputs, outputs and programs, an input guarded by the vesting program was settled in
    one of two ways. The beneficiary signed, and an output continues it under the same guard and terms
    with at least what has not vested, if anything has not. Or the canceller its terms name signed, and
    the outputs allocated to it are the beneficiary's alone, one of them with at least all it held but
    what has not vested.

    `good` holds in every state a ledger comes to (`good_run`). `known` says the ledger's program under
    the guard's reference is the vesting program: references are hashes of programs, so this is where
    collision resistance enters. -/
theorem vesting_keeps {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (good : Good s)
    (h : transition c s tx = .accepted a) {i : Nat} {o : VersionedObject} (ho : a.authorized.loaded.inputs[i]? = some o)
    {ref : Digest32} (guard : o.ownership.program = some ref)
    (known : (knownTo s tx.body a.authorized.published).program ref = some vesting) :
    ∃ d v, decodeLedgerCbor o.datum = .ok d ∧ Vesting.Is v d ∧ Settled (seen c s tx a) i o v := by
  obtain ⟨_, ref', guard', judged⟩ := guarded_accepts h ho (by simp [guard])
  obtain rfl : ref' = ref := by simpa [guard] using guard'.symm
  obtain ⟨ctx, raw, τ, sees, hraw, dec, ok, inputs, res⟩ := ran_sees known judged
  have : raw = o.datum := by
    simp only [targetDatum, checkedView, ho, Except.ok.injEq] at hraw
    exact hraw.symm
  subst this
  obtain ⟨v, is⟩ := Vesting.read (d := 30) ok
  refine ⟨_, v, dec, is, accepts_vesting sees ho (good.entries o (inputs_live h ho).1) (fun e he => ?_) is res⟩
  exact inputs o (List.mem_of_getElem? ho) e he

end VestingProgram
end ChronologLedger

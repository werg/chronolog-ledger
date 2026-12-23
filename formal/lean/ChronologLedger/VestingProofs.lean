import ChronologLedger.KitTerms

/-!
# What the vesting program guarantees

For every accepted transition that consumes an input the vesting program guards, whatever else it does
(`vesting_keeps`). Either the beneficiary signed, and what has not vested stays: an output continues that
input under the same guard and terms and holds at least that much. Or the canceller the terms name
signed, and what has vested goes to the beneficiary: every output allocated to that input is theirs
alone, and one of them holds at least that much.

`unvested_falls` and `unvested_before_cliff` say what "not vested" means over time.
-/


namespace ChronologLedger

open CRL Build Bridge Kit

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
variable {ctx : TransitionContext} {red : Ty} {Δ : Scope} {d : Term} {dv w : Val} {v : Vesting} {t : CheckedTx} {place : PredicateTarget} {ref : Digest32}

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

/-- What a settled vesting came to: a claim, or a cancellation. -/
def Settled (t : CheckedTx) (i : Nat) (own : VersionedObject) (v : Vesting) : Prop :=
  (v.beneficiary ∈ t.body.requiredSigners ∧
    (v.unvested t.effectiveTimeMs = 0 ∨ Stays t i own v.asset (v.unvested t.effectiveTimeMs))) ∨
  ∃ c, v.canceller = some c ∧ c ∈ t.body.requiredSigners ∧
    (quantityOf v.asset own.resources ≤ v.unvested t.effectiveTimeMs ∨
      Paid t i v.beneficiary v.asset (quantityOf v.asset own.resources - v.unvested t.effectiveTimeMs))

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
  obtain ⟨ctx, raw, τ, sees, hraw, dec, ok, inputs, _, res⟩ := ran_sees known judged
  have : raw = o.datum := by
    simp only [targetDatum, checkedView, ho, Except.ok.injEq] at hraw
    exact hraw.symm
  subst this
  obtain ⟨v, is⟩ := Vesting.read (d := 30) ok
  refine ⟨_, v, dec, is, accepts_vesting sees ho (good.entries o (inputs_live h ho).1) (fun e he => ?_) is res⟩
  exact inputs o (List.mem_of_getElem? ho) e he

end VestingProgram
end ChronologLedger

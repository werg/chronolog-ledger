import ChronologLedger.EscrowV1
import ChronologLedger.Conservation

/-!
Escrow safety over the ledger transition.

The theorems in `Theorems.lean` about `escrowDecision` speak about the kernel guard in
isolation. This file states escrow safety for accepted ledger transitions,
`transition (escrowInterpreter pinned) c s tx = .accepted next f fuel`: whenever such a
transition consumes a live object guarded by a predicate, the guard is the pinned escrow
program, a redeemer targets that object, the CRL evaluator accepts `escrow_v1` on the
context the ledger built, the kernel allocation accepts, and the committed state pays the
escrowed amount to the seller (release, before the deadline) or to the buyer (refund,
after the deadline or with the seller's signature) and to no one else.

The connection to the CRL program needs no assumption: `escrowInterpreter` runs the
evaluator and requires both its `accept` and the kernel guard. The one evaluator fact the
kernel guard does not cover, that `escrow_v1` refuses an `Init` redeemer aimed at an
input, is proved by evaluating the checked program (`escrow_init_input_rejected`).
-/

namespace ChronologLedger

open CRL

/-! ## Lawful equality for the derived `BEq` instances used by the kernel checks -/

private theorem target_beq_input (x y : Nat) :
    (PredicateTarget.input x == .input y) = (x == y) := rfl
private theorem target_beq_output (x y : Nat) :
    (PredicateTarget.output x == .output y) = (x == y) := rfl
private theorem target_beq_delta (x y : Nat) :
    (PredicateTarget.resourceDelta x == .resourceDelta y) = (x == y) := rfl

instance : LawfulBEq PredicateTarget where
  eq_of_beq {a b} h := by
    cases a <;> cases b
    all_goals first
      | (rw [target_beq_input, beq_iff_eq] at h; rw [h])
      | (rw [target_beq_output, beq_iff_eq] at h; rw [h])
      | (rw [target_beq_delta, beq_iff_eq] at h; rw [h])
      | exact absurd (h : false = true) Bool.false_ne_true
  rfl {a} := by
    cases a
    · exact (target_beq_input _ _).trans (beq_self_eq_true _)
    · exact (target_beq_output _ _).trans (beq_self_eq_true _)
    · exact (target_beq_delta _ _).trans (beq_self_eq_true _)

private theorem entry_beq (a b : ResourceEntry) :
    (a == b) = (a.resourceId == b.resourceId && a.fungibleAmount == b.fungibleAmount) := rfl

instance : LawfulBEq ResourceEntry where
  eq_of_beq {a b} h := by
    rw [entry_beq, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    cases a
    cases b
    simp only at h
    rw [h.1, h.2]
  rfl {a} := by simp [entry_beq]

/-! ## Monadic list lemmas -/

theorem mapM_ok_map {α β γ : Type} {f : α → Result β} (g : β → γ) (h : α → γ)
    (step : ∀ x y, f x = .ok y → g y = h x) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = .ok ys → ys.map g = xs.map h
  | [], ys, e => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at e
    subst e
    rfl
  | x :: xs, ys, e => by
    simp only [List.mapM_cons] at e
    cases hx : f x with
    | error _ => simp [hx, bind, Except.bind] at e
    | ok y =>
      cases hr : xs.mapM f with
      | error _ => simp [hx, hr, bind, Except.bind] at e
      | ok rest =>
        simp only [hx, hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at e
        subst e
        simp [step x y hx, mapM_ok_map g h step xs rest hr]

theorem mapM_ok_length {α β : Type} {f : α → Result β} (xs : List α) (ys : List β)
    (e : xs.mapM f = .ok ys) : ys.length = xs.length := by
  have := congrArg List.length (mapM_ok_map (fun _ => ()) (fun _ => ()) (fun _ _ _ => rfl) xs ys e)
  simpa using this

theorem mapM_ok_getElem? {α β : Type} {f : α → Result β} :
    ∀ (xs : List α) (ys : List β), xs.mapM f = .ok ys →
      ∀ (i : Nat) (x : α), xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = .ok y
  | [], _, _, i, x, hx => by simp at hx
  | a :: xs, ys, e, i, x, hx => by
    simp only [List.mapM_cons] at e
    cases ha : f a with
    | error _ => simp [ha, bind, Except.bind] at e
    | ok y =>
      cases hr : xs.mapM f with
      | error _ => simp [ha, hr, bind, Except.bind] at e
      | ok rest =>
        simp only [ha, hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at e
        subst e
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx
          exact ⟨y, rfl, ha⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at hx ⊢
          exact mapM_ok_getElem? xs rest hr i x hx

/-- In a state with unique references, a reference names at most one live object. -/
theorem unique_ref : ∀ {os : List VersionedObject}, UniqueRefs os →
    ∀ {a b : VersionedObject}, a ∈ os → b ∈ os → a.ref = b.ref → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | o :: os, u, a, b, ha, hb, e => by
    simp only [UniqueRefs, List.map_cons, List.nodup_cons] at u
    have notIn : ∀ x ∈ os, x.ref ≠ o.ref := fun x hx eq => u.1 (eq ▸ List.mem_map_of_mem hx)
    rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
    · rw [ha, hb]
    · exact absurd (ha ▸ e).symm (notIn b hb)
    · exact absurd (hb ▸ e) (notIn a ha)
    · exact unique_ref u.2 ha hb e

/-! ## Anatomy of an accepted transition (any interpreter) -/

/-- Every invocation in a successful predicate run stayed within its fuel limit and returned
    a non-error decision. -/
theorem runPredicates_ok (run : PredicateInterpreter) (f : Frozen) :
    ∀ (pairs : List ((PredicateTarget × Digest32) × TargetedRedeemer)) (used : Nat)
      (effects : List Payout) (n : Nat) (out : List Payout),
      runPredicates run f used effects pairs = (n, .ok out) →
      ∀ q ∈ pairs, (run f q.1.2 q.2).steps ≤ q.2.fuelLimit ∧
        ∃ x, (run f q.1.2 q.2).result = .ok x
  | [], _, _, _, _, _, q, mem => by cases mem
  | ((t, ref), r) :: rest, used, effects, n, out, h, q, mem => by
    simp only [runPredicates] at h
    split at h
    · cases h
    · rename_i fits
      split at h
      · cases h
      · rename_i hres
        rcases List.mem_cons.mp mem with e | e
        · subst e
          exact ⟨Nat.le_of_not_gt fits, _, hres⟩
        · exact runPredicates_ok run f rest _ _ n out h q e
      · rename_i hres
        rcases List.mem_cons.mp mem with e | e
        · subst e
          exact ⟨Nat.le_of_not_gt fits, _, hres⟩
        · exact runPredicates_ok run f rest _ _ n out h q e

/-- The redeemer targets are exactly the required targets, in order. -/
theorem checkTargets_ok (required : List (PredicateTarget × Digest32)) (rs : List TargetedRedeemer)
    (h : checkTargets required rs = .ok ()) : rs.map (·.target) = required.map Prod.fst := by
  unfold checkTargets at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' (first | contradiction | split at h)
  rename_i same
  simpa using same

theorem zip_target : ∀ {required : List (PredicateTarget × Digest32)} {rs : List TargetedRedeemer},
    rs.map (·.target) = required.map Prod.fst →
    ∀ q ∈ required, ∃ r, (q, r) ∈ required.zip rs ∧ r.target = q.1
  | [], _, _, q, mem => by cases mem
  | _ :: _, [], h, _, _ => by simp at h
  | p :: ps, r :: rs, h, q, mem => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp mem with e | e
    · subst e
      exact ⟨r, by simp, h.1⟩
    · obtain ⟨r', hz, ht⟩ := zip_target h.2 q e
      exact ⟨r', by simp [hz], ht⟩

/-- A consumed input guarded by a predicate requires a redeemer for its input index. -/
theorem required_input (s : LedgerState) (f : Frozen) (i : Nat) (o : VersionedObject)
    (ref : Digest32) (hi : f.inputs[i]? = some o)
    (guarded : (∃ p chk, o.ownership = .ownedByPredicate ref p chk) ∨
      ∃ dom p, o.ownership = .sharedByPredicate dom ref p) :
    (PredicateTarget.input i, ref) ∈ requiredPredicates s f := by
  unfold requiredPredicates
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(o, i), ?_, ?_⟩))
  · exact List.mem_zipIdx_iff_getElem?.mpr hi
  · rcases guarded with ⟨p, chk, h⟩ | ⟨dom, p, h⟩ <;> simp [h]

theorem accepted_parts (run : PredicateInterpreter) (c : BatchContext) (s next : LedgerState)
    (tx : TransitionIntent) (fl : Flows) (fuel : Nat)
    (accepted : transition run c s tx = .accepted next fl fuel) :
    ∃ p t, precheck c s tx = .ok p ∧ prepareTransition c s tx p = .ok t ∧
      checkTargets (requiredPredicates s t.frozen) t.frozen.body.redeemersByTarget = .ok () ∧
      ∃ n effects, runPredicates run t.invocation 0 []
          ((requiredPredicates s t.frozen).zip t.frozen.body.redeemersByTarget) = (n, .ok effects) ∧
        commit s t effects = .ok next := by
  unfold transition at accepted
  split at accepted
  · contradiction
  split at accepted
  · contradiction
  split at accepted
  · contradiction
  split at accepted
  · split at accepted
    · contradiction
    split at accepted
    · contradiction
    · rename_i p hp _ _ t ht _ _ _ _ n nxt hfin
      cases accepted
      refine ⟨p, t, hp, ht, ?_⟩
      unfold finishTransition at hfin
      simp only at hfin
      split at hfin
      · cases hfin
      · rename_i targets
        split at hfin
        · cases hfin
        · rename_i effects hrun
          simp only [Prod.mk.injEq] at hfin
          exact ⟨targets, _, effects, hrun, hfin.2⟩
  · contradiction

theorem wellFormed_domain (c : BatchContext) (tx : TransitionIntent)
    (h : intentWellFormed c tx = true) : tx.body.domainId = c.domainId := by
  simp only [intentWellFormed, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.2

/-- `precheck` binds the intent to the batch's domain and materializes its outputs. -/
theorem precheck_outputs (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) (p : Prepared)
    (h : precheck c s tx = .ok p) :
    materialize tx.body p.id = .ok p.outputs ∧ tx.body.domainId = c.domainId := by
  unfold precheck at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' (first | contradiction | split at h)
  all_goals
    cases h
    exact ⟨by assumption, wellFormed_domain c tx (by assumption)⟩

/-- Each materialized output carries its proposal's guard, resources and capability, and
    lives in the intent's domain. -/
theorem materialize_outputs (b : IntentBody) (id : Digest32) (outs : List VersionedObject)
    (h : materialize b id = .ok outs) :
    outs.map (·.ownership) = b.proposedOutputs.map (·.ownership) ∧
    outs.map (·.resources) = b.proposedOutputs.map (·.resources) ∧
    outs.map (·.capability) = b.proposedOutputs.map (·.capability) ∧
    ∀ o ∈ outs, o.domainId = b.domainId := by
  unfold materialize at h
  simp only [bind, Except.bind] at h
  split at h
  · contradiction
  rename_i refs hrefs
  have len : b.proposedOutputs.length ≤ refs.length := by
    unfold outputRefs at hrefs
    rw [mapM_ok_length _ _ hrefs, List.length_zipIdx]
    exact Nat.le_refl _
  let K := fun (o : ProposedObject) => (o.ownership, o.resources, o.capability, b.domainId)
  have hm := mapM_ok_map (fun (y : VersionedObject) => (y.ownership, y.resources, y.capability, y.domainId))
    (fun x => K x.2) ?step _ _ h
  case step =>
    intro ⟨r, o⟩ y hy
    simp only [pure, Except.pure] at hy
    repeat' (first | contradiction | split at hy)
    cases hy
    rfl
  have hk : outs.map (fun y => (y.ownership, y.resources, y.capability, y.domainId)) =
      b.proposedOutputs.map K := by
    rw [hm]
    have := congrArg (List.map K) (List.map_snd_zip len)
    rw [List.map_map] at this
    exact this
  have e1 := congrArg (List.map (·.1)) hk
  have e2 := congrArg (List.map (·.2.1)) hk
  have e3 := congrArg (List.map (·.2.2.1)) hk
  have e4 := congrArg (List.map (·.2.2.2)) hk
  simp only [List.map_map, Function.comp_def, K] at e1 e2 e3 e4
  refine ⟨e1, e2, e3, fun o mem => ?_⟩
  have := List.mem_map_of_mem (f := (·.domainId)) mem
  rw [e4] at this
  obtain ⟨_, _, eq⟩ := List.mem_map.mp this
  exact eq.symm

/-- `loadObjects` resolves each consumed reference to a live object of the intent's domain. -/
theorem load_frozen (c : BatchContext) (s : LedgerState) (b : IntentBody) (p : Prepared)
    (fr : Frozen) (h : loadObjects c s b p = .ok fr) :
    fr.batch = c ∧ fr.body = b ∧ fr.prep = p ∧ ∃ look : ObjectRef → Result VersionedObject,
      (∀ ℓ o, look ℓ = .ok o → o ∈ s.objects ∧ o.ref = ℓ ∧ o.domainId = b.domainId) ∧
      b.consumedInputs.mapM look = .ok fr.inputs := by
  unfold loadObjects at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · contradiction
  rename_i inputs hm
  have key : fr.batch = c ∧ fr.body = b ∧ fr.prep = p ∧ fr.inputs = inputs := by
    repeat' (first | contradiction | split at h)
    all_goals (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)
  obtain ⟨hc, hb, hp, hi⟩ := key
  refine ⟨hc, hb, hp, _, ?_, hi ▸ hm⟩
  intro ℓ o hl
  split at hl
  · rename_i found
    cases hl
    have hp := List.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨List.mem_of_find?_eq_some found, hp.1, hp.2⟩
  · contradiction

/-! ## The escrow interpreter -/

theorem contextFor_input (f : Frozen) (r : TargetedRedeemer) (i : Nat) (ctx : TransitionContext)
    (d : EscrowDatum) (a : EscrowRedeemer) (id : ObjectId)
    (target : r.target = .input i) (h : contextFor f r = .ok (ctx, d, a, id)) :
    ∃ o dom ref params, f.inputs[i]? = some o ∧ o.ownership = .sharedByPredicate dom ref params ∧
      decodeLedgerCbor o.datum = .ok ctx.targetDatumVal ∧ parseDatum ctx.targetDatumVal = some d ∧
      decodeLedgerCbor r.redeemer = .ok ctx.redeemerVal ∧ parseAction ctx.redeemerVal = some a ∧
      ctx.target = variantVal "Input" (.uint i) ∧ ctx.effectiveTimeMs = f.batch.effectiveTimeMs ∧
      checkContext escrow_v1 ctx = true ∧ id = o.ref.objectId := by
  unfold contextFor at h
  rw [target] at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' (first | contradiction | split at h)
  cases h
  exact ⟨_, _, _, _, by assumption, by assumption, by assumption, by assumption, by assumption,
    by assumption, rfl, rfl, by assumption, rfl⟩

/-- A non-error decision of the escrow interpreter: the predicate is the pinned program,
    the CRL evaluator accepted it on the ledger-built context, and the kernel allocation
    accepted. -/
theorem escrowInterpreter_ok (pinned : Digest32) (f : Frozen) (ref : Digest32)
    (r : TargetedRedeemer) (x : Option Payout) (h : (escrowInterpreter pinned f ref r).result = .ok x) :
    ref = pinned ∧ ∃ ctx d a id e, contextFor f r = .ok (ctx, d, a, id) ∧
      checkProgram escrow_v1 = some e ∧
      ((plan e).run ctx [ctx.redeemerVal, ctx.targetDatumVal]).value = .done .accept ∧
      escrowAllocation f.body d ctx.effectiveTimeMs id a = .ok x := by
  unfold escrowInterpreter at h
  split at h
  · cases h
  rename_i same
  refine ⟨by simpa using same, ?_⟩
  split at h
  · cases h
  · cases h
  · rename_i ctx d a id e hctx he
    refine ⟨ctx, d, a, id, e, hctx, he, ?_⟩
    simp only [escrowDecision] at h
    split at h
    · exact ⟨by assumption, h⟩
    · cases h
    · cases h

theorem parseAction_init (w : Val) (h : parseAction w = some .init) : ∃ x, w = variantVal "Init" x := by
  unfold parseAction at h
  simp only [bind, Option.bind, guard, pure] at h
  repeat' (first | contradiction | split at h)
  all_goals first | exact ⟨_, rfl⟩ | cases h

/-- `escrow_v1` type-checks, so the bridge below is not vacuous. -/
theorem escrow_program_checks : (checkProgram escrow_v1).isSome = true := by decide +kernel

private def initOnInput (ctx : TransitionContext) (datum : Val) : EvalResult :=
  match checkProgram escrow_v1 with
  | some e => ((plan e).run ctx [ctx.redeemerVal, datum]).value
  | none => .typeErr

/-- Bridge from the CRL evaluator: `escrow_v1` refuses an `Init` redeemer aimed at a
    consumed input with code 1001 (`escrow:wrong_target_mode`), for every context and datum.
    Proved by evaluating the checked program. -/
theorem escrow_init_input_rejected (e : Checked) (he : checkProgram escrow_v1 = some e)
    (ctx : TransitionContext) (i : Nat) (x datum : Val)
    (target : ctx.target = variantVal "Input" (.uint i))
    (redeemer : ctx.redeemerVal = variantVal "Init" x) :
    ((plan e).run ctx [ctx.redeemerVal, datum]).value = .done (.reject 1001) := by
  have key : initOnInput ctx datum = .done (.reject 1001) := by
    cases ctx
    subst target redeemer
    with_unfolding_all rfl
  simpa [initOnInput, he] using key

theorem restrictedPayout_ok (b : IntentBody) (d : EscrowDatum) (who : PrincipalId) (id : ObjectId)
    (kind : String) (x : Option Payout) (h : restrictedPayout b d who id kind = .ok x) :
    b.consumedInputs.length = 1 ∧ b.resourceDeltas = [] ∧ ∃ po, b.proposedOutputs = [po] ∧
      po.ownership = .ownedByPrincipal who ∧ po.capability = none ∧
      po.resources = [⟨d.resourceId, d.amount⟩] := by
  unfold restrictedPayout at h
  split at h
  · cases h
  rename_i shape
  simp only [not_or, Decidable.not_not] at shape
  split at h
  · cases h
  rename_i owner
  split at h
  · rename_i po hpo
    split at h
    · cases h
    rename_i cap
    split at h
    · rename_i res
      refine ⟨shape.1, List.eq_nil_of_length_eq_zero shape.2.1, po, hpo, ?_, ?_, eq_of_beq res⟩
      · simp only [Decidable.not_not, hpo, List.map_cons, List.map_nil, List.cons.injEq,
          and_true] at owner
        exact owner
      · simpa using cap
    · cases h
  · cases h

theorem escrowAllocation_ok (b : IntentBody) (d : EscrowDatum) (now : Nat) (id : ObjectId)
    (a : EscrowRedeemer) (x : Option Payout) (h : escrowAllocation b d now id a = .ok x) :
    match a with
    | .init => True
    | .release _ => now < d.deadlineMs ∧ ∃ y, restrictedPayout b d d.seller id "escrow.released" = .ok y
    | .refund => (d.deadlineMs ≤ now ∨ d.seller ∈ b.requiredSigners) ∧
        ∃ y, restrictedPayout b d d.buyer id "escrow.refunded" = .ok y := by
  cases a with
  | init => trivial
  | release both =>
    simp only [escrowAllocation] at h
    split at h
    · cases h
    · rename_i early
      exact ⟨Nat.lt_of_not_le early, x, h⟩
  | refund =>
    simp only [escrowAllocation] at h
    split at h
    · cases h
    · rename_i allowed
      refine ⟨?_, x, h⟩
      by_cases late : d.deadlineMs ≤ now
      · exact Or.inl late
      · exact Or.inr (Decidable.byContradiction fun unsigned =>
          allowed ⟨Nat.lt_of_not_le late, unsigned⟩)

/-! ## Escrow safety of accepted transitions -/

/-- The transaction spends exactly the escrow object `o` and replaces it with one plain
    object owned by `who` that holds exactly the escrowed amount and no capability. Every
    other live object is kept unchanged. -/
def PaysOut (s next : LedgerState) (tx : TransitionIntent) (o : VersionedObject) (d : EscrowDatum)
    (who : PrincipalId) : Prop :=
  tx.body.consumedInputs = [o.ref] ∧ tx.body.resourceDeltas = [] ∧
  ∃ out, next.objects = out :: s.objects.filter (fun x => x.ref != o.ref) ∧
    out.ownership = .ownedByPrincipal who ∧ out.capability = none ∧
    out.resources = [⟨d.resourceId, d.amount⟩]

private theorem pays_out (c : BatchContext) (s next : LedgerState) (tx : TransitionIntent)
    (p : Prepared) (t : CheckedTransition) (effects : List Payout) (o : VersionedObject)
    (d : EscrowDatum) (who : PrincipalId) (kind : String) (id : ObjectId) (y : Option Payout)
    (hp : precheck c s tx = .ok p) (hprep : t.frozen.prep = p) (hbody : t.frozen.body = tx.body)
    (hcommit : commit s t effects = .ok next) (spent : o.ref ∈ tx.body.consumedInputs)
    (payout : restrictedPayout tx.body d who id kind = .ok y) :
    PaysOut s next tx o d who := by
  obtain ⟨one, noDeltas, po, single, owner, cap, res⟩ := restrictedPayout_ok _ _ _ _ _ _ payout
  have inputs : tx.body.consumedInputs = [o.ref] := by
    match h : tx.body.consumedInputs, one, spent with
    | [r], _, mem =>
      rw [List.mem_singleton] at mem
      rw [mem]
  obtain ⟨mat, _⟩ := precheck_outputs c s tx p hp
  obtain ⟨own, rs, caps, _⟩ := materialize_outputs _ _ _ mat
  rw [single] at own rs caps
  refine ⟨inputs, noDeltas, ?_⟩
  have len : p.outputs.length = 1 := by simpa using congrArg List.length own
  obtain ⟨out, hout⟩ := List.length_eq_one_iff.mp len
  rw [hout] at own rs caps
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at own rs caps
  refine ⟨out, ?_, own.trans owner, caps.trans cap, rs.trans res⟩
  rw [commit_objects s t effects next hcommit, hprep, hout, hbody, inputs]
  simp only [List.singleton_append, List.cons.injEq, true_and]
  apply List.filter_congr
  intro x _
  by_cases e : x.ref = o.ref <;> simp [e]

/-- **Escrow safety over the ledger.** Let an accepted transition run the escrow
    interpreter pinned to `pinned`, in a state whose live objects have unique references.
    If it consumes a live object `o` guarded by a predicate `ref`, then `ref` is the pinned
    escrow program, the object's datum decodes to an escrow datum `d`, a redeemer `r` of the
    intent targets `o` and decodes to an action `a`, the CRL evaluator accepts `escrow_v1` on
    the context built from these values and the batch time, and:
    * `a` is not `Init`;
    * a release happens strictly before the deadline and pays the seller;
    * a refund happens at or after the deadline, or carries the seller's signature, and pays
      the buyer.
    In both cases the payout is exactly the escrowed amount, in one plain object, and nothing
    else is spent, minted or burned. -/
theorem escrow_spend_sound (pinned : Digest32) (c : BatchContext) (s next : LedgerState)
    (tx : TransitionIntent) (fl : Flows) (fuel : Nat) (unique : UniqueRefs s.objects)
    (accepted : transition (escrowInterpreter pinned) c s tx = .accepted next fl fuel)
    (o : VersionedObject) (live : o ∈ s.objects) (spent : o.ref ∈ tx.body.consumedInputs)
    (ref : Digest32)
    (guarded : (∃ p chk, o.ownership = .ownedByPredicate ref p chk) ∨
      ∃ dom p, o.ownership = .sharedByPredicate dom ref p) :
    ref = pinned ∧ ∃ (d : EscrowDatum) (a : EscrowRedeemer) (r : TargetedRedeemer)
      (ctx : TransitionContext),
      decodeLedgerCbor o.datum = .ok ctx.targetDatumVal ∧ parseDatum ctx.targetDatumVal = some d ∧
      r ∈ tx.body.redeemersByTarget ∧ r.target = .input 0 ∧
      decodeLedgerCbor r.redeemer = .ok ctx.redeemerVal ∧ parseAction ctx.redeemerVal = some a ∧
      ctx.target = variantVal "Input" (.uint 0) ∧ ctx.effectiveTimeMs = c.effectiveTimeMs ∧
      CRL.evalProgram escrow_v1 ctx = .done .accept ∧
      match a with
      | .init => False
      | .release _ => c.effectiveTimeMs < d.deadlineMs ∧ PaysOut s next tx o d d.seller
      | .refund => (d.deadlineMs ≤ c.effectiveTimeMs ∨ d.seller ∈ tx.body.requiredSigners) ∧
          PaysOut s next tx o d d.buyer := by
  obtain ⟨p, t, hp, ht, htargets, n, effects, hrun, hcommit⟩ :=
    accepted_parts _ c s next tx fl fuel accepted
  obtain ⟨hbatch, hbody, hprep, look, sound, hmap⟩ :=
    load_frozen c s tx.body p t.frozen (prepare_loads c s tx p t ht)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp spent
  obtain ⟨o', ho', hlook⟩ := mapM_ok_getElem? _ _ hmap i o.ref hi
  obtain ⟨mem', ref', _⟩ := sound _ _ hlook
  rw [unique_ref unique mem' live ref'] at ho'
  obtain ⟨r, hz, hrt⟩ := zip_target (checkTargets_ok _ _ htargets) _
    (required_input s t.frozen i o ref ho' guarded)
  obtain ⟨_, x, hx⟩ := runPredicates_ok _ _ _ _ _ _ _ hrun _ hz
  obtain ⟨hpin, ctx, d, a, id, e, hctx, he, haccept, halloc⟩ := escrowInterpreter_ok _ _ _ _ _ hx
  obtain ⟨o2, _, _, _, ho2, _, hdec, hpd, hdecw, hpa, htarget, htime, hcc, _⟩ :=
    contextFor_input _ _ i ctx d a id hrt hctx
  -- The predicates run on the batch extended by the granted caps; inputs, body and time are those
  -- of the loaded transition.
  change t.frozen.inputs[i]? = some o2 at ho2
  change ctx.effectiveTimeMs = t.frozen.batch.effectiveTimeMs at htime
  change escrowAllocation t.frozen.body d ctx.effectiveTimeMs id a = .ok x at halloc
  rw [ho'] at ho2
  cases ho2
  rw [hbody, htime, hbatch] at halloc
  have hrmem : r ∈ tx.body.redeemersByTarget := hbody ▸ (List.of_mem_zip hz).2
  have hlen : tx.body.consumedInputs.length = 1 → i = 0 := fun one => by
    have := (List.getElem?_eq_some_iff.mp hi).1
    omega
  have eval : CRL.evalProgram escrow_v1 ctx = .done .accept := by
    simp only [CRL.evalProgram, he, hcc, ↓reduceIte, CRL.evalExpr]
    exact haccept
  have now : ctx.effectiveTimeMs = c.effectiveTimeMs := htime.trans (hbatch ▸ rfl)
  have alloc := escrowAllocation_ok _ _ _ _ _ _ halloc
  cases a with
  | init =>
    exfalso
    obtain ⟨w, hw⟩ := parseAction_init _ hpa
    rw [escrow_init_input_rejected e he ctx i w _ htarget hw] at haccept
    cases haccept
  | release both =>
    obtain ⟨early, y, payout⟩ := alloc
    have i0 := hlen (restrictedPayout_ok _ _ _ _ _ _ payout).1
    subst i0
    exact ⟨hpin, d, _, r, ctx, hdec, hpd, hrmem, hrt, hdecw, hpa, htarget, now, eval, early,
      pays_out c s next tx p t effects o d _ _ _ _ hp hprep hbody hcommit spent payout⟩
  | refund =>
    obtain ⟨allowed, y, payout⟩ := alloc
    have i0 := hlen (restrictedPayout_ok _ _ _ _ _ _ payout).1
    subst i0
    exact ⟨hpin, d, _, r, ctx, hdec, hpd, hrmem, hrt, hdecw, hpa, htarget, now, eval, allowed,
      pays_out c s next tx p t effects o d _ _ _ _ hp hprep hbody hcommit spent payout⟩

/-- Corollary: an accepted transition that spends an escrow-guarded object replaces it with
    exactly one plain object holding the escrowed amount, owned either by the seller strictly
    before the deadline, or by the buyer at or after the deadline or with the seller's
    signature. No other party can be paid. -/
theorem escrow_pays_only_parties (pinned : Digest32) (c : BatchContext) (s next : LedgerState)
    (tx : TransitionIntent) (fl : Flows) (fuel : Nat) (unique : UniqueRefs s.objects)
    (accepted : transition (escrowInterpreter pinned) c s tx = .accepted next fl fuel)
    (o : VersionedObject) (live : o ∈ s.objects) (spent : o.ref ∈ tx.body.consumedInputs)
    (ref : Digest32)
    (guarded : (∃ p chk, o.ownership = .ownedByPredicate ref p chk) ∨
      ∃ dom p, o.ownership = .sharedByPredicate dom ref p) :
    ∃ (d : EscrowDatum) (v : Val), decodeLedgerCbor o.datum = .ok v ∧ parseDatum v = some d ∧
      ∃ out, next.objects = out :: s.objects.filter (fun x => x.ref != o.ref) ∧
        out.capability = none ∧ out.resources = [⟨d.resourceId, d.amount⟩] ∧
        ((out.ownership = .ownedByPrincipal d.seller ∧ c.effectiveTimeMs < d.deadlineMs) ∨
         (out.ownership = .ownedByPrincipal d.buyer ∧
           (d.deadlineMs ≤ c.effectiveTimeMs ∨ d.seller ∈ tx.body.requiredSigners))) := by
  obtain ⟨_, d, a, _, ctx, hdec, hpd, _, _, _, _, _, _, _, rest⟩ :=
    escrow_spend_sound pinned c s next tx fl fuel unique accepted o live spent ref guarded
  cases a with
  | init => exact rest.elim
  | release _ =>
    obtain ⟨early, _, _, out, hnext, owner, cap, res⟩ := rest
    exact ⟨d, _, hdec, hpd, out, hnext, cap, res, Or.inl ⟨owner, early⟩⟩
  | refund =>
    obtain ⟨allowed, _, _, out, hnext, owner, cap, res⟩ := rest
    exact ⟨d, _, hdec, hpd, out, hnext, cap, res, Or.inr ⟨owner, allowed⟩⟩

end ChronologLedger

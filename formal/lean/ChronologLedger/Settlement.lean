import ChronologLedger.History

/-!
# Allocation and effects

An output settles at most one input, and only one a predicate guards; the effects of an accepted
transition are exactly its guarded consumptions, in input order. And no transition past its first stage
counts more than the ledger allows (`fuel_bounded`).
-/

namespace ChronologLedger

/-- **An output has at most one allocated input**, and that input is guarded by a predicate. Being
    one optional index, an allocation cannot name two; what the kernel adds is that it names a real
    guarded input. -/
theorem allocation_unique {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) {o : ProposedObject} (ho : o ∈ tx.body.proposedOutputs) {i : Nat}
    (hi : o.allocatedTo = some i) :
    (∀ j, o.allocatedTo = some j → j = i) ∧
    ∃ x, a.authorized.loaded.inputs[i]? = some x ∧ x.ownership.program.isSome = true := by
  refine ⟨fun j hj => by simpa [hi] using hj.symm, ?_⟩
  have g := (read_ok (accepted_stages h).readOk).guards o ho i hi
  cases hx : a.authorized.loaded.inputs[i]? with
  | none => simp [hx] at g
  | some x => exact ⟨x, rfl, by simpa [hx] using g⟩

/-- Outputs allocated to different inputs are different outputs. -/
theorem allocations_disjoint (b : IntentBody) {i j : Nat} (ne : i ≠ j) {k : Nat} {o : ProposedObject}
    (_ : b.proposedOutputs[k]? = some o) (hi : o.allocatedTo = some i) : o.allocatedTo ≠ some j := by
  intro hj
  exact ne (Option.some.inj (hi.symm.trans hj))

/-- An accepted run of the predicates ran each of them to acceptance, and leaves their effects in order. -/
theorem runPredicates_ok {t : CheckedTx} {k : Known} : ∀ {qs : List ((PredicateTarget × Digest32) × TargetedRedeemer)}
    {n : Nat} {effects : List EffectIntent}, runPredicates t k qs = (n, .ok effects) →
    effects = qs.flatMap (fun q => effectOf t q.1.1 q.1.2 q.2.redeemer) ∧ ∀ q ∈ qs, (runPredicate t k q).2 = .ok ()
  | [], n, effects, h => by
    simp only [runPredicates, Prod.mk.injEq, Except.ok.injEq] at h
    simp [← h.2]
  | q :: rest, n, effects, h => by
    unfold runPredicates at h
    split at h
    · simp at h
    rename_i n' hq
    split at h
    · simp at h
    rename_i m tail hr
    simp only [Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨_, rfl⟩ := h
    obtain ⟨e, all⟩ := runPredicates_ok hr
    refine ⟨by rw [e]; rfl, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hq]
    · exact all x hx

/-- The predicate `ref` ran on this transition for `target`, with the redeemer given for it, and accepted. -/
def Judged (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) (a : Accepted) (target : PredicateTarget) (ref : Digest32) : Prop :=
  ∃ r ∈ tx.body.redeemersByTarget, r.target = target ∧
    (runPredicate (checkedView c s tx.body a.prepared a.statements a.authorized) (knownTo s tx.body a.authorized.published)
      ((target, ref), r)).2 = .ok ()

/-- Every predicate a transition must satisfy ran and accepted. -/
theorem required_judged {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) {target : PredicateTarget} {ref : Digest32}
    (required : (target, ref) ∈ requiredPredicates s.grants tx.body a.authorized.loaded (knownTo s tx.body a.authorized.published)) :
    Judged c s tx a target ref := by
  have st := accepted_stages h
  have targets := st.redeemersOk
  simp only [checkRedeemers, bind_ok, require_ok] at targets
  obtain ⟨_, _, targets⟩ := targets
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp required
  have at_ : (tx.body.redeemersByTarget.map (·.target))[j]? = some target := by
    rw [targets, List.getElem?_map, hj]; rfl
  rw [List.getElem?_map, Option.map_eq_some_iff] at at_
  obtain ⟨r, hr, same⟩ := at_
  exact ⟨r, List.mem_of_getElem? hr, same, (runPredicates_ok st.runOk).2 ((target, ref), r)
    (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hj, hr⟩))⟩

/-- The predicate of input `i`, which guards `o`, accepted. -/
def Accepts (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) (a : Accepted) (i : Nat) (o : VersionedObject) : Prop :=
  a.authorized.loaded.inputs[i]? = some o ∧ ∃ ref, o.ownership.program = some ref ∧ Judged c s tx a (.input i) ref

/-- **A guarded input is consumed only if its predicate accepts**, whatever else the transition does. -/
theorem guarded_accepts {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) {i : Nat} {o : VersionedObject} (ho : a.authorized.loaded.inputs[i]? = some o)
    (guard : o.ownership.program.isSome = true) : Accepts c s tx a i o := by
  obtain ⟨ref, guard⟩ := Option.isSome_iff_exists.mp guard
  refine ⟨ho, ref, guard, required_judged h ?_⟩
  simp only [requiredPredicates, List.mem_append, List.mem_filterMap]
  exact .inl ⟨(o, i), List.mk_mem_zipIdx_iff_getElem?.mpr ho, by simp [guard]⟩

/-- The guarded inputs of a transition with their index, predicate and redeemer. -/
def guardedInputs (inputs : List VersionedObject) : List ((VersionedObject × Nat) × Digest32) :=
  inputs.zipIdx.filterMap fun x => x.1.ownership.program.map (x, ·)

private theorem flatMap_zip_none {t : CheckedTx} : ∀ {ps : List (PredicateTarget × Digest32)} {rs : List TargetedRedeemer},
    (∀ p ∈ ps, ∀ i, p.1 ≠ .input i) → (ps.zip rs).flatMap (fun q => effectOf t q.1.1 q.1.2 q.2.redeemer) = []
  | ps, rs, h => by
    refine List.flatMap_eq_nil_iff.mpr fun q hq => ?_
    have := h q.1 (List.of_mem_zip hq).1
    unfold effectOf
    split
    · rename_i i hi
      exact absurd hi (this i)
    · rfl

/-- **The effects of an accepted transition are exactly its guarded consumptions**: one for each
    input a predicate guards, in input order, about that input, its predicate, its own redeemer and
    the outputs allocated to it; nothing else writes one. -/
theorem effects_exact {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) :
    let t := checkedView c s tx.body a.prepared a.statements a.authorized
    a.effects = ((guardedInputs a.authorized.loaded.inputs).zip tx.body.redeemersByTarget).map fun q =>
      consumption t q.1.1.1 q.1.1.2 q.1.2 q.2.redeemer := by
  intro t
  have st := accepted_stages h
  rw [(runPredicates_ok st.runOk).1]
  have parts : requiredPredicates s.grants tx.body a.authorized.loaded (knownTo s tx.body a.authorized.published) =
      (guardedInputs a.authorized.loaded.inputs).map (fun g => (PredicateTarget.input g.1.2, g.2)) ++
      (otherPredicates s.grants tx.body a.authorized.loaded (knownTo s tx.body a.authorized.published)) := by
    simp only [requiredPredicates, guardedInputs, List.map_filterMap, Option.map_map, Function.comp_def]
  have others : ∀ rs : List TargetedRedeemer, ((otherPredicates s.grants tx.body a.authorized.loaded (knownTo s tx.body a.authorized.published)).zip rs).flatMap
      (fun q => effectOf (checkedView c s tx.body a.prepared a.statements a.authorized) q.1.1 q.1.2 q.2.redeemer) = [] := by
    refine fun rs => flatMap_zip_none fun p hp i => ?_
    simp only [otherPredicates, List.mem_append, List.mem_filterMap] at hp
    rcases hp with ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;>
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e
      simp
  rw [parts, zip_append_take, List.flatMap_append, others, List.append_nil, List.zip_map_left, List.flatMap_map,
    ← List.flatMap_singleton' (((guardedInputs a.authorized.loaded.inputs).zip tx.body.redeemersByTarget).map _), List.flatMap_map]
  apply flatMap_congr_mem
  intro q hq
  have g := (List.of_mem_zip hq).1
  simp only [guardedInputs, List.mem_filterMap] at g
  obtain ⟨⟨o, i⟩, mem, e⟩ := g
  obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp e
  have at_ : a.authorized.loaded.inputs[q.1.1.2]? = some q.1.1.1 := by
    rw [← e]
    exact List.mk_mem_zipIdx_iff_getElem?.mp mem
  simp [effectOf, t, checkedView, at_]

/-! ## What a transition may take -/

theorem runPredicate_steps {t : CheckedTx} {k : Known} {q : (PredicateTarget × Digest32) × TargetedRedeemer} :
    (runPredicate t k q).1 ≤ q.2.fuelLimit := by
  unfold runPredicate
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · simp only
      split
      · exact Nat.le_refl _
      · split <;> exact Nat.le_of_not_lt (by assumption)

theorem runPredicates_steps {t : CheckedTx} {k : Known} : ∀ {ps : List (PredicateTarget × Digest32)} {rs : List TargetedRedeemer},
    (runPredicates t k (ps.zip rs)).1 ≤ (rs.map (·.fuelLimit)).sum
  | [], _ => by simp [runPredicates]
  | _ :: _, [] => by simp [runPredicates]
  | p :: ps, r :: rs => by
    have one := runPredicate_steps (t := t) (k := k) (q := (p, r))
    have more := runPredicates_steps (t := t) (k := k) (ps := ps) (rs := rs)
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    unfold runPredicates
    split
    · rename_i n _ h
      rw [h] at one
      exact Nat.le_trans one (Nat.le_add_right _ _)
    · rename_i n h
      rw [h] at one
      split <;> (rename_i h'; rw [h'] at more; exact Nat.add_le_add one more)

/-- **No transition counts more than the ledger allows**, accepted or refused, unless the first stage
    refused it: that one looks up nothing but two receipts. -/
theorem fuel_bounded {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} (later : (transition c s tx).stage ≠ 1) :
    (transition c s tx).fuel ≤ c.remainingFuel := by
  revert later
  unfold transition
  simp only
  split
  · exact fun later => absurd rfl later
  rename_i p syn
  intro _
  have fits : withinBounds c tx.body := by
    simp only [syntaxStage, bind_ok, require_ok] at syn
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, fits, _⟩ := syn
    exact fits
  have most : c.count tx.body + tx.body.steps ≤ c.remainingFuel := by
    simp only [withinBounds] at fits
    exact fits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have some_ : c.count tx.body ≤ c.remainingFuel := Nat.le_trans (Nat.le_add_right _ _) most
  split
  · exact some_
  split
  · exact some_
  split
  · exact some_
  split
  · exact some_
  have ran {t : CheckedTx} {k : Known} {ps : List (PredicateTarget × Digest32)} {n : Nat} {r : Result (List EffectIntent)}
      (h : runPredicates t k (ps.zip tx.body.redeemersByTarget) = (n, r)) : c.count tx.body + n ≤ c.remainingFuel := by
    have := runPredicates_steps (t := t) (k := k) (ps := ps) (rs := tx.body.redeemersByTarget)
    rw [h] at this
    exact Nat.le_trans (Nat.add_le_add_left this _) most
  split
  · exact ran (by assumption)
  · rename_i h
    split <;> exact ran h

/-- What a transition counts is its count and steps its redeemers allow. -/
theorem fuel_counted {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} : (transition c s tx).fuel ≤ c.count tx.body + tx.body.steps := by
  have some_ : c.count tx.body ≤ c.count tx.body + tx.body.steps := Nat.le_add_right _ _
  unfold transition
  simp only
  split
  · exact some_
  split
  · exact some_
  split
  · exact some_
  split
  · exact some_
  split
  · exact some_
  have ran {t : CheckedTx} {k : Known} {ps : List (PredicateTarget × Digest32)} {n : Nat} {r : Result (List EffectIntent)}
      (h : runPredicates t k (ps.zip tx.body.redeemersByTarget) = (n, r)) : c.count tx.body + n ≤ c.count tx.body + tx.body.steps := by
    have := runPredicates_steps (t := t) (k := k) (ps := ps) (rs := tx.body.redeemersByTarget)
    rw [h] at this
    exact Nat.add_le_add_left this _
  split
  · exact ran (by assumption)
  · rename_i h
    split <;> exact ran h

/-- **Nothing counts more than its bytes said it could**, whatever they are and whatever the state: so whoever
    bounds the sum of what the transitions of a batch say bounds what the batch takes. -/
theorem bound_holds {c : BatchContext} {s : LedgerState} {intent : ByteArray} {whole : Bool} :
    (receive c s intent whole).fuel ≤ workBound c.remainingFuel intent c.bytes c.evidence := by
  unfold receive workBound
  simp only
  split
  · exact Nat.le_refl _
  split
  · rename_i h
    simp only [h]
    exact fuel_counted
  · split
    · exact Nat.le_refl _
    · exact Nat.le_trans (bytes_counted _ _ _) (Nat.le_add_right _ _)

end ChronologLedger

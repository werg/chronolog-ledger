import ChronologLedger.Resources

/-!
State-level conservation (Spec 03 Theorem 1).

`conservedResource` only shows that the accounting record returned with an accepted
transition balances. This file connects that record to the committed state: for every
resource, the amount held by live objects after the transition plus the burned amount
equals the amount held before plus the minted amount.
-/

namespace ChronologLedger

/-- Total fungible amount of resource `r` held by a list of objects. -/
def objectSum (r : ResourceId) : List VersionedObject → Nat
  | [] => 0
  | o :: os => sumFor r o.resources + objectSum r os

theorem sumFor_absent (r : ResourceId) (es : List ResourceEntry)
    (h : r ∉ es.map ResourceEntry.resourceId) : sumFor r es = 0 := by
  induction es with
  | nil => exact rfl
  | cons e es ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [sumFor, Ne.symm h.1, ↓reduceIte, ih h.2, Nat.zero_add]

theorem conservedResource (f : Flows) (ok : universalConservation f = true) (r : ResourceId) :
    f.left r = f.right r ∧ f.left r < 2^256 := by
  by_cases hr : r ∈ f.ids
  · exact of_decide_eq_true (List.all_eq_true.mp ok r hr)
  · simp only [Flows.ids, List.map_append, List.mem_append, not_or] at hr
    rw [Flows.left, Flows.right, sumFor_absent r _ hr.1.1.1, sumFor_absent r _ hr.1.1.2,
        sumFor_absent r _ hr.1.2, sumFor_absent r _ hr.2]
    decide

/-- Every object reference names at most one live object. -/
def UniqueRefs (os : List VersionedObject) : Prop := (os.map (·.ref)).Nodup

theorem sumFor_append (r : ResourceId) (a b : List ResourceEntry) :
    sumFor r (a ++ b) = sumFor r a + sumFor r b := by
  induction a with
  | nil => simp [sumFor]
  | cons e es ih => simp [sumFor, ih, Nat.add_assoc]

theorem sumFor_flatMap (r : ResourceId) (os : List VersionedObject) :
    sumFor r (os.flatMap (·.resources)) = objectSum r os := by
  induction os with
  | nil => rfl
  | cons o os ih => simp [List.flatMap_cons, sumFor_append, ih, objectSum]

theorem objectSum_append (r : ResourceId) (a b : List VersionedObject) :
    objectSum r (a ++ b) = objectSum r a + objectSum r b := by
  induction a with
  | nil => simp [objectSum]
  | cons o os ih => simp [objectSum, ih, Nat.add_assoc]

theorem objectSum_partition (r : ResourceId) (p : VersionedObject → Bool) (os : List VersionedObject) :
    objectSum r os = objectSum r (os.filter p) + objectSum r (os.filter (fun o => !p o)) := by
  induction os with
  | nil => rfl
  | cons o os ih => by_cases h : p o <;> simp [h, objectSum, ih] <;> omega

private theorem filter_cons_ref (ℓ : ObjectRef) (L : List ObjectRef) (o : VersionedObject)
    (r : ResourceId) : ∀ (os : List VersionedObject), UniqueRefs os → o ∈ os → o.ref = ℓ → ℓ ∉ L →
    objectSum r (os.filter (fun x => (ℓ :: L).contains x.ref)) =
      sumFor r o.resources + objectSum r (os.filter (fun x => L.contains x.ref))
  | [], _, mem, _, _ => by cases mem
  | y :: ys, unique, mem, ref, fresh => by
    simp only [UniqueRefs, List.map_cons, List.nodup_cons] at unique
    obtain ⟨yfresh, ysUnique⟩ := unique
    rcases List.mem_cons.mp mem with h | h
    · subst h
      subst ref
      have rest : ys.filter (fun x => decide (x.ref = o.ref) || decide (x.ref ∈ L)) =
          ys.filter (fun x => decide (x.ref ∈ L)) := by
        apply List.filter_congr
        intro x hx
        have ne : x.ref ≠ o.ref := fun e => yfresh (e ▸ List.mem_map_of_mem hx)
        simp [ne]
      simp [fresh, objectSum, rest]
    · have hy : y.ref ≠ ℓ := by
        intro e
        apply yfresh
        rw [e, ← ref]
        exact List.mem_map_of_mem h
      have ih := filter_cons_ref ℓ L o r ys ysUnique h ref fresh
      simp only [List.elem_eq_mem] at ih ⊢
      by_cases hc : y.ref ∈ L <;> simp [hy, hc, objectSum] at ih ⊢ <;> omega

/-- Looking up distinct references in a state with unique references selects exactly the
    objects that the commit removes. -/
theorem lookup_sum (look : ObjectRef → Result VersionedObject) (os : List VersionedObject)
    (sound : ∀ ℓ o, look ℓ = .ok o → o ∈ os ∧ o.ref = ℓ) (unique : UniqueRefs os)
    (r : ResourceId) : ∀ (L : List ObjectRef) (inputs : List VersionedObject),
      L.Nodup → L.mapM look = .ok inputs →
      objectSum r inputs = objectSum r (os.filter (fun x => L.contains x.ref))
  | [], inputs, _, h => by
    simp only [List.mapM_nil] at h
    cases h
    have : os.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
    simp [objectSum, this]
  | ℓ :: L, inputs, nodup, h => by
    simp only [List.nodup_cons] at nodup
    simp only [List.mapM_cons] at h
    cases hl : look ℓ with
    | error e => simp [hl, bind, Except.bind] at h
    | ok o =>
      cases hm : L.mapM look with
      | error e => simp [hl, hm, bind, Except.bind] at h
      | ok rest =>
        simp only [hl, hm, bind, Except.bind, pure, Except.pure] at h
        cases h
        obtain ⟨mem, ref⟩ := sound ℓ o hl
        rw [filter_cons_ref ℓ L o r os unique mem ref nodup.1]
        simp [objectSum, lookup_sum look os sound unique r L rest nodup.2 hm]

theorem commit_objects (s : LedgerState) (t : CheckedTransition) (effects : List Payout)
    (next : LedgerState) (h : commit s t effects = .ok next) :
    next.objects = t.frozen.prep.outputs ++
      s.objects.filter (fun o => !t.frozen.body.consumedInputs.contains o.ref) := by
  unfold commit at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  cases h
  rfl

theorem finish_commits (run : PredicateInterpreter) (s : LedgerState) (t : CheckedTransition)
    (n : Nat) (next : LedgerState) (h : finishTransition run s t = (n, .ok next)) :
    ∃ effects, commit s t effects = .ok next := by
  unfold finishTransition at h
  simp only at h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i effects _
    simp only [Prod.mk.injEq] at h
    exact ⟨effects, h.2⟩

theorem prepare_loads (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) (p : Prepared)
    (t : CheckedTransition) (h : prepareTransition c s tx p = .ok t) :
    loadObjects c s tx.body p = .ok t.frozen := by
  unfold prepareTransition at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · contradiction
  rename_i fr hl
  split at h
  · contradiction
  split at h
  · contradiction
  cases h
  exact hl

theorem load_inputs (c : BatchContext) (s : LedgerState) (b : IntentBody) (p : Prepared)
    (fr : Frozen) (h : loadObjects c s b p = .ok fr) :
    fr.body = b ∧ fr.prep = p ∧ ∃ look : ObjectRef → Result VersionedObject,
      (∀ ℓ o, look ℓ = .ok o → o ∈ s.objects ∧ o.ref = ℓ) ∧ b.consumedInputs.mapM look = .ok fr.inputs := by
  unfold loadObjects at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · contradiction
  rename_i inputs hm
  have key : fr.body = b ∧ fr.prep = p ∧ fr.inputs = inputs := by
    repeat' (first | contradiction | split at h)
    all_goals (cases h; exact ⟨rfl, rfl, rfl⟩)
  obtain ⟨hb, hp, hi⟩ := key
  refine ⟨hb, hp, _, ?_, hi ▸ hm⟩
  intro ℓ o hl
  split at hl
  · rename_i found
    cases hl
    have hp := List.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨List.mem_of_find?_eq_some found, hp.1⟩
  · contradiction

/-! Consumed inputs are duplicate-free once `precheck` accepts them. -/

private instance : Trans (· < · : UInt8 → UInt8 → Prop) (· < ·) (· < ·) := ⟨UInt8.lt_trans⟩
private instance : Std.Asymm (· < · : UInt8 → UInt8 → Prop) := ⟨fun _ _ => UInt8.lt_asymm⟩

/-- The order `precheck` imposes on consumed inputs: by object id, then by version. -/
def refLT (a z : ObjectRef) : Bool :=
  if a.objectId == z.objectId then a.version < z.version else bytesLT a.objectId z.objectId

theorem refLT_irrefl (a : ObjectRef) : refLT a a = false := by
  simp [refLT]

theorem refLT_trans {a b c : ObjectRef} (ab : refLT a b = true) (bc : refLT b c = true) :
    refLT a c = true := by
  have lexTrans : ∀ {x y z : ByteArray}, bytesLT x y = true → bytesLT y z = true → bytesLT x z = true := by
    intro x y z h1 h2
    simp only [bytesLT, decide_eq_true_eq] at *
    exact List.lt_trans h1 h2
  have lexAsymm : ∀ {x y : ByteArray}, bytesLT x y = true → bytesLT y x = false := by
    intro x y h
    simp only [bytesLT, decide_eq_true_eq, decide_eq_false_iff_not] at *
    exact List.lt_asymm h
  unfold refLT at ab bc ⊢
  by_cases h1 : a.objectId = b.objectId <;> by_cases h2 : b.objectId = c.objectId
  · rw [ite_eq_left (by simp [h1])] at ab
    rw [ite_eq_left (by simp [h2])] at bc
    rw [ite_eq_left (by simp [h1, h2])]
    simp only [decide_eq_true_eq] at ab bc ⊢
    omega
  · rw [ite_eq_left (by simp [h1])] at ab
    rw [ite_eq_right (by simp [h2])] at bc
    rw [ite_eq_right (by simp [h1, h2]), h1]
    exact bc
  · rw [ite_eq_right (by simp [h1])] at ab
    rw [ite_eq_left (by simp [h2])] at bc
    rw [ite_eq_right (by simp [← h2, h1]), ← h2]
    exact ab
  · rw [ite_eq_right (by simp [h1])] at ab
    rw [ite_eq_right (by simp [h2])] at bc
    by_cases h3 : a.objectId = c.objectId
    · rw [h3, lexAsymm bc] at ab
      contradiction
    · rw [ite_eq_right (by simp [h3])]
      exact lexTrans ab bc

private theorem sorted_cons {lt : α → α → Bool} {a b : α} {rest : List α} :
    strictlySorted lt (a :: b :: rest) = (lt a b && strictlySorted lt (b :: rest)) := by
  simp [strictlySorted]

private theorem sorted_tail {lt : α → α → Bool} {a : α} : ∀ {xs : List α},
    strictlySorted lt (a :: xs) = true → strictlySorted lt xs = true
  | [], _ => rfl
  | _ :: _, h => by rw [sorted_cons, Bool.and_eq_true] at h; exact h.2

private theorem sorted_head (lt : α → α → Bool)
    (trans : ∀ {a b c}, lt a b = true → lt b c = true → lt a c = true) :
    ∀ (a : α) (xs : List α), strictlySorted lt (a :: xs) = true → ∀ y ∈ xs, lt a y = true
  | _, [], _, y, mem => by cases mem
  | a, b :: rest, h, y, mem => by
    rw [sorted_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp mem with e | e
    · exact e ▸ h.1
    · exact trans h.1 (sorted_head lt trans b rest h.2 y e)

theorem sorted_nodup (lt : α → α → Bool) (irrefl : ∀ a, lt a a = false)
    (trans : ∀ {a b c}, lt a b = true → lt b c = true → lt a c = true) :
    ∀ (xs : List α), strictlySorted lt xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | a :: xs, h => by
    refine List.nodup_cons.mpr ⟨fun mem => ?_, sorted_nodup lt irrefl trans xs (sorted_tail h)⟩
    have := sorted_head lt trans a xs h a mem
    rw [irrefl] at this
    contradiction

theorem wellFormed_sorted (c : BatchContext) (tx : TransitionIntent)
    (h : intentWellFormed c tx = true) : strictlySorted refLT tx.body.consumedInputs = true :=
  (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1 |>.2

theorem precheck_sorted (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) (p : Prepared)
    (h : precheck c s tx = .ok p) : strictlySorted refLT tx.body.consumedInputs = true := by
  unfold precheck at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' (first | contradiction | split at h)
  all_goals (apply wellFormed_sorted c tx; assumption)

theorem precheck_nodup (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) (p : Prepared)
    (h : precheck c s tx = .ok p) : tx.body.consumedInputs.Nodup :=
  sorted_nodup refLT refLT_irrefl refLT_trans _ (precheck_sorted c s tx p h)

/-- **Spec 03 Theorem 1 (state level).** For every resource, the live objects after an
    accepted transition plus the transaction's burns hold exactly what the live objects held
    before plus its mints. The only assumption is the state invariant that each reference
    names at most one live object; the authorized mint and burn lists are the transaction's
    own resource deltas. -/
theorem state_conservation (run : PredicateInterpreter) (c : BatchContext) (s next : LedgerState)
    (tx : TransitionIntent) (f : Flows) (fuel : Nat) (unique : UniqueRefs s.objects)
    (accepted : transition run c s tx = .accepted next f fuel) (r : ResourceId) :
    objectSum r next.objects + sumFor r f.burns = objectSum r s.objects + sumFor r f.mints ∧
    f.mints = (tx.body.resourceDeltas.filter (·.direction == .mint)).map (·.entry) ∧
    f.burns = (tx.body.resourceDeltas.filter (·.direction == .burn)).map (·.entry) := by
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
    · rename_i p hp _ _ t ht valid _ _ _ n nxt hfin
      obtain ⟨effects, hc⟩ := finish_commits run s t n nxt hfin
      have hobj := commit_objects s t effects nxt hc
      cases accepted
      obtain ⟨hb, hpr, look, sound, hm⟩ := load_inputs c s tx.body p t.frozen (prepare_loads c s tx p t ht)
      have nodup := precheck_nodup c s tx p hp
      have inputsSum := lookup_sum look s.objects sound unique r _ _ nodup hm
      obtain ⟨balanced, _⟩ := conservedResource _ valid r
      simp only [Flows.left, Flows.right, flows, sumFor_flatMap] at balanced
      refine ⟨?_, by simp [flows, hb], by simp [flows, hb]⟩
      rw [hobj, objectSum_append, objectSum_partition r (fun o => tx.body.consumedInputs.contains o.ref) s.objects]
      simp only [hb, hpr] at inputsSum balanced ⊢
      simp only [flows, hb]
      omega
  · contradiction

end ChronologLedger

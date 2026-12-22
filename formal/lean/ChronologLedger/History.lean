import ChronologLedger.Kernel
import ChronologLedger.Accounting

/-!
# What every accepted transition keeps, and what a history of them keeps

For any predicate programs and any signature verifier. `Good` is the ledger's invariant: one live
object per id, no unit held twice or unrecorded, every unit recorded once, and supply records that
say what live objects hold. Every accepted transition keeps it (`good_next`), so it holds after any
run of them; `unit_minted_once` is what that says of a whole history.

The one hypothesis on hashing is `NoFreshCollision`: the ids one transition derives for its own fresh
outputs differ. They are SHA-256 digests of its id and their index.
-/

namespace ChronologLedger

/-! ## The stages of an accepted transition -/

structure Stages (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) (a : Accepted) : Prop where
  syntaxOk : syntaxStage c s tx = .ok a.prepared
  authenticOk : authenticate c tx a.prepared.id = .ok a.statements
  readOk : readStage c s tx.body a.prepared.outputs = .ok a.authorized
  settleOk : settleStage c s tx.body a.authorized = .ok (a.balance, a.grants)
  redeemersOk : checkRedeemers (requiredPredicates tx.body a.authorized.loaded.inputs (knownTo s tx.body a.authorized.published))
    tx.body.redeemersByTarget = .ok ()
  runOk : runPredicates (checkedView c tx.body a.prepared a.statements a.authorized) (knownTo s tx.body a.authorized.published)
    ((requiredPredicates tx.body a.authorized.loaded.inputs (knownTo s tx.body a.authorized.published)).zip
      tx.body.redeemersByTarget) = (a.fuel, .ok a.effects)
  nextIs : a.next = commit c s tx.body a.prepared a.authorized a.balance a.grants a.effects

theorem accepted_stages {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) : Stages c s tx a := by
  unfold transition at h
  simp only at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  · cases h
    constructor <;> first | assumption | rfl

/-- A refused transition leaves the state as it was. -/
theorem refused_unchanged (c : BatchContext) (s : LedgerState) (tx : TransitionIntent)
    (h : ∀ a, transition c s tx ≠ .accepted a) : (transition c s tx).state s = s := by
  cases ht : transition c s tx with
  | accepted a => exact absurd ht (h a)
  | rejected => rfl

/-! ## What the stages read -/

theorem syntax_ok {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {p : Prepared}
    (h : syntaxStage c s tx = .ok p) :
    (tx.body.logId = s.logId ∧ tx.body.domainId = s.domainId) ∧ wellFormed tx ∧
    materialize tx.body p.id = .ok p.outputs ∧ look s.receipts p.id = none := by
  simp only [syntaxStage, bind_ok, require_ok] at h
  obtain ⟨_, _, _, _, id, _, _, home, _, _, _, _, _, formed, _, _, outputs, made, _, _, _, fresh, key, _, _, _, h⟩ := h
  simp only [Except.ok.injEq] at h
  subst h
  exact ⟨home, formed, made, fresh⟩

theorem live_mem {s : LedgerState} {r : ObjectRef} {o : VersionedObject} (h : readLive s r = .ok o) :
    o ∈ s.objects ∧ o.ref = r := by
  unfold readLive at h
  split at h
  · rename_i found
    split at h
    · simp only [Except.ok.injEq] at h
      subst h
      exact ⟨List.mem_of_find?_eq_some found, by assumption⟩
    · simp at h
  · simp at h

theorem input_mem {s : LedgerState} {r : ObjectRef} {o : VersionedObject} (h : readInput s r = .ok o) :
    o ∈ s.objects ∧ o.ref = r ∧ ¬s.isConsumed r := by
  simp only [readInput, bind_ok, require_ok] at h
  obtain ⟨_, fresh, h⟩ := h
  exact ⟨(live_mem h).1, (live_mem h).2, fresh⟩

structure Reads (s : LedgerState) (b : IntentBody) (made : List VersionedObject) (a : Authorized) : Prop where
  inputs : collect (readInput s) b.consumedInputs = .ok a.loaded.inputs
  spendable : ∀ o ∈ a.loaded.inputs, o.ownership ≠ .immutable
  outputs : a.loaded.outputs = made
  created : ∀ o ∈ made, checkNewOutput s o = .ok ()
  defined : ∀ d ∈ b.definitions, ∀ x ∈ s.definitions, x.resourceId ≠ d.resourceId
  guards : ∀ o ∈ b.proposedOutputs, ∀ i ∈ o.allocatedTo,
    ((a.loaded.inputs[i]?).bind (·.ownership.program)).isSome = true

theorem read_ok {c : BatchContext} {s : LedgerState} {b : IntentBody} {outputs : List VersionedObject} {a : Authorized}
    (h : readStage c s b outputs = .ok a) : Reads s b outputs a := by
  simp only [readStage, bind_ok, require_ok, each_ok] at h
  obtain ⟨inputs, hin, refs, _, _, spendable, _, created, published, _, _, defs, _, guards, _, _, h⟩ := h
  simp only [Except.ok.injEq] at h
  subst h
  refine ⟨hin, spendable, rfl, created, fun d hd => ?_, fun o ho => ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
    have := defs (d, i) (List.mk_mem_zipIdx_iff_getElem?.mpr hi)
    simp only [checkDefinition, bind_ok, require_ok] at this
    obtain ⟨_, _, _, _, _, _, _, new, _⟩ := this
    exact new.1
  · have := guards o ho
    simp only [checkOutputGuard, bind_ok, require_ok] at this
    exact this.choose_spec.2

/-! ## Outputs -/

theorem materialize_ok {b : IntentBody} {id : Digest32} {outputs : List VersionedObject} (h : materialize b id = .ok outputs) :
    collect (outputRef b id) b.proposedOutputs.zipIdx = .ok (outputs.map (·.ref)) ∧
    outputs.map (·.resources) = b.proposedOutputs.map (·.resources) ∧
    outputs.map (·.ownership) = b.proposedOutputs.map (·.ownership) ∧
    ∀ o ∈ outputs, o.domainId = b.domainId ∧ o.originLogId = b.logId ∧ o.originDomainId = b.domainId ∧ o.createdTxId = id := by
  simp only [materialize, bind_ok] at h
  obtain ⟨refs, hrefs, h⟩ := h
  have len : refs.length = b.proposedOutputs.length := by simpa using collect_length hrefs
  have one : ∀ p o, materializeOne b id refs p = .ok o → o.ref = p.1 ∧ o.resources = p.2.resources ∧
      o.ownership = p.2.ownership ∧ o.domainId = b.domainId ∧ o.originLogId = b.logId ∧ o.originDomainId = b.domainId ∧
      o.createdTxId = id := by
    intro p o ho
    simp only [materializeOne, bind_ok, Except.ok.injEq] at ho
    obtain ⟨_, _, rfl⟩ := ho
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have r1 := collect_map (·.ref) Prod.fst (fun p o e => (one p o e).1) h
  have r2 := collect_map (·.resources) (·.2.resources) (fun p o e => (one p o e).2.1) h
  have r3 := collect_map (·.ownership) (·.2.ownership) (fun p o e => (one p o e).2.2.1) h
  rw [List.map_fst_zip (by omega)] at r1
  refine ⟨r1 ▸ hrefs, r2.trans ?_, r3.trans ?_, fun o ho => ?_⟩
  · exact (List.map_map (f := Prod.snd) (g := ProposedObject.resources)).symm.trans (by rw [List.map_snd_zip (by omega)])
  · exact (List.map_map (f := Prod.snd) (g := ProposedObject.ownership)).symm.trans (by rw [List.map_snd_zip (by omega)])
  · obtain ⟨p, _, e⟩ := collect_mem h ho
    exact (one p o e).2.2.2

/-- The ids this transition derives for its fresh outputs differ. -/
def NoFreshCollision (b : IntentBody) (id : Digest32) : Prop :=
  ∀ i j, i < b.proposedOutputs.length → j < b.proposedOutputs.length → freshObjectId id i = freshObjectId id j → i = j

/-- What an output reference is: a fresh id at version 0, or an input's id at its next version. -/
theorem outputRef_ok {b : IntentBody} {id : Digest32} {p : ProposedObject} {j : Nat} {r : ObjectRef}
    (h : outputRef b id (p, j) = .ok r) :
    (p.identity = .fresh ∧ r = ⟨freshObjectId id j, 0⟩) ∨
    ∃ i q, p.identity = .successor i ∧ b.consumedInputs[i]? = some q ∧ r = ⟨q.objectId, q.version + 1⟩ ∧
      ∀ o ∈ b.proposedOutputs.take j, o.identity ≠ .successor i := by
  unfold outputRef at h
  split at h
  · simp only [Except.ok.injEq] at h
    exact .inl ⟨by assumption, h.symm⟩
  · rename_i i hi
    split at h
    · simp at h
    · rename_i q hq
      simp only [bind_ok, require_ok, Except.ok.injEq] at h
      obtain ⟨_, first, _, _, rfl⟩ := h
      exact .inr ⟨i, q, hi, hq, rfl, first⟩

theorem output_ids_nodup {s : LedgerState} {b : IntentBody} {id : Digest32} {outputs : List VersionedObject}
    (made : materialize b id = .ok outputs) (created : ∀ o ∈ outputs, checkNewOutput s o = .ok ())
    (live : ∀ q ∈ b.consumedInputs, (s.object? q.objectId).isSome = true)
    (inputs : (b.consumedInputs.map (·.objectId)).Nodup) (hash : NoFreshCollision b id) :
    (outputs.map (·.ref.objectId)).Nodup := by
  have refs := (materialize_ok made).1
  have len : outputs.length = b.proposedOutputs.length := by simpa using collect_length refs
  have at_ : ∀ i (h : i < outputs.length), ∃ p, b.proposedOutputs[i]? = some p ∧ outputRef b id (p, i) = .ok outputs[i].ref := by
    intro i h
    have hp : i < b.proposedOutputs.length := len ▸ h
    have hz : b.proposedOutputs.zipIdx[i]? = some (b.proposedOutputs[i], i) := by simp [hp]
    obtain ⟨y, hy, e⟩ := collect_get refs hz
    refine ⟨b.proposedOutputs[i], by simp [hp], ?_⟩
    simp only [List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some, Option.some.injEq] at hy
    exact hy ▸ e
  -- a fresh output's id is no live object's, so no successor's
  have apart : ∀ i (h : i < outputs.length) (q : ObjectRef), q ∈ b.consumedInputs → outputs[i].ref.version = 0 →
      outputs[i].ref.objectId ≠ q.objectId := by
    intro i h q hq zero e
    have := created outputs[i] (List.getElem_mem h)
    simp only [checkNewOutput, bind_ok, require_ok] at this
    obtain ⟨_, _, new⟩ := this
    have l := live q hq
    rw [← e, (new zero).1] at l
    simp at l
  rw [List.Nodup, List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj lt e
  obtain ⟨p, hp, ri⟩ := at_ i hi
  obtain ⟨p', hp', rj⟩ := at_ j hj
  rcases outputRef_ok ri with ⟨_, ei⟩ | ⟨k, q, idk, hq, ei, _⟩ <;>
    rcases outputRef_ok rj with ⟨_, ej⟩ | ⟨k', q', idk', hq', ej, first⟩
  · rw [ei, ej] at e
    exact absurd (hash i j (len ▸ hi) (len ▸ hj) e) (Nat.ne_of_lt lt)
  · exact apart i hi q' (List.mem_of_getElem? hq') (by rw [ei]) (e.trans (by rw [ej]))
  · exact apart j hj q (List.mem_of_getElem? hq) (by rw [ej]) (e.symm.trans (by rw [ei]))
  · rw [ei, ej] at e
    have hk : k < b.consumedInputs.length := (List.getElem?_eq_some_iff.mp hq).1
    have hk' : k' < b.consumedInputs.length := (List.getElem?_eq_some_iff.mp hq').1
    have same : k = k' := by
      rw [List.Nodup, List.pairwise_map, List.pairwise_iff_getElem] at inputs
      rcases Nat.lt_trichotomy k k' with l | l | l
      · exact absurd (by simpa [List.getElem?_eq_getElem, hk, hk'] using
          (show b.consumedInputs[k].objectId = b.consumedInputs[k'].objectId by
            rw [(List.getElem?_eq_some_iff.mp hq).2, (List.getElem?_eq_some_iff.mp hq').2]; exact e)) (inputs k k' hk hk' l)
      · exact l
      · exact absurd (by simpa [List.getElem?_eq_getElem, hk, hk'] using
          (show b.consumedInputs[k'].objectId = b.consumedInputs[k].objectId by
            rw [(List.getElem?_eq_some_iff.mp hq).2, (List.getElem?_eq_some_iff.mp hq').2]; exact e.symm)) (inputs k' k hk' hk l)
    subst same
    exact first p (List.mem_take_iff_getElem.mpr ⟨i, by have := (List.getElem?_eq_some_iff.mp hp).1; omega,
      (List.getElem?_eq_some_iff.mp hp).2⟩) idk

/-! ## Objects in and out -/

/-- Everything live objects hold. -/
def LedgerState.held (s : LedgerState) : List ResourceEntry := s.objects.flatMap (·.resources)
/-- The live objects a transition does not consume. -/
def untouched (s : LedgerState) (b : IntentBody) : List VersionedObject :=
  s.objects.filter fun o => o.ref.objectId ∉ b.consumedInputs.map (·.objectId)

private theorem take_out {o : VersionedObject} : ∀ {os : List VersionedObject}, (os.map (·.ref.objectId)).Nodup → o ∈ os →
    os.Perm (o :: os.filter fun x => x.ref.objectId ≠ o.ref.objectId)
  | y :: ys, unique, mem => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at unique
    rcases List.mem_cons.mp mem with rfl | mem
    · have : ys.filter (fun x => x.ref.objectId ≠ o.ref.objectId) = ys :=
        List.filter_eq_self.mpr fun x hx => by simpa using unique.1 x hx
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg]
      rw [this]
    · have ne : y.ref.objectId ≠ o.ref.objectId := fun e => unique.1 o mem e.symm
      rw [List.filter_cons_of_pos (by simpa using ne)]
      exact ((take_out unique.2 mem).cons y).trans (List.Perm.swap o y _)

/-- The live objects are the consumed ones and the others. -/
theorem inputs_perm {s : LedgerState} (unique : (s.objects.map (·.ref.objectId)).Nodup) :
    ∀ {refs : List ObjectRef} {inputs : List VersionedObject}, (refs.map (·.objectId)).Nodup →
    collect (readInput s) refs = .ok inputs →
    s.objects.Perm (inputs ++ s.objects.filter fun o => o.ref.objectId ∉ refs.map (·.objectId))
  | [], inputs, _, h => by
    simp only [collect, Except.ok.injEq] at h
    subst h
    rw [List.nil_append, List.filter_eq_self.mpr (by simp)]
  | r :: refs, inputs, nodup, h => by
    simp only [List.map_cons, List.nodup_cons] at nodup
    simp only [collect, bind_ok, Except.ok.injEq] at h
    obtain ⟨o, ho, rest, hr, rfl⟩ := h
    obtain ⟨mem, rfl, _⟩ := input_mem ho
    have ih := inputs_perm unique nodup.2 hr
    have inRest : o ∈ s.objects.filter fun x => x.ref.objectId ∉ refs.map (·.objectId) :=
      List.mem_filter.mpr ⟨mem, by simpa using nodup.1⟩
    have out := take_out ((List.filter_sublist.map _).nodup unique) inRest
    have same : (s.objects.filter fun x => x.ref.objectId ∉ refs.map (·.objectId)).filter
        (fun x => x.ref.objectId ≠ o.ref.objectId) =
        s.objects.filter fun x => x.ref.objectId ∉ (o.ref :: refs).map (·.objectId) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      simp [not_or]
    rw [same] at out
    refine ih.trans (((List.Perm.refl rest).append out).trans ?_)
    exact List.perm_middle

/-- What holds of any accepted transition from a state with one live object per id. -/
structure Moves (s : LedgerState) (tx : TransitionIntent) (a : Accepted) : Prop where
  before : s.held.Perm (a.authorized.loaded.inputs.flatMap (·.resources) ++ (untouched s tx.body).flatMap (·.resources))
  after : a.next.held = tx.body.proposedOutputs.flatMap (·.resources) ++ (untouched s tx.body).flatMap (·.resources)
  conserves : Conserves (s.ledgered (knownTo s tx.body a.authorized.published)) tx.body
    (a.authorized.loaded.inputs.flatMap (·.resources)) (tx.body.proposedOutputs.flatMap (·.resources)) a.balance

theorem settle_ok {c : BatchContext} {s : LedgerState} {b : IntentBody} {a : Authorized} {z : Balance} {g : Grants}
    (h : settleStage c s b a = .ok (z, g)) :
    checkConservation (s.ledgered (knownTo s b a.published)) b a.loaded.inputs = .ok z := by
  simp only [settleStage, bind_ok, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨_, h, _, _, rfl, _⟩ := h
  exact h

theorem accepted_moves {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (unique : (s.objects.map (·.ref.objectId)).Nodup) (h : transition c s tx = .accepted a) : Moves s tx a := by
  have st := accepted_stages h
  obtain ⟨_, formed, made, _⟩ := syntax_ok st.syntaxOk
  have reads := read_ok st.readOk
  have perm := inputs_perm unique (sortedIds_nodup formed.2.2.2.2.1) reads.inputs
  refine ⟨?_, ?_, checkConservation_ok (settle_ok st.settleOk)⟩
  · have := perm.flatMap_right (·.resources)
    rwa [List.flatMap_append] at this
  · rw [st.nextIs]
    simp only [LedgerState.held, commit, List.flatMap_append, untouched]
    rw [List.flatMap_def, (materialize_ok made).2.1, ← List.flatMap_def]

/-- **Conservation of the state.** For every fungible resource, what live objects hold after an
    accepted transition plus what it burned is what they held before plus what it minted. -/
theorem state_conservation {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (unique : (s.objects.map (·.ref.objectId)).Nodup) (h : transition c s tx = .accepted a) (r : ResourceId) :
    amountOf r a.next.held + amountOf r (burnsOf tx.body.resourceDeltas) =
      amountOf r s.held + amountOf r (mintsOf tx.body.resourceDeltas) := by
  have m := accepted_moves unique h
  have eq := (m.conserves.amounts r).1
  rw [m.after, amountOf_perm r m.before, amountOf_append, amountOf_append]
  omega

/-- **Units are conserved one to one.** The units live objects hold after, with those burned, are
    exactly those held before, with those minted. -/
theorem units_conserved {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (unique : (s.objects.map (·.ref.objectId)).Nodup) (h : transition c s tx = .accepted a) (r : ResourceId) :
    (unitsOf r a.next.held ++ unitsOf r (burnsOf tx.body.resourceDeltas)).Perm
      (unitsOf r s.held ++ unitsOf r (mintsOf tx.body.resourceDeltas)) := by
  have m := accepted_moves unique h
  have eq := (m.conserves.units r).1
  have before := unitsOf_perm r m.before
  rw [m.after]
  rw [unitsOf_append] at before ⊢
  refine List.perm_iff_count.mpr fun u => ?_
  have e1 := eq.count_eq u
  have e2 := before.count_eq u
  simp only [List.count_append] at e1 e2 ⊢
  omega

/-! ## The invariant -/

/-- A resource's supply record; one never written says nothing was ever minted. -/
def LedgerState.supplyRecord (s : LedgerState) (r : ResourceId) : SupplyRecord :=
  (supplyOf s.supply r).getD { resourceId := r }

structure Good (s : LedgerState) : Prop where
  /-- One live object per id. -/
  ids : (s.objects.map (·.ref.objectId)).Nodup
  /-- No unit is held twice. -/
  units : ∀ r, (unitsOf r s.held).Nodup
  /-- Every unit held was recorded when it was minted. -/
  recorded : ∀ r, ∀ u ∈ unitsOf r s.held, (r, u) ∈ s.units.map Prod.fst
  /-- No unit was recorded twice. -/
  once : (s.units.map Prod.fst).Nodup
  /-- What circulates is what was minted and not burned, and is what live objects hold. -/
  supply : ∀ r, (s.supplyRecord r).totalBurned + (s.supplyRecord r).circulating = (s.supplyRecord r).totalMinted ∧
    (s.supplyRecord r).circulating = quantityOf r s.held
  defined : ∀ r, (supplyOf s.supply r).isSome = true → ∃ d ∈ s.definitions, d.resourceId = r

private theorem unitKeys_nodup {es : List ResourceEntry} (h : ∀ r, (unitsOf r es).Nodup) : (unitKeys es).Nodup := by
  induction es with
  | nil => simp [unitKeys]
  | cons e es ih =>
    have split : ∀ r, unitsOf r (e :: es) = unitsOf r [e] ++ unitsOf r es := fun r => unitsOf_append r [e] es
    have tail := ih fun r => (List.nodup_append.mp (split r ▸ h r)).2.1
    have here := List.nodup_append.mp (split e.resourceId ▸ h e.resourceId)
    have own : unitsOf e.resourceId [e] = e.unitIds := by simp [unitsOf]
    rw [own] at here
    simp only [unitKeys, List.flatMap_cons]
    refine List.nodup_append.mpr ⟨?_, tail, ?_⟩
    · exact List.Pairwise.map _ (fun x y ne eq => ne (Prod.mk.inj eq).2) here.1
    · intro x hx y hy eq
      subst eq
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      exact here.2.2 u hu u (mem_unitKeys.mp hy) rfl

private theorem supplyOf_replaced (new old : List SupplyRecord) (r : ResourceId) :
    supplyOf (new ++ old.filter fun x => x.resourceId ∉ new.map (·.resourceId)) r = (supplyOf new r).or (supplyOf old r) := by
  simp only [supplyOf, List.find?_append]
  cases h : new.find? (fun x => x.resourceId = r) with
  | some x => rfl
  | none =>
    simp only [Option.none_or, List.find?_filter]
    refine find_congr fun x _ => ?_
    by_cases hx : x.resourceId = r
    · have : x.resourceId ∉ new.map (·.resourceId) := by
        intro mem
        obtain ⟨y, hy, e⟩ := List.mem_map.mp mem
        have := List.find?_eq_none.mp h y hy
        exact this (by simpa using e.trans hx)
      simp [hx] at this ⊢
      exact this
    · simp [hx]

private theorem supplyOf_new (ds : List ResourceDescriptor) (r : ResourceId) :
    supplyOf (ds.map fun d => ({ resourceId := d.resourceId } : SupplyRecord)) r =
      if ∃ d ∈ ds, d.resourceId = r then some { resourceId := r } else none := by
  induction ds with
  | nil => simp [supplyOf]
  | cons d ds ih =>
    simp only [supplyOf] at ih
    by_cases h : d.resourceId = r
    · subst h; simp [supplyOf]
    · simp [supplyOf, h, ih]

/-- **Every accepted transition keeps the invariant**, whatever its predicates are. -/
theorem good_next {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (good : Good s)
    (h : transition c s tx = .accepted a) (hash : NoFreshCollision tx.body a.prepared.id) : Good a.next := by
  have st := accepted_stages h
  obtain ⟨_, formed, made, _⟩ := syntax_ok st.syntaxOk
  have reads := read_ok st.readOk
  have m := accepted_moves good.ids h
  have k := m.conserves
  have inputIds := sortedIds_nodup formed.2.2.2.2.1
  have live : ∀ q ∈ tx.body.consumedInputs, (s.object? q.objectId).isSome = true := by
    intro q hq
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
    obtain ⟨o, _, ho⟩ := collect_get reads.inputs hi
    obtain ⟨mem, rfl, _⟩ := input_mem ho
    simp only [LedgerState.object?, List.find?_isSome]
    exact ⟨o, mem, by simp⟩
  have unitsNext : a.next.units.map Prod.fst = a.balance.minted ++ s.units.map Prod.fst := by
    rw [st.nextIs]; simp [commit, List.map_map, Function.comp_def]
  have mints : a.balance.minted = unitKeys (mintsOf tx.body.resourceDeltas) := k.minted
  refine ⟨?_, fun r => ?_, fun r u hu => ?_, ?_, fun r => ?_, fun r hr => ?_⟩
  · -- ids: the outputs' among themselves, and against what stays
    rw [st.nextIs]
    simp only [commit, List.map_append]
    refine List.nodup_append.mpr ⟨output_ids_nodup made reads.created live inputIds hash,
      (List.filter_sublist.map _).nodup good.ids, ?_⟩
    intro x hx y hy eq
    subst eq
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    obtain ⟨z, hz, e⟩ := List.mem_map.mp hy
    obtain ⟨hz, notInput⟩ := List.mem_filter.mp hz
    have refs := (materialize_ok made).1
    obtain ⟨⟨p, j⟩, _, hp⟩ := collect_mem refs (List.mem_map_of_mem ho)
    rcases outputRef_ok hp with ⟨_, er⟩ | ⟨i, q, _, hq, er, _⟩
    · have := reads.created o ho
      simp only [checkNewOutput, bind_ok, require_ok] at this
      obtain ⟨_, _, new⟩ := this
      have none := (new (by rw [er])).1
      simp only [LedgerState.object?, List.find?_eq_none] at none
      exact none z hz (by simpa using e)
    · refine absurd ?_ (of_decide_eq_true notInput)
      rw [e, er]
      exact List.mem_map.mpr ⟨q, List.mem_of_getElem? hq, rfl⟩
  · -- units: what is created, burned and left is what was held and minted
    have all : (unitsOf r s.held ++ unitsOf r (mintsOf tx.body.resourceDeltas)).Nodup := by
      refine List.nodup_append.mpr ⟨good.units r, (List.nodup_append.mp (k.units r).2).2.1, ?_⟩
      intro x hx y hy eq
      subst eq
      exact k.unrecorded (r, x) (mints ▸ mem_unitKeys.mpr hy) (good.recorded r x hx)
    exact (List.nodup_append.mp ((units_conserved good.ids h r).nodup_iff.mpr all)).1
  · rw [unitsNext, List.mem_append]
    have : u ∈ unitsOf r s.held ++ unitsOf r (mintsOf tx.body.resourceDeltas) :=
      (units_conserved good.ids h r).mem_iff.mp (List.mem_append_left _ hu)
    rcases List.mem_append.mp this with old | new
    · exact .inr (good.recorded r u old)
    · exact .inl (mints ▸ mem_unitKeys.mpr new)
  · rw [unitsNext]
    refine List.nodup_append.mpr ⟨mints ▸ unitKeys_nodup fun r => (List.nodup_append.mp (k.units r).2).2.1, good.once, ?_⟩
    intro x hx y hy eq
    subst eq
    exact k.unrecorded x hx hy
  · -- supply: the record moves by what was minted and burned, and so does what is held
    have eqAmount := state_conservation good.ids h r
    have eqUnits := (units_conserved good.ids h r).length_eq
    simp only [List.length_append] at eqUnits
    have moved : quantityOf r a.next.held + quantityOf r (burnsOf tx.body.resourceDeltas) =
        quantityOf r s.held + quantityOf r (mintsOf tx.body.resourceDeltas) := by
      simp only [quantityOf_eq]; omega
    have now : supplyOf a.next.supply r = (supplyOf a.balance.supply r).or (supplyOf s.supply r) := by
      rw [st.nextIs]; exact supplyOf_replaced _ _ r
    have old := good.supply r
    cases hz : supplyOf a.balance.supply r with
    | none =>
      obtain ⟨m0, b0, _⟩ := k.unchanged r hz
      have same : a.next.supplyRecord r = s.supplyRecord r := by simp [LedgerState.supplyRecord, now, hz]
      rw [same]
      exact ⟨old.1, by omega⟩
    | some x =>
      have same : a.next.supplyRecord r = x := by simp [LedgerState.supplyRecord, now, hz]
      obtain ⟨tm, tb, circ, _⟩ := k.supply r x hz
      have base : (currentSupply (s.ledgered (knownTo s tx.body a.authorized.published))
          (tx.body.definitions.map fun d => { resourceId := d.resourceId }) r).totalBurned + quantityOf r s.held =
          (currentSupply (s.ledgered (knownTo s tx.body a.authorized.published))
          (tx.body.definitions.map fun d => { resourceId := d.resourceId }) r).totalMinted := by
        simp only [currentSupply, supplyOf_new, LedgerState.ledgered]
        by_cases new : ∃ d ∈ tx.body.definitions, d.resourceId = r
        · have unrecorded : supplyOf s.supply r = none := by
            cases hs : supplyOf s.supply r with
            | none => rfl
            | some y =>
              obtain ⟨d, hd, rfl⟩ := new
              obtain ⟨x, hx, e⟩ := good.defined d.resourceId (by simp [hs])
              exact absurd e (reads.defined d hd x hx)
          have zero : quantityOf r s.held = 0 := by
            have := old
            simp only [LedgerState.supplyRecord, unrecorded, Option.getD_none] at this
            omega
          simp [new, zero]
        · have := old
          simp only [LedgerState.supplyRecord] at this
          simp only [new, ↓reduceIte, Option.none_or]
          omega
      rw [same]
      exact ⟨circ, by omega⟩
  · rw [st.nextIs] at hr ⊢
    simp only [commit, supplyOf_replaced] at hr ⊢
    cases hz : supplyOf a.balance.supply r with
    | none =>
      obtain ⟨d, hd, e⟩ := good.defined r (by simpa [hz] using hr)
      exact ⟨d, List.mem_append_right _ hd, e⟩
    | some x =>
      rcases k.written r (by simp [hz]) with ⟨d, hd, e⟩ | known
      · exact ⟨d, List.mem_append_left _ hd, e⟩
      · simp only [LedgerState.ledgered, knownTo] at known
        cases hd : tx.body.definitions.find? (fun d => d.resourceId = r) with
        | some d => exact ⟨d, List.mem_append_left _ (List.mem_of_find?_eq_some hd), by simpa using List.find?_some hd⟩
        | none =>
          rw [hd, Option.none_or] at known
          obtain ⟨d, hd, e⟩ := List.find?_isSome.mp known
          exact ⟨d, List.mem_append_right _ hd, by simpa using e⟩

/-! ## Histories -/

/-- One accepted transition of a history, with the context it was decided in. -/
structure Step where
  context : BatchContext
  tx : TransitionIntent
  did : Accepted

/-- A run of accepted transitions, oldest first, each in its own context. -/
inductive Run : LedgerState → List Step → LedgerState → Prop
  | nil (s : LedgerState) : Run s [] s
  | step {c : BatchContext} {s t : LedgerState} {tx : TransitionIntent} {a : Accepted} {rest : List Step}
      (accepted : transition c s tx = .accepted a) (hash : NoFreshCollision tx.body a.prepared.id) (more : Run a.next rest t) :
      Run s (⟨c, tx, a⟩ :: rest) t

theorem good_run {s t : LedgerState} {txs : List Step} (run : Run s txs t) (good : Good s) : Good t := by
  induction run with
  | nil => exact good
  | step accepted hash _ ih => exact ih (good_next good accepted hash)

/-- Every unit a run mints, oldest transition first. -/
def mintedIn (txs : List Step) : List (ResourceId × Digest32) :=
  txs.flatMap fun x => unitKeys (mintsOf x.tx.body.resourceDeltas)

theorem units_of_run {s t : LedgerState} {txs : List Step} (run : Run s txs t) (good : Good s) :
    (t.units.map Prod.fst).Perm (mintedIn txs ++ s.units.map Prod.fst) := by
  induction run with
  | nil => simp [mintedIn]
  | @step c s t tx a rest accepted hash more ih =>
    have st := accepted_stages accepted
    have m := accepted_moves good.ids accepted
    have next : a.next.units.map Prod.fst = unitKeys (mintsOf tx.body.resourceDeltas) ++ s.units.map Prod.fst := by
      rw [← m.conserves.minted, st.nextIs]; simp [commit, List.map_map, Function.comp_def]
    refine (ih (good_next good accepted hash)).trans ?_
    rw [next]
    simp only [mintedIn, List.flatMap_cons, List.append_assoc]
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

/-- **No unit is minted twice.** Over any run of accepted transitions, every unit is minted at most
    once, and none that the ledger had recorded before is minted again. -/
theorem unit_minted_once {s t : LedgerState} {txs : List Step} (run : Run s txs t) (good : Good s) :
    (mintedIn txs ++ s.units.map Prod.fst).Nodup :=
  (units_of_run run good).nodup_iff.mp (good_run run good).once

/-! ## Replay -/

theorem receipts_kept {s t : LedgerState} {txs : List Step} (run : Run s txs t) {id : Digest32}
    (h : (look s.receipts id).isSome = true) : ∀ x ∈ txs, x.did.prepared.id ≠ id := by
  induction run with
  | nil => simp
  | @step c s t tx a rest accepted _ _ ih =>
    have st := accepted_stages accepted
    have unseen := (syntax_ok st.syntaxOk).2.2.2
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · intro e
      simp only at e
      rw [e] at unseen
      simp [unseen] at h
    · refine ih ?_ x hx
      rw [st.nextIs]
      simp only [commit, look_put]
      split
      · rfl
      · exact h

/-- **No transition is accepted twice.** The ids of a run's transitions are distinct, and none is
    one the ledger had a receipt for. -/
theorem accepted_once {s t : LedgerState} {txs : List Step} (run : Run s txs t) :
    (txs.map (·.did.prepared.id)).Nodup ∧ ∀ x ∈ txs, look s.receipts x.did.prepared.id = none := by
  refine ⟨?_, fun x hx => ?_⟩
  · induction run with
    | nil => simp
    | @step c s t tx a rest accepted _ more ih =>
      refine List.nodup_cons.mpr ⟨fun mem => ?_, ih⟩
      obtain ⟨x, hx, e⟩ := List.mem_map.mp mem
      refine receipts_kept more (id := a.prepared.id) ?_ x hx e
      rw [(accepted_stages accepted).nextIs]
      simp [commit, look_put]
  · cases h : look s.receipts x.did.prepared.id with
    | none => rfl
    | some r => exact absurd rfl (receipts_kept run (by simp [h]) x hx)

/-- **No object version is consumed twice.** Over any run, the references consumed are distinct, and
    none was consumed before. -/
theorem consumed_once {s t : LedgerState} {txs : List Step} (run : Run s txs t) :
    (txs.flatMap (·.tx.body.consumedInputs)).Nodup ∧ ∀ q ∈ txs.flatMap (·.tx.body.consumedInputs), ¬s.isConsumed q := by
  induction run with
  | nil => simp
  | @step c s t tx a rest accepted _ _ ih =>
    have st := accepted_stages accepted
    have formed := (syntax_ok st.syntaxOk).2.1
    have fresh : ∀ q ∈ tx.body.consumedInputs, ¬s.isConsumed q := by
      intro q hq
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
      obtain ⟨_, _, ho⟩ := collect_get (read_ok st.readOk).inputs hi
      simp only [readInput, bind_ok, require_ok] at ho
      exact ho.choose_spec.1
    have later : ∀ q, a.next.isConsumed q ↔ q ∈ tx.body.consumedInputs ∨ s.isConsumed q := by
      intro q
      rw [st.nextIs]
      simp [LedgerState.isConsumed, commit]
    simp only [List.flatMap_cons]
    refine ⟨List.nodup_append.mpr ⟨?_, ih.1, ?_⟩, fun q hq => ?_⟩
    · exact List.Pairwise.of_map _ (fun _ _ ne eq => ne (congrArg _ eq)) (sortedIds_nodup formed.2.2.2.2.1)
    · intro x hx y hy eq
      exact ih.2 y hy ((later y).mpr (.inl (eq ▸ hx)))
    · rcases List.mem_append.mp hq with here | after
      · exact fresh q here
      · exact fun gone => ih.2 q after ((later q).mpr (.inr gone))

/-! ## Domains -/

/-- **A transition touches its own ledger only.** It names the ledger it is applied to, which keeps
    its name, and every object it creates belongs to that ledger. -/
theorem transition_stays_home {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) :
    (tx.body.logId = s.logId ∧ tx.body.domainId = s.domainId) ∧ (a.next.logId = s.logId ∧ a.next.domainId = s.domainId) ∧
    ∀ o ∈ a.prepared.outputs, o.domainId = s.domainId ∧ o.originLogId = s.logId ∧ o.originDomainId = s.domainId := by
  have st := accepted_stages h
  obtain ⟨home, _, made, _⟩ := syntax_ok st.syntaxOk
  refine ⟨home, by rw [st.nextIs]; exact ⟨rfl, rfl⟩, fun o ho => ?_⟩
  obtain ⟨d, l, od, _⟩ := (materialize_ok made).2.2.2 o ho
  exact ⟨d.trans home.2, l.trans home.1, od.trans home.2⟩

end ChronologLedger

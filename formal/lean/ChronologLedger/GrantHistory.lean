import ChronologLedger.History

/-!
# What a history does to capabilities

Each capability's row is a counter that only grows. Over any run of accepted transitions, what is
used under a capability, its descendants' uses included, stays within its `total`; what is used
within one period stays within the period's amount; once it is revoked nothing under it is used or
delegated; and no child is wider than its parent.
-/

namespace ChronologLedger

/-! ## Sums over uses -/

theorem chargedTo_append (a b : List Use) (id : ObjectId) : chargedTo (a ++ b) id = chargedTo a id + chargedTo b id := by
  simp [chargedTo]

/-- What uses under `id` come to: those of `id` itself and of everything delegated below it. -/
def usedUnder (uses : List Use) (id : ObjectId) : Nat := (uses.map fun u => if id ∈ u.charged then u.amount else 0).sum

theorem usedUnder_le (uses : List Use) (id : ObjectId) : usedUnder uses id ≤ chargedTo uses id := by
  induction uses with
  | nil => simp [usedUnder, chargedTo]
  | cons u us ih =>
    simp only [usedUnder, chargedTo, List.map_cons, List.sum_cons] at ih ⊢
    have : (if id ∈ u.charged then u.amount else 0) ≤ u.amount * u.charged.count id := by
      split
      · rename_i h
        exact Nat.le_mul_of_pos_right _ (List.count_pos_iff.mpr h)
      · exact Nat.zero_le _
    omega

theorem uncharged {uses : List Use} {id : ObjectId} (h : id ∉ uses.flatMap Use.charged) : chargedTo uses id = 0 := by
  induction uses with
  | nil => rfl
  | cons u us ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at h
    have := ih h.2
    simp only [chargedTo, List.map_cons, List.sum_cons] at this ⊢
    rw [this, List.count_eq_zero.mpr h.1, Nat.mul_zero]

/-! ## Rows through a transition -/

theorem row_ok {g : Grants} {id : ObjectId} {x : GrantRecord} : row g id = .ok x ↔ look g id = some x := by
  unfold row
  cases look g id <;> simp

/-- What revocations leave of a row: all but whether it is revoked, which never goes back. -/
def Kept (g h : Grants) : Prop := ∀ id,
  (look g id = none → look h id = none) ∧
  ∀ x, look g id = some x → ∃ r, look h id = some { x with revoked := r } ∧ (x.revoked = true → r = true)

theorem kept_refl (g : Grants) : Kept g g := fun _ => ⟨fun h => h, fun x h => ⟨x.revoked, h, fun r => r⟩⟩
theorem kept_trans {a b c : Grants} (h : Kept a b) (k : Kept b c) : Kept a c := by
  intro id
  refine ⟨fun e => (k id).1 ((h id).1 e), fun x e => ?_⟩
  obtain ⟨r, er, hr⟩ := (h id).2 x e
  obtain ⟨q, eq, hq⟩ := (k id).2 _ er
  exact ⟨q, eq, fun e => hq (hr e)⟩

theorem revoke_kept {may : PrincipalId → Bool} {g h : Grants} {id : ObjectId} (e : revoke may g id = .ok h) :
    Kept g h ∧ ∃ x, look h id = some x ∧ x.revoked = true := by
  simp only [revoke, bind_ok, require_ok, row_ok, Except.ok.injEq] at e
  obtain ⟨x, hx, _, _, _, _, _, _, rfl⟩ := e
  refine ⟨fun j => ⟨fun hj => ?_, fun y hy => ?_⟩, _, by rw [look_put, ite_eq_left rfl], rfl⟩
  · rw [look_put]
    by_cases h : id = j
    · subst h; rw [hx] at hj; cases hj
    · rw [ite_eq_right h]; exact hj
  · rw [look_put]
    by_cases h : id = j
    · subst h
      rw [hx] at hy
      cases hy
      exact ⟨true, by rw [ite_eq_left rfl], fun _ => rfl⟩
    · exact ⟨y.revoked, by rw [ite_eq_right h]; exact hy, fun r => r⟩

theorem revokes_kept {may : PrincipalId → Bool} {ids : List ObjectId} {g h : Grants} (e : steps (revoke may) g ids = .ok h) :
    Kept g h := steps_rel Kept kept_refl kept_trans (fun _ _ _ _ e => (revoke_kept e).1) e

theorem revokes_listed {may : PrincipalId → Bool} : ∀ {ids : List ObjectId} {g h : Grants},
    steps (revoke may) g ids = .ok h → ∀ id ∈ ids, ∃ x, look h id = some x ∧ x.revoked = true
  | [], _, _, _, _, m => by cases m
  | i :: ids, g, h, e, id, m => by
    simp only [steps, bind_ok] at e
    obtain ⟨k, hk, rest⟩ := e
    rcases List.mem_cons.mp m with rfl | m
    · obtain ⟨x, hx, r⟩ := (revoke_kept hk).2
      obtain ⟨q, eq, hq⟩ := (revokes_kept rest id).2 x hx
      exact ⟨_, eq, hq r⟩
    · exact revokes_listed rest id m

theorem eraseDups_nodup {ids : List ObjectId} : ids.eraseDups.Nodup := by
  induction h : ids.length using Nat.strongRecOn generalizing ids with
  | _ n ih =>
    cases ids with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons, List.nodup_cons]
      have short : (as.filter fun b => !b == a).length < n := by
        rw [← h, List.length_cons]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      exact ⟨by simp [List.mem_eraseDups], ih _ short rfl⟩

private theorem charges_rows {timeMs : Nat} {uses : List Use} : ∀ {ids : List ObjectId} {g h : Grants}, ids.Nodup →
    steps (fun g id => row g id >>= fun x => chargeRow timeMs x (chargedTo uses id) >>= fun y => .ok (put g id y)) g ids = .ok h →
    ∀ id, (id ∉ ids → look h id = look g id) ∧
      (id ∈ ids → ∃ x y, look g id = some x ∧ chargeRow timeMs x (chargedTo uses id) = .ok y ∧ look h id = some y)
  | [], g, h, _, e, id => by
    simp only [steps, Except.ok.injEq] at e
    subst e
    simp
  | i :: ids, g, h, nodup, e, id => by
    simp only [List.nodup_cons] at nodup
    simp only [steps, bind_ok, row_ok, Except.ok.injEq] at e
    obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, rest⟩ := e
    have ih := charges_rows nodup.2 rest id
    refine ⟨fun out => ?_, fun mem => ?_⟩
    · simp only [List.mem_cons, not_or] at out
      rw [ih.1 out.2, look_put, ite_eq_right (Ne.symm out.1)]
    · by_cases same : id = i
      · subst same
        exact ⟨x, y, hx, hy, by rw [ih.1 nodup.1, look_put, ite_eq_left rfl]⟩
      · obtain ⟨x', y', hx', hy', e⟩ := ih.2 ((List.mem_cons.mp mem).resolve_left same)
        rw [look_put, ite_eq_right (Ne.symm same)] at hx'
        exact ⟨x', y', hx', hy', e⟩

/-- Settling charges each row the uses name once, with everything they charge to it, and no other. -/
theorem settle_rows {timeMs : Nat} {uses : List Use} {g h : Grants} (e : settleUses timeMs uses g = .ok h) (id : ObjectId) :
    (id ∉ uses.flatMap Use.charged → look h id = look g id) ∧
    (id ∈ uses.flatMap Use.charged → ∃ x y, look g id = some x ∧ chargeRow timeMs x (chargedTo uses id) = .ok y ∧
      look h id = some y) := by
  have := charges_rows eraseDups_nodup e id
  rwa [List.mem_eraseDups] at this

structure Charged (timeMs : Nat) (x y : GrantRecord) (amount : Nat) : Prop where
  limits : y.limits = x.limits
  lineage : y.lineage = x.lineage
  revoked : y.revoked = x.revoked
  perTx : ∀ n ∈ x.limits.perTx, amount ≤ n.val
  total : ∀ n ∈ x.limits.total, y.used = x.used + amount ∧ y.used ≤ n.val
  later : x.period ≤ x.limits.periodAt timeMs
  period : ∀ p ∈ x.limits.period, y.period = timeMs / p.lengthMs ∧ y.usedInPeriod ≤ p.amount.val ∧
    y.usedInPeriod = (if timeMs / p.lengthMs = x.period then x.usedInPeriod else 0) + amount

theorem chargeRow_ok {timeMs : Nat} {x y : GrantRecord} {amount : Nat} (h : chargeRow timeMs x amount = .ok y) :
    Charged timeMs x y amount := by
  simp only [chargeRow, bind_ok, require_ok, Except.ok.injEq] at h
  obtain ⟨_, _, _, later, _, _, _, ⟨perTx, total, period⟩, rfl⟩ := h
  refine ⟨rfl, rfl, rfl, perTx, fun n hn => ?_, later, fun p hp => ?_⟩
  · have t := total n hn
    simp only [Option.mem_def] at hn
    simp only [hn, Option.isSome_some, ↓reduceIte] at t ⊢
    exact ⟨trivial, t⟩
  · have t := period p hp
    simp only [Option.mem_def] at hp
    simp only [hp, Option.isSome_some, ↓reduceIte, Limits.periodAt, Option.map_some, Option.getD_some] at t ⊢
    exact ⟨trivial, t, trivial⟩

/-! ## Uses read rows that are not revoked -/

/-- Everything a use is charged to has a row, not revoked. -/
def LiveUse (g : Grants) (u : Use) : Prop := ∀ id ∈ u.charged, ∃ x, look g id = some x ∧ x.revoked = false

theorem live_ok {g : Grants} {ids : List ObjectId} (h : requireLive g ids = .ok ()) :
    ∀ id ∈ ids, ∃ x, look g id = some x ∧ x.revoked = false := by
  intro id hid
  have := each_ok.mp h id hid
  simp only [bind_ok, require_ok, row_ok] at this
  exact this

theorem usable_live {b : IntentBody} {timeMs : Nat} {g : Grants} {h : Held} (e : requireUsable b timeMs g h = .ok ()) :
    ∀ id ∈ h.charged, ∃ x, look g id = some x ∧ x.revoked = false := by
  simp only [requireUsable, bind_ok] at e
  obtain ⟨_, _, _, _, _, _, e⟩ := e
  exact live_ok e

theorem exercise_live {b : IntentBody} {timeMs : Nat} {g : Grants} {uses next : List Use} {h : Held} {p : Purpose} {n : Nat}
    (e : exercise b timeMs g uses h p n = .ok next) (all : ∀ u ∈ uses, LiveUse g u) : ∀ u ∈ next, LiveUse g u := by
  simp only [exercise, bind_ok, Except.ok.injEq] at e
  obtain ⟨_, usable, _, _, _, _, rfl⟩ := e
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact all u hu
  · simp only [List.mem_singleton] at hu
    subst hu
    exact usable_live usable

theorem useSpend_live {b : IntentBody} {timeMs : Nat} {g : Grants} {l : Loaded} {s t : AuthState} {h : Held} {source : Source}
    (e : useSpend b timeMs g l s h source = .ok t) (all : ∀ u ∈ s.uses, LiveUse g u) : ∀ u ∈ t.uses, LiveUse g u := by
  unfold useSpend at e
  split at e
  · simp only [bind_ok, Except.ok.injEq] at e
    obtain ⟨_, _, _, _, uses, eu, rfl⟩ := e
    exact exercise_live eu all
  · simp at e
  · simp at e

theorem useCapability_live {b : IntentBody} {timeMs : Nat} {g : Grants} {l : Loaded} {s t : AuthState} {u : CapabilityUse}
    (e : useCapability b timeMs g l s u = .ok t) (all : ∀ u ∈ s.uses, LiveUse g u) : ∀ u ∈ t.uses, LiveUse g u := by
  simp only [useCapability, bind_ok] at e
  obtain ⟨h, _, e⟩ := e
  split at e
  · exact useSpend_live e all
  · exact useSpend_live e all
  · simp only [useAct, bind_ok] at e
    obtain ⟨_, _, e⟩ := e
    split at e
    · simp only [bind_ok, Except.ok.injEq] at e
      obtain ⟨_, _, uses, eu, rfl⟩ := e
      exact exercise_live eu all
    · simp at e

theorem authorizeDelta_live {b : IntentBody} {timeMs : Nat} {defs : ResourceId → Option ResourceDescriptor} {g : Grants} {l : Loaded}
    {uses next : List Use} {d : ResourceDelta} (e : authorizeDelta b timeMs defs g l uses d = .ok next) (all : ∀ u ∈ uses, LiveUse g u) : ∀ u ∈ next, LiveUse g u := by
  unfold authorizeDelta at e
  split at e
  · simp only [bind_ok, Except.ok.injEq] at e
    obtain ⟨_, _, rfl⟩ := e
    exact all
  · simp only [bind_ok] at e
    obtain ⟨h, _, _, _, e⟩ := e
    exact exercise_live e all

/-- Stage 3's grants: revocations, then uses that read what they left, then their charges. -/
theorem authorize_ok {b : IntentBody} {timeMs : Nat} {defs : ResourceId → Option ResourceDescriptor} {g : Grants} {l : Loaded} {a : Authority}
    (h : authorize b timeMs defs g l = .ok a) :
    ∃ live, steps (revoke (speaks b.requiredSigners l)) g b.revocations = .ok live ∧ (∀ u ∈ a.uses, LiveUse live u) ∧
      settleUses timeMs a.uses live = .ok a.grants := by
  simp only [authorize, bind_ok, Except.ok.injEq] at h
  obtain ⟨live, hl, needed, _, s, hs, _, _, uses, hu, charged, hc, rfl⟩ := h
  refine ⟨live, hl, ?_, hc⟩
  have first := steps_invariant (fun s : AuthState => ∀ u ∈ s.uses, LiveUse live u)
    (fun _ _ _ _ p e => useCapability_live e p) (by simp) hs
  exact steps_invariant (fun uses : List Use => ∀ u ∈ uses, LiveUse live u)
    (fun _ _ _ _ p e => authorizeDelta_live e p) first hu

/-! ## Issue -/

/-- A delegated capability: its parent is held here, usable, and gives everything the child has. -/
structure Delegated (b : IntentBody) (timeMs : Nat) (l : Loaded) (g : Grants) (c : Capability) (h : Held) : Prop where
  among : h.object ∈ l.inputs ∨ h.object ∈ l.refs
  carries : h.object.capability = some h.cap
  usable : requireUsable b timeMs g h = .ok ()
  lineage : c.lineage = h.cap.lineage ++ [h.object.ref.objectId]
  shallower : c.delegationDepth < h.cap.delegationDepth
  narrower : c.spec.Narrows h.cap.spec
  within : c.Within h.cap

theorem findHeld_ok {l : Loaded} {p : VersionedObject → Bool} {h : Held} (e : findHeld l p = .ok h) :
    (h.object ∈ l.inputs ∨ h.object ∈ l.refs) ∧ h.object.capability = some h.cap ∧ p h.object = true := by
  have one : ∀ (os : List VersionedObject) (c : Bool), holdCap (os.find? p) c = some h →
      h.object ∈ os ∧ h.object.capability = some h.cap ∧ p h.object = true := by
    intro os c e
    simp only [holdCap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨o, ho, k, hk, rfl⟩ := e
    exact ⟨List.mem_of_find?_eq_some ho, hk, List.find?_some ho⟩
  unfold findHeld at e
  split at e
  · rename_i x hx
    simp only [Except.ok.injEq] at e
    subst e
    split at hx
    · exact ⟨.inl (one _ _ hx).1, (one _ _ hx).2⟩
    · exact ⟨.inr (one _ _ hx).1, (one _ _ hx).2⟩
  · simp at e

/-- What one output does to the rows, and why it may carry its capability. -/
theorem capabilityOutput_ok {b : IntentBody} {timeMs : Nat} {l : Loaded} {g h : Grants} {x : ProposedObject × VersionedObject}
    (e : checkCapabilityOutput b timeMs l g x = .ok h) :
    h = g ∨ ∃ c who, x.1.capability = some c ∧ x.1.identity = .fresh ∧ h = put g x.2.ref.objectId (issued c who) ∧
      (c.lineage = [] ∧ (who ∈ b.requiredSigners ∨ (grantingObject l x.1).isSome = true) ∨ ∃ parent, Delegated b timeMs l g c parent) := by
  unfold checkCapabilityOutput at e
  split at e
  · simp only [Except.ok.injEq] at e; exact .inl e.symm
  rename_i c hc
  split at e
  · simp only [bind_ok, Except.ok.injEq] at e
    obtain ⟨_, _, rfl⟩ := e
    exact .inl rfl
  · cases e
  rename_i fresh
  split at e
  · rename_i root
    simp only [bind_ok, require_ok, Except.ok.injEq] at e
    obtain ⟨p, _, _, signed, rfl⟩ := e
    exact .inr ⟨c, p, hc, fresh, rfl, .inl ⟨List.getLast?_eq_none_iff.mp root, signed⟩⟩
  · rename_i last _
    simp only [bind_ok, require_ok, Except.ok.injEq] at e
    obtain ⟨parent, found, _, usable, _, ⟨lin, depth, narrow, within⟩, rfl⟩ := e
    obtain ⟨among, carries, _⟩ := findHeld_ok found
    exact .inr ⟨c, parent.party, hc, fresh, rfl, .inr ⟨parent, among, carries, usable, lin, depth, narrow, within⟩⟩

/-- Rows after issue: as before, or new under the id of a fresh output. -/
def Extends (fresh : ObjectId → Prop) (g h : Grants) : Prop :=
  ∀ id, look h id = look g id ∨ (fresh id ∧ ∃ c who, look h id = some (issued c who))

theorem outputs_extend {b : IntentBody} {timeMs : Nat} {l : Loaded} {g h : Grants}
    (e : checkCapabilityOutputs b timeMs l g = .ok h) :
    Extends (fun id => ∃ x ∈ b.proposedOutputs.zip l.outputs, x.1.identity = .fresh ∧ x.2.ref.objectId = id) g h := by
  refine steps_rel (Extends _) (fun _ _ => .inl rfl) ?_ ?_ e
  · intro a m z am mz id
    rcases mz id with e | n
    · rcases am id with e' | ⟨f, c, who, e'⟩
      · exact .inl (e.trans e')
      · exact .inr ⟨f, c, who, e.trans e'⟩
    · exact .inr n
  · intro a x z hx e id
    rcases capabilityOutput_ok e with rfl | ⟨c, who, _, fresh, rfl, _⟩
    · exact .inl rfl
    · rw [look_put]
      by_cases h : x.2.ref.objectId = id
      · exact .inr ⟨⟨x, hx, fresh, h⟩, c, who, by rw [ite_eq_left h]⟩
      · exact .inl (by rw [ite_eq_right h])

/-! ## Rows of real capabilities -/

/-- An id that names, or once named, an object. -/
def Taken (s : LedgerState) (id : ObjectId) : Prop := (s.object? id).isSome = true ∨ s.isConsumed ⟨id, 0⟩

/-- Every row belongs to an object that exists or existed, and an object past version 0 was consumed
    at version 0; so a fresh output never takes the id of an old capability. -/
structure Rooted (s : LedgerState) : Prop where
  rows : ∀ id, (look s.grants id).isSome = true → Taken s id
  aged : ∀ o ∈ s.objects, o.ref.version ≠ 0 → s.isConsumed ⟨o.ref.objectId, 0⟩

theorem settle_grants {c : BatchContext} {s : LedgerState} {b : IntentBody} {a : Authorized} {z : Balance} {q : Accounts} {g : Grants}
    (h : settleStage c s b a = .ok (z, q, g)) :
    checkCapabilityOutputs b c.effectiveTimeMs a.loaded a.authority.grants = .ok g := by
  simp only [settleStage, bind_ok, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨_, _, _, _, _, h, _, _, rfl⟩ := h
  exact h

theorem read_authority {c : BatchContext} {s : LedgerState} {b : IntentBody} {outputs : List VersionedObject} {a : Authorized}
    (h : readStage c s b outputs = .ok a) :
    authorize b c.effectiveTimeMs (knownTo s b a.published).definition s.grants a.loaded = .ok a.authority := by
  simp only [readStage, bind_ok, require_ok] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, e⟩ := h
  simp only [Except.ok.injEq] at e
  subst e
  exact h

/-- A fresh output's id was never taken. -/
theorem fresh_untaken {s : LedgerState} {b : IntentBody} {id : Digest32} {outputs : List VersionedObject}
    (made : materialize b id = .ok outputs) (created : ∀ o ∈ outputs, checkNewOutput s o = .ok ())
    {x : ProposedObject × VersionedObject} (hx : x ∈ b.proposedOutputs.zip outputs) (fresh : x.1.identity = .fresh) :
    ¬Taken s x.2.ref.objectId := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨hp, ho⟩ := List.getElem?_zip_eq_some.mp hj
  have at_j : b.proposedOutputs.zipIdx[j]? = some (x.1, j) := by simp [List.getElem?_zipIdx, hp]
  obtain ⟨r, hr, e⟩ := collect_get (materialize_ok made).1 at_j
  rw [List.getElem?_map, ho, Option.map_some, Option.some.injEq] at hr
  subst hr
  have zero : x.2.ref.version = 0 := by
    rcases outputRef_ok e with ⟨_, e⟩ | ⟨i, _, e, _⟩
    · rw [e]
    · rw [fresh] at e; cases e
  have new := created x.2 (List.mem_of_getElem? ho)
  simp only [checkNewOutput, bind_ok, require_ok] at new
  obtain ⟨_, _, new⟩ := new
  obtain ⟨dead, unused⟩ := new zero
  rintro (live | gone)
  · rw [dead] at live; cases live
  · apply unused
    have : x.2.ref = ⟨x.2.ref.objectId, 0⟩ := by rw [← zero]
    rw [this]; exact gone

/-- What a transition does to one row it finds: it may revoke it, and charges it at most once. -/
structure RowStep (timeMs : Nat) (uses : List Use) (id : ObjectId) (x y : GrantRecord) : Prop where
  limits : y.limits = x.limits
  revoked : x.revoked = true → y.revoked = true
  moved : (id ∉ uses.flatMap Use.charged ∧ y.used = x.used ∧ y.period = x.period ∧ y.usedInPeriod = x.usedInPeriod) ∨
    ∃ r, Charged timeMs { x with revoked := r } y (chargedTo uses id)

theorem grants_step {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (rooted : Rooted s)
    (h : transition c s tx = .accepted a) (id : ObjectId) :
    (∀ x, look s.grants id = some x → ∃ y, look a.next.grants id = some y ∧
      RowStep c.effectiveTimeMs a.authorized.authority.uses id x y) ∧
    (look s.grants id = none → id ∉ a.authorized.authority.uses.flatMap Use.charged ∧
      (look a.next.grants id = none ∨ ∃ cap who, look a.next.grants id = some (issued cap who))) := by
  have st := accepted_stages h
  obtain ⟨_, _, made, _⟩ := syntax_ok st.syntaxOk
  have reads := read_ok st.readOk
  obtain ⟨live, revoked, _, settled⟩ := authorize_ok (read_authority st.readOk)
  have kept := revokes_kept revoked id
  have rows := settle_rows settled id
  have ext := outputs_extend (settle_grants st.settleOk) id
  have next : a.next.grants = a.grants := by rw [st.nextIs]; rfl
  rw [next]
  refine ⟨fun x hx => ?_, fun none => ?_⟩
  · have unextended : look a.grants id = look a.authorized.authority.grants id := by
      rcases ext with e | ⟨⟨z, hz, fresh, rfl⟩, _⟩
      · exact e
      · rw [reads.outputs] at hz
        exact absurd (rooted.rows _ (by simp [hx])) (fresh_untaken made reads.created hz fresh)
    rw [unextended]
    obtain ⟨r, hr, mono⟩ := kept.2 x hx
    by_cases used : id ∈ a.authorized.authority.uses.flatMap Use.charged
    · obtain ⟨x', y, hx', hy, e⟩ := rows.2 used
      rw [hr] at hx'
      cases hx'
      have ch := chargeRow_ok hy
      exact ⟨y, e, ch.limits, fun e => ch.revoked.trans (mono e), .inr ⟨r, ch⟩⟩
    · exact ⟨_, (rows.1 used).trans hr, rfl, mono, .inl ⟨used, rfl, rfl, rfl⟩⟩
  · have gone := kept.1 none
    have unused : id ∉ a.authorized.authority.uses.flatMap Use.charged := by
      intro used
      obtain ⟨x, _, hx, _⟩ := rows.2 used
      rw [gone] at hx; cases hx
    refine ⟨unused, ?_⟩
    rcases ext with e | ⟨_, n⟩
    · exact .inl (e.trans ((rows.1 unused).trans gone))
    · exact .inr n

theorem taken_next {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (rooted : Rooted s)
    (h : transition c s tx = .accepted a) {id : ObjectId} (taken : Taken s id) : Taken a.next id := by
  have st := accepted_stages h
  have next := st.nextIs
  have kept : ∀ r, s.isConsumed r → a.next.isConsumed r := by
    intro r hr
    rw [next]
    simp only [LedgerState.isConsumed, commit, List.map_append, List.mem_append] at hr ⊢
    exact .inr hr
  rcases taken with live | gone
  · obtain ⟨o, mem, e⟩ := List.find?_isSome.mp live
    have e : o.ref.objectId = id := by simpa using e
    by_cases spent : id ∈ tx.body.consumedInputs.map (·.objectId)
    · -- consumed now: at version 0, or it was consumed at version 0 before
      right
      obtain ⟨q, hq, eq⟩ := List.mem_map.mp spent
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
      obtain ⟨o', _, ho'⟩ := collect_get (read_ok st.readOk).inputs hi
      obtain ⟨mem', ref', _⟩ := input_mem ho'
      by_cases zero : q.version = 0
      · rw [next]
        simp only [LedgerState.isConsumed, commit, List.map_append, List.mem_append, List.map_map, List.mem_map]
        exact .inl ⟨q, hq, by simp only [Function.comp]; rw [← eq, ← zero]⟩
      · have := kept _ (rooted.aged o' mem' (by rw [ref']; exact zero))
        rw [ref', eq] at this
        exact this
    · left
      rw [next]
      simp only [LedgerState.object?, commit, List.find?_isSome, List.mem_append, List.mem_filter]
      exact ⟨o, .inr ⟨mem, by simpa [e] using spent⟩, by simpa using e⟩
  · exact .inr (kept _ gone)

theorem rooted_next {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (rooted : Rooted s)
    (h : transition c s tx = .accepted a) : Rooted a.next := by
  have st := accepted_stages h
  obtain ⟨_, _, made, _⟩ := syntax_ok st.syntaxOk
  have reads := read_ok st.readOk
  refine ⟨fun id hid => ?_, fun o ho past => ?_⟩
  · cases old : look s.grants id with
    | some x => exact taken_next rooted h (rooted.rows id (by simp [old]))
    | none =>
      -- a new row is a fresh output's
      obtain ⟨live, revoked, _, settled⟩ := authorize_ok (read_authority st.readOk)
      have unused := ((grants_step rooted h id).2 old).1
      have before := ((settle_rows settled id).1 unused).trans ((revokes_kept revoked id).1 old)
      have next : a.next.grants = a.grants := by rw [st.nextIs]; rfl
      rw [next] at hid
      rcases outputs_extend (settle_grants st.settleOk) id with e | ⟨⟨z, hz, fresh, rfl⟩, _⟩
      · rw [e, before] at hid; cases hid
      · rw [reads.outputs] at hz
        left
        rw [st.nextIs]
        simp only [LedgerState.object?, commit, List.find?_isSome, List.mem_append]
        exact ⟨z.2, .inl (kept_mem hz (by simp [ProposedObject.isPayment, fresh])), by simp⟩
  · have next := st.nextIs
    rw [next] at ho
    simp only [commit, List.mem_append, List.mem_filter] at ho
    rcases ho with new | ⟨old, _⟩
    · obtain ⟨⟨p, j⟩, _, e⟩ := collect_mem (materialize_ok made).1 (List.mem_map_of_mem ((kept_sublist _ _).subset new))
      rcases outputRef_ok e with ⟨_, e⟩ | ⟨i, q, _, hq, e, _⟩
      · rw [e] at past; exact absurd rfl past
      · -- a successor: its input's id was live, so it is taken, and it is consumed now
        obtain ⟨o', _, ho'⟩ := collect_get reads.inputs hq
        obtain ⟨mem', ref', _⟩ := input_mem ho'
        rw [e]
        by_cases zero : q.version = 0
        · rw [next]
          simp only [LedgerState.isConsumed, commit, List.map_append, List.mem_append, List.map_map, List.mem_map]
          exact .inl ⟨q, List.mem_of_getElem? hq, by simp only [Function.comp]; rw [← zero]⟩
        · have := rooted.aged o' mem' (by rw [ref']; exact zero)
          rw [ref'] at this
          rw [next]
          simp only [LedgerState.isConsumed, commit, List.map_append, List.mem_append] at this ⊢
          exact .inr this
    · have := rooted.aged o old past
      rw [next]
      simp only [LedgerState.isConsumed, commit, List.map_append, List.mem_append] at this ⊢
      exact .inr this

/-! ## Totals and periods over a history -/

/-- What a run uses under a capability, in the transitions `during` selects. -/
def usedOver (during : Step → Bool) (txs : List Step) (id : ObjectId) : Nat :=
  ((txs.filter during).map fun x => usedUnder x.did.authorized.authority.uses id).sum

/-- How much a row still allows of what `during` selects, given a step from it. -/
private theorem over_run {id : ObjectId} {during : Step → Bool} (room : GrantRecord → Nat) (fits : GrantRecord → Prop)
    (one : ∀ (x : Step) (r z : GrantRecord), fits r → RowStep x.context.effectiveTimeMs x.did.authorized.authority.uses id r z →
      fits z ∧ (if during x then chargedTo x.did.authorized.authority.uses id else 0) + room z ≤ room r)
    {s t : LedgerState} {txs : List Step} (run : Run s txs t) (rooted : Rooted s) {r : GrantRecord}
    (hr : look s.grants id = some r) (hf : fits r) : usedOver during txs id ≤ room r := by
  induction run generalizing r with
  | nil => simp [usedOver]
  | @step c s t tx a rest accepted _ _ ih =>
    obtain ⟨z, hz, step⟩ := (grants_step rooted accepted id).1 r hr
    obtain ⟨fz, le⟩ := one ⟨c, tx, a⟩ r z hf step
    have more := ih (rooted_next rooted accepted) hz fz
    have use := usedUnder_le a.authorized.authority.uses id
    simp only [usedOver, List.filter_cons] at more ⊢
    simp only at le
    split <;> rename_i d <;> simp only [d, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons] at le ⊢ <;> omega

/-- **Total use under a capability.** From any state where it has a row, everything a run uses under
    it, its descendants' uses included, and what was used before come to at most its `total`. -/
theorem total_from_row {s t : LedgerState} {txs : List Step} (run : Run s txs t) (rooted : Rooted s) {id : ObjectId}
    {r : GrantRecord} (hr : look s.grants id = some r) {m : U256} (hm : r.limits.total = some m) (within : r.used ≤ m.val) :
    usedOver (fun _ => true) txs id + r.used ≤ m.val := by
  have := over_run (id := id) (during := fun _ => true) (fun x => m.val - x.used)
    (fun x => x.limits.total = some m ∧ x.used ≤ m.val) ?_ run rooted hr ⟨hm, within⟩
  · omega
  · rintro x r z ⟨ht, le⟩ step
    rcases step.moved with ⟨out, used, _, _⟩ | ⟨q, ch⟩
    · refine ⟨⟨step.limits ▸ ht, used ▸ le⟩, ?_⟩
      simp only [↓reduceIte, uncharged out, used]
      omega
    · obtain ⟨e, l⟩ := ch.total m ht
      simp only at e
      refine ⟨⟨step.limits ▸ ht, l⟩, ?_⟩
      simp only [↓reduceIte]
      omega

/-- **Use within one period.** Whatever the dates of a run's transitions, those of one period use
    under a capability at most the period's amount. -/
theorem period_from_row {s t : LedgerState} {txs : List Step} (run : Run s txs t) (rooted : Rooted s) {id : ObjectId}
    {r : GrantRecord} (hr : look s.grants id = some r) {p : PeriodLimit} (hp : r.limits.period = some p)
    (within : r.usedInPeriod ≤ p.amount.val) (k : Nat) :
    usedOver (fun x => x.context.effectiveTimeMs / p.lengthMs = k) txs id ≤ p.amount.val := by
  have := over_run (id := id) (during := fun x => x.context.effectiveTimeMs / p.lengthMs = k)
    (fun x => if x.period < k then p.amount.val else if x.period = k then p.amount.val - x.usedInPeriod else 0)
    (fun x => x.limits.period = some p ∧ x.usedInPeriod ≤ p.amount.val) ?_ run rooted hr ⟨hp, within⟩
  · split at this
    · exact this
    · split at this <;> omega
  · rintro x r z ⟨ht, le⟩ step
    rcases step.moved with ⟨out, _, per, inp⟩ | ⟨q, ch⟩
    · refine ⟨⟨step.limits ▸ ht, inp ▸ le⟩, ?_⟩
      simp only [uncharged out, ite_self, per, inp, Nat.zero_add, Nat.le_refl]
    · obtain ⟨now, l, e⟩ := ch.period p ht
      have later := ch.later
      simp only [Limits.periodAt, ht, Option.map_some, Option.getD_some] at later e
      refine ⟨⟨step.limits ▸ ht, l⟩, ?_⟩
      rw [now]
      simp only [decide_eq_true_eq]
      by_cases hk : x.context.effectiveTimeMs / p.lengthMs = k
      · subst hk
        simp only [↓reduceIte, Nat.lt_irrefl]
        by_cases same : x.context.effectiveTimeMs / p.lengthMs = r.period
        · rw [ite_eq_left same] at e
          rw [ite_eq_right (by omega), ite_eq_left same.symm]
          omega
        · rw [ite_eq_right same] at e
          rw [ite_eq_left (by omega)]
          omega
      · simp only [hk, ↓reduceIte, Nat.zero_add]
        split
        · rw [ite_eq_left (by omega)]; exact Nat.le_refl _
        · exact Nat.zero_le _

/-- Rows within their limits. -/
def Bounded (s : LedgerState) : Prop := ∀ id r, look s.grants id = some r →
  (∀ m ∈ r.limits.total, r.used ≤ m.val) ∧ ∀ p ∈ r.limits.period, r.usedInPeriod ≤ p.amount.val

/-- A bound that holds from any row holds of a whole run, also when the capability is issued in it:
    before its issue nothing can be used under it. -/
private theorem from_issue {id : ObjectId} {during : Step → Bool} {m : Nat} (limited : Limits → Prop)
    (row : ∀ {s t : LedgerState} {txs : List Step}, Run s txs t → Rooted s → ∀ r, look s.grants id = some r → limited r.limits →
      ((∀ m ∈ r.limits.total, r.used ≤ m.val) ∧ ∀ p ∈ r.limits.period, r.usedInPeriod ≤ p.amount.val) →
      usedOver during txs id ≤ m)
    {s t : LedgerState} {txs : List Step} (run : Run s txs t) (rooted : Rooted s) (bounded : Bounded s)
    {g : GrantRecord} (hg : look t.grants id = some g) (hl : limited g.limits) : usedOver during txs id ≤ m := by
  have limits_kept : ∀ {s t : LedgerState} {txs : List Step}, Run s txs t → Rooted s → ∀ r, look s.grants id = some r →
      ∀ g, look t.grants id = some g → g.limits = r.limits := by
    intro s t txs run
    induction run with
    | nil => intro _ r hr g hg; rw [hr] at hg; cases hg; rfl
    | step accepted _ _ ih =>
      intro rooted r hr g hg
      obtain ⟨z, hz, st⟩ := (grants_step rooted accepted id).1 r hr
      exact (ih (rooted_next rooted accepted) z hz g hg).trans st.limits
  cases hs : look s.grants id with
  | some r => exact row run rooted r hs (limits_kept run rooted r hs g hg ▸ hl) (bounded id r hs)
  | none =>
    clear bounded
    induction run with
    | nil => rw [hs] at hg; cases hg
    | @step c s t tx a rest accepted hash more ih =>
      obtain ⟨unused, after⟩ := (grants_step rooted accepted id).2 hs
      have zero : usedUnder a.authorized.authority.uses id = 0 :=
        Nat.le_zero.mp ((uncharged unused) ▸ usedUnder_le a.authorized.authority.uses id)
      have rest_le : usedOver during rest id ≤ m := by
        rcases after with none | ⟨cap, who, e⟩
        · exact ih (rooted_next rooted accepted) hg none
        · refine row more (rooted_next rooted accepted) _ e
            (limits_kept more (rooted_next rooted accepted) _ e g hg ▸ hl) ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
      simp only [usedOver, List.filter_cons] at rest_le ⊢
      split
      · simp only [List.map_cons, List.sum_cons, zero]; omega
      · exact rest_le

/-- **No run uses more than `total` under a capability**, its descendants' uses included, whether it
    existed before the run or was issued in it. -/
theorem total_never_exceeded {s t : LedgerState} {txs : List Step} (run : Run s txs t) (rooted : Rooted s) (bounded : Bounded s)
    {id : ObjectId} {g : GrantRecord} (hg : look t.grants id = some g) {m : U256} (hm : g.limits.total = some m) :
    usedOver (fun _ => true) txs id ≤ m.val :=
  from_issue (fun l => l.total = some m)
    (fun run rooted r hr hl within => by have := total_from_row run rooted hr hl (within.1 m hl); omega)
    run rooted bounded hg hm

/-- **No run uses more than a period's amount in one period** under a capability. -/
theorem period_never_exceeded {s t : LedgerState} {txs : List Step} (run : Run s txs t) (rooted : Rooted s) (bounded : Bounded s)
    {id : ObjectId} {g : GrantRecord} (hg : look t.grants id = some g) {p : PeriodLimit} (hp : g.limits.period = some p) (k : Nat) :
    usedOver (fun x => x.context.effectiveTimeMs / p.lengthMs = k) txs id ≤ p.amount.val :=
  from_issue (fun l => l.period = some p)
    (fun run rooted _ hr hl within => period_from_row run rooted hr hl (within.2 p hl) k)
    run rooted bounded hg hp

/-- Every accepted transition leaves rows within their limits. -/
theorem bounded_next {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (rooted : Rooted s)
    (bounded : Bounded s) (h : transition c s tx = .accepted a) : Bounded a.next := by
  intro id z hz
  cases hs : look s.grants id with
  | none =>
    rcases ((grants_step rooted h id).2 hs).2 with none | ⟨cap, who, e⟩
    · rw [none] at hz; cases hz
    · rw [e] at hz
      cases hz
      exact ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  | some r =>
    obtain ⟨y, hy, st⟩ := (grants_step rooted h id).1 r hs
    rw [hy] at hz
    cases hz
    rcases st.moved with ⟨_, used, _, inp⟩ | ⟨q, ch⟩
    · rw [st.limits, used, inp]; exact bounded id r hs
    · rw [st.limits]
      exact ⟨fun m hm => (ch.total m hm).2, fun p hp => (ch.period p hp).2.1⟩

/-! ## Revocation and delegation -/

/-- Nothing a transition does relies on `id`: no use is charged to it, and nothing is delegated
    under it. -/
def Unused (x : Step) (id : ObjectId) : Prop :=
  (∀ u ∈ x.did.authorized.authority.uses, id ∉ u.charged) ∧
  ∀ o ∈ x.tx.body.proposedOutputs, o.identity = .fresh → ∀ c ∈ o.capability, id ∉ c.lineage

/-- A row stage 3 leaves is still there, unchanged, whenever stage 4 judges an output. -/
def Holds (g h : Grants) : Prop := ∀ id x, look g id = some x → look h id = some x

/-- Every fresh output's capability was accepted against rows that hold what stage 3 left. -/
theorem output_judged {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (rooted : Rooted s)
    (h : transition c s tx = .accepted a) {o : ProposedObject} (ho : o ∈ tx.body.proposedOutputs) :
    ∃ v g z, Holds a.authorized.authority.grants g ∧
      checkCapabilityOutput tx.body c.effectiveTimeMs a.authorized.loaded g (o, v) = .ok z := by
  have st := accepted_stages h
  obtain ⟨_, _, made, _⟩ := syntax_ok st.syntaxOk
  have reads := read_ok st.readOk
  have len : a.authorized.loaded.outputs.length = tx.body.proposedOutputs.length := by
    rw [reads.outputs]; simpa using collect_length (materialize_ok made).1
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ho
  have hj' : j < a.authorized.loaded.outputs.length := len ▸ (List.getElem?_eq_some_iff.mp hj).1
  have mem : (o, a.authorized.loaded.outputs[j]) ∈ tx.body.proposedOutputs.zip a.authorized.loaded.outputs :=
    List.mem_of_getElem? (i := j) (List.getElem?_zip_eq_some.mpr ⟨hj, by simp [hj']⟩)
  obtain ⟨live, revoked, _, settled⟩ := authorize_ok (read_authority st.readOk)
  obtain ⟨g, z, held, e⟩ := steps_reach (Holds a.authorized.authority.grants) (fun g x z hx held e => by
    rcases capabilityOutput_ok e with rfl | ⟨cap, who, _, fresh, rfl, _⟩
    · exact held
    · intro id y hy
      rw [look_put]
      by_cases same : x.2.ref.objectId = id
      · -- a row stage 3 left is an old capability's, whose id no fresh output takes
        exfalso
        subst same
        rw [reads.outputs] at hx
        refine fresh_untaken made reads.created hx fresh (rooted.rows _ ?_)
        cases old : look s.grants x.2.ref.objectId with
        | some _ => rfl
        | none =>
          have gone := (revokes_kept revoked _).1 old
          have rows := settle_rows settled x.2.ref.objectId
          by_cases used : x.2.ref.objectId ∈ a.authorized.authority.uses.flatMap Use.charged
          · obtain ⟨_, _, hx', _⟩ := rows.2 used
            rw [gone] at hx'; cases hx'
          · rw [rows.1 used, gone] at hy; cases hy
      · rw [ite_eq_right same]; exact held id y hy) (fun _ _ h => h) (settle_grants st.settleOk) _ mem
  exact ⟨_, g, z, held, e⟩

/-- **Delegation narrows.** A capability on a fresh output is a root signed for by its granter, or granted
    by the guarded object it is an allowance of (whose predicate judged it, `grants_by_leave`),
    or the child of one this transition holds: usable, not revoked, deeper, and with scope, recipients
    and bounds that contain the child's. -/
theorem delegation_narrows {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (rooted : Rooted s)
    (h : transition c s tx = .accepted a) {o : ProposedObject} (ho : o ∈ tx.body.proposedOutputs) (fresh : o.identity = .fresh)
    {cap : Capability} (hc : o.capability = some cap) :
    (cap.lineage = [] ∧ ∃ p, rootRevoker (fun r => tx.body.definitions.find? (·.resourceId = r)) cap.spec = .ok p ∧
      (p ∈ tx.body.requiredSigners ∨ (grantingObject a.authorized.loaded o).isSome = true)) ∨
    ∃ g parent, Holds a.authorized.authority.grants g ∧
      Delegated tx.body c.effectiveTimeMs a.authorized.loaded g cap parent := by
  obtain ⟨v, g, z, held, e⟩ := output_judged rooted h ho
  unfold checkCapabilityOutput at e
  simp only [hc, fresh] at e
  split at e
  · rename_i root
    simp only [bind_ok, require_ok] at e
    obtain ⟨p, may, _, signed, _⟩ := e
    exact .inl ⟨List.getLast?_eq_none_iff.mp root, p, may, signed⟩
  · simp only [bind_ok, require_ok, Except.ok.injEq] at e
    obtain ⟨parent, found, _, usable, _, ⟨lin, depth, narrow, within⟩, _⟩ := e
    obtain ⟨among, carries, _⟩ := findHeld_ok found
    exact .inr ⟨g, parent, held, among, carries, usable, lin, depth, narrow, within⟩

/-- A successor output carries its input's capability unchanged, or none. -/
theorem successor_unchanged {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (rooted : Rooted s)
    (h : transition c s tx = .accepted a) {o : ProposedObject} (ho : o ∈ tx.body.proposedOutputs) {i : Nat}
    (next : o.identity = .successor i) {cap : Capability} (hc : o.capability = some cap) :
    ∃ x, a.authorized.loaded.inputs[i]? = some x ∧ x.capability = some cap := by
  obtain ⟨v, g, z, _, e⟩ := output_judged rooted h ho
  unfold checkCapabilityOutput at e
  simp only [hc, next, bind_ok, require_ok] at e
  obtain ⟨_, ⟨x, hx, e⟩, _⟩ := e
  exact ⟨x, hx, e⟩

/-- What the revocations of a transition, or of one before it, leave revoked is not relied on. -/
private theorem unused_when_revoked {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (rooted : Rooted s)
    (h : transition c s tx = .accepted a) {id : ObjectId}
    (dead : ∀ live, steps (revoke (speaks tx.body.requiredSigners a.authorized.loaded)) s.grants tx.body.revocations = .ok live →
      ∃ x, look live id = some x ∧ x.revoked = true) : Unused ⟨c, tx, a⟩ id := by
  have st := accepted_stages h
  obtain ⟨live, revoked, uses, settled⟩ := authorize_ok (read_authority st.readOk)
  obtain ⟨x, hx, rx⟩ := dead live revoked
  refine ⟨fun u hu mem => ?_, fun o ho fresh cap hc mem => ?_⟩
  · obtain ⟨y, hy, ry⟩ := uses u hu id mem
    rw [hx] at hy
    cases hy
    rw [rx] at ry
    cases ry
  · -- charges keep it revoked, so its child's parent would not have been usable
    have still : ∃ y, look a.authorized.authority.grants id = some y ∧ y.revoked = true := by
      have rows := settle_rows settled id
      by_cases used : id ∈ a.authorized.authority.uses.flatMap Use.charged
      · obtain ⟨x', y, hx', hy, e⟩ := rows.2 used
        rw [hx] at hx'
        cases hx'
        exact ⟨y, e, (chargeRow_ok hy).revoked.trans rx⟩
      · exact ⟨x, (rows.1 used).trans hx, rx⟩
    obtain ⟨y, hy, ry⟩ := still
    rcases delegation_narrows rooted h ho fresh hc with ⟨root, _⟩ | ⟨g, parent, held, d⟩
    · rw [root] at mem; cases mem
    · have among : id ∈ parent.charged := by
        rw [d.lineage] at mem
        simp only [Held.charged, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        exact mem.symm
      obtain ⟨w, hw, rw'⟩ := usable_live d.usable id among
      rw [held id y hy] at hw
      cases hw
      rw [ry] at rw'
      cases rw'

/-- **A revocation takes effect at once**: the transition that lists a capability neither uses nor
    delegates anything under it, and leaves its row revoked. -/
theorem revocation_immediate {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (rooted : Rooted s)
    (h : transition c s tx = .accepted a) {id : ObjectId} (listed : id ∈ tx.body.revocations) :
    Unused ⟨c, tx, a⟩ id ∧ ∃ y, look a.next.grants id = some y ∧ y.revoked = true := by
  refine ⟨unused_when_revoked rooted h fun live e => revokes_listed e id listed, ?_⟩
  have st := accepted_stages h
  obtain ⟨live, revoked, _, settled⟩ := authorize_ok (read_authority st.readOk)
  obtain ⟨x, hx, rx⟩ := revokes_listed revoked id listed
  cases old : look s.grants id with
  | none => rw [(revokes_kept revoked id).1 old] at hx; cases hx
  | some r =>
    have unused := (unused_when_revoked rooted h fun live e => revokes_listed e id listed).1
    have free : id ∉ a.authorized.authority.uses.flatMap Use.charged := by
      intro mem
      obtain ⟨u, hu, m⟩ := List.mem_flatMap.mp mem
      exact unused u hu m
    have mid := ((settle_rows settled id).1 free).trans hx
    have next : a.next.grants = a.grants := by rw [st.nextIs]; rfl
    rw [next]
    rcases outputs_extend (settle_grants st.settleOk) id with e | ⟨⟨z, hz, fresh, rfl⟩, _⟩
    · exact ⟨x, e.trans mid, rx⟩
    · rw [(read_ok st.readOk).outputs] at hz
      obtain ⟨_, _, made, _⟩ := syntax_ok st.syntaxOk
      exact absurd (rooted.rows _ (by simp [old])) (fresh_untaken made (read_ok st.readOk).created hz fresh)

/-- **Nothing under a revoked capability is ever used again**, nor delegated: not by the capability,
    nor by any descendant, in any transition of any later run. -/
theorem revoked_never_used {s t : LedgerState} {txs : List Step} (run : Run s txs t) (rooted : Rooted s) {id : ObjectId}
    {r : GrantRecord} (hr : look s.grants id = some r) (dead : r.revoked = true) : ∀ x ∈ txs, Unused x id := by
  induction run generalizing r with
  | nil => simp
  | @step c s t tx a rest accepted _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine unused_when_revoked rooted accepted fun live e => ?_
      obtain ⟨q, hq, mono⟩ := (revokes_kept e id).2 r hr
      exact ⟨_, hq, mono dead⟩
    · obtain ⟨y, hy, st⟩ := (grants_step rooted accepted id).1 r hr
      exact ih (rooted_next rooted accepted) hy (st.revoked dead) x hx

/-! ## Where a history starts -/

/-- **An empty ledger satisfies every hypothesis** of the theorems over runs, so they hold of whatever
    is defined, minted and issued on it. `genesis_sound` says the same of any other start. -/
theorem empty_sound (logId : Digest32) (domainId : String) :
    let s : LedgerState := { logId, domainId }
    Good s ∧ Rooted s ∧ Bounded s := by
  refine ⟨⟨List.nodup_nil, fun o h => ?_, ⟨List.nodup_nil, fun x h => ?_⟩, fun r => ?_, fun r u hu => ?_, List.nodup_nil, fun r => ?_, fun r hr => ?_⟩, ⟨fun id h => ?_, fun o h => ?_⟩,
    fun id r h => ?_⟩
  · cases h
  · cases h
  · simp [LedgerState.held, accountEntries, unitsOf]
  · simp [LedgerState.held, accountEntries, unitsOf] at hu
  · simp [LedgerState.supplyRecord, supplyOf, LedgerState.held, accountEntries, quantityOf]
  · simp [supplyOf] at hr
  · simp [look] at h
  · cases h
  · simp [look] at h

end ChronologLedger

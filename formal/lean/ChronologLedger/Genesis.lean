import ChronologLedger.GrantHistory

/-!
# Where a history starts (`genesis.ts`)

A ledger may start with programs, definitions, account balances, objects and capabilities. The binder
runs `genesisState` before signing them. What it checks is enough: every state it returns satisfies the
invariants the theorems over runs start from (`genesis_sound`).
-/

namespace ChronologLedger

open CRL (Program)

structure Genesis where
  logId : Digest32
  domainId : String
  programs : List Program := []
  resources : List ResourceDescriptor := []
  accounts : List Withdrawal := []
  objects : List VersionedObject := []

def LedgerState.definition? (s : LedgerState) (r : ResourceId) : Option ResourceDescriptor :=
  s.definitions.find? (·.resourceId = r)

def startProgram (s : LedgerState) (p : Program) : Result LedgerState := do
  let ref ← recode "predicate:invalid_program" p.ref
  .ok { s with programs := put s.programs ref p }

def startResource (s : LedgerState) (d : ResourceDescriptor) : Result LedgerState := do
  checkDescriptor d
  require (∀ x ∈ s.definitions, x.resourceId ≠ d.resourceId) "resource:already_defined"
  require (∀ r ∈ d.policyPredicateRef, (s.programs.lookup r).isSome = true) "predicate:unknown_program"
  .ok { s with definitions := d :: s.definitions, supply := { resourceId := d.resourceId } :: s.supply }

/-- Count an entry the ledger starts with as minted; `mint` is the transaction its units came from. -/
def startEntry (mint : Digest32) (s : LedgerState) (e : ResourceEntry) : Result LedgerState := do
  let x := s.supplyRecord e.resourceId
  let n := x.circulating + e.quantity
  require (n < 2^256) "conservation:u256_overflow"
  require (∀ d ∈ s.definition? e.resourceId, ∀ m ∈ d.maxSupply, n ≤ m.val) "conservation:cap_exceeded"
  require (e.unitIds.Nodup ∧ ∀ u ∈ e.unitIds, (e.resourceId, u) ∉ s.units.map Prod.fst) "conservation:unit_already_minted"
  .ok { s with
    supply := putSupply s.supply { x with resourceId := e.resourceId, totalMinted := n, circulating := n }
    units := e.unitIds.map (fun u => ((e.resourceId, u), mint)) ++ s.units }

def startAccount (s : LedgerState) (w : Withdrawal) : Result LedgerState := do
  require (look s.accounts w.account = none) "account:malformed"
  checkEntries s.definition? [w.entry]
  let t ← startEntry ByteArray.empty s w.entry
  .ok { t with accounts := (w.account, w.amount) :: t.accounts }

/-- The row of a capability the ledger starts with: a root its grantor or issuer may revoke. -/
def startGrant (s : LedgerState) (o : VersionedObject) : Result Grants :=
  match o.capability with
  | none => .ok s.grants
  | some c => do
    checkCapabilityShape c
    require (c.lineage = []) "object:invalid_genesis"
    let revoker ← rootRevoker s.definition? c.spec
    .ok (put s.grants o.ref.objectId (issued c (some revoker)))

def startObject (s : LedgerState) (o : VersionedObject) : Result LedgerState := do
  require (o.domainId = s.domainId ∧ s.object? o.ref.objectId = none ∧ o.ref.version = 0 ∧
    (∀ dom ∈ (match o.ownership with | .sharedByPredicate d _ _ => some d | _ => none), dom = s.domainId) ∧
    (o.capability.isSome = true → o.resources = []) ∧ o.resources.length ≤ maxObjectResources) "object:invalid_genesis"
  require (∀ r ∈ o.ownership.program, (s.programs.lookup r).isSome = true) "predicate:unknown_program"
  let _ ← decodeLedgerCbor o.datum
  require (o.datum.size ≤ maxDatumBytes) "codec:byte_limit"
  let bytes ← encodeLedgerCbor o.encode
  let _ ← decodeAs Read.versionedObject bytes
  let grants ← startGrant s o
  checkEntries s.definition? o.resources
  let t ← steps (startEntry o.createdTxId) s o.resources
  .ok { t with objects := o :: t.objects, grants }

def genesisState (g : Genesis) : Result LedgerState := do
  let s ← steps startProgram { logId := g.logId, domainId := g.domainId } g.programs
  let s ← steps startResource s g.resources
  let s ← steps startAccount s g.accounts
  steps startObject s g.objects

/-! ## It satisfies the invariants -/

/-- Nothing burned yet, so what circulates is what was minted. -/
def Unburned (s : LedgerState) : Prop :=
  ∀ r, (s.supplyRecord r).totalBurned = 0 ∧ (s.supplyRecord r).totalMinted = (s.supplyRecord r).circulating

private structure Starts (s : LedgerState) : Prop where
  good : Good s
  rooted : Rooted s
  bounded : Bounded s
  unburned : Unburned s

/-- What entering a list of entries does. -/
private structure Entered (s t : LedgerState) (es : List ResourceEntry) : Prop where
  objects : t.objects = s.objects
  accounts : t.accounts = s.accounts
  consumed : t.consumed = s.consumed
  grants : t.grants = s.grants
  definitions : t.definitions = s.definitions
  units : (t.units.map Prod.fst).Perm (unitKeys es ++ s.units.map Prod.fst)
  once : (s.units.map Prod.fst).Nodup → (t.units.map Prod.fst).Nodup
  supply : Unburned s → Unburned t ∧ ∀ r, (t.supplyRecord r).circulating = (s.supplyRecord r).circulating + quantityOf r es
  named : ∀ r, (supplyOf t.supply r).isSome = true → (supplyOf s.supply r).isSome = true ∨ ∃ e ∈ es, e.resourceId = r

private theorem entered_one {mint : Digest32} {s t : LedgerState} {e : ResourceEntry} (h : startEntry mint s e = .ok t) :
    Entered s t [e] := by
  simp only [startEntry, bind_ok, require_ok, Except.ok.injEq] at h
  obtain ⟨_, _, _, _, _, ⟨nodup, fresh⟩, rfl⟩ := h
  have record : ∀ r, supplyOf (putSupply s.supply { s.supplyRecord e.resourceId with
      resourceId := e.resourceId, totalMinted := (s.supplyRecord e.resourceId).circulating + e.quantity,
      circulating := (s.supplyRecord e.resourceId).circulating + e.quantity }) r = _ := fun r => supplyOf_put _ _ r
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun once => ?_, fun un => ?_, fun r hr => ?_⟩
  · simp [unitKeys, List.map_map, Function.comp_def]
  · simp only [List.map_append, List.map_map]
    refine List.nodup_append.mpr ⟨?_, once, ?_⟩
    · exact List.Pairwise.map _ (fun x y ne eq => ne (Prod.mk.inj eq).2) nodup
    · intro x hx y hy eq
      subst eq
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      exact fresh u hu hy
  · refine ⟨fun r => ?_, fun r => ?_⟩ <;> simp only [LedgerState.supplyRecord] at record ⊢ <;> rw [record] <;>
      by_cases same : e.resourceId = r
    · subst same; rw [ite_eq_left rfl]; exact ⟨(un _).1, rfl⟩
    · rw [ite_eq_right same]; exact un r
    · subst same; simp [quantityOf]
    · simp [same, quantityOf]
  · dsimp only at hr
    rw [record] at hr
    split at hr
    · exact .inr ⟨e, by simp, by assumption⟩
    · exact .inl hr

private theorem entered_all {mint : Digest32} : ∀ {es : List ResourceEntry} {s t : LedgerState},
    steps (startEntry mint) s es = .ok t → Entered s t es
  | [], s, t, h => by
    simp only [steps, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [unitKeys], id, fun un => ⟨un, by simp [quantityOf]⟩, fun _ => .inl⟩
  | e :: es, s, t, h => by
    simp only [steps, bind_ok] at h
    obtain ⟨m, hm, rest⟩ := h
    have one := entered_one hm
    have more := entered_all rest
    refine ⟨more.objects.trans one.objects, more.accounts.trans one.accounts, more.consumed.trans one.consumed,
      more.grants.trans one.grants, more.definitions.trans one.definitions, ?_, fun once => more.once (one.once once), fun un => ?_, fun r hr => ?_⟩
    · refine more.units.trans ((one.units.append_left _).trans ?_)
      have : unitKeys (e :: es) = unitKeys [e] ++ unitKeys es := by simp [unitKeys]
      rw [this, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    · obtain ⟨un1, c1⟩ := one.supply un
      obtain ⟨un2, c2⟩ := more.supply un1
      refine ⟨un2, fun r => ?_⟩
      rw [c2, c1, show quantityOf r (e :: es) = quantityOf r [e] + quantityOf r es from quantityOf_append r [e] es, Nat.add_assoc]
    · rcases more.named r hr with h | ⟨x, hx, e'⟩
      · rcases one.named r h with h | ⟨x, hx, e'⟩
        · exact .inl h
        · exact .inr ⟨x, by simp_all, e'⟩
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, e'⟩

private theorem entries_defined {defs : Definitions} {es : List ResourceEntry} (h : checkEntries defs es = .ok ()) :
    ∀ e ∈ es, (defs e.resourceId).isSome = true := by
  intro e he
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have lt := (List.getElem?_eq_some_iff.mp hi).1
  have := each_ok.mp h ((none :: es.map some)[i]'(by simp; omega), e) (List.mem_of_getElem? (i := i)
    (List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem _, hi⟩))
  simp only [checkEntry, bind_ok] at this
  obtain ⟨_, _, _, _, this⟩ := this
  cases hd : defs e.resourceId with
  | none => simp [hd] at this
  | some d => rfl

private theorem unitKeys_of (r : ResourceId) (es : List ResourceEntry) :
    (unitKeys es).filter (·.1 = r) = (unitsOf r es).map (r, ·) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [unitKeys, unitsOf, List.flatMap_cons, List.filter_append, List.map_append] at ih ⊢
    rw [ih]
    congr 1
    by_cases h : e.resourceId = r
    · subst h
      rw [ite_eq_left rfl]
      exact List.filter_eq_self.mpr fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; simp
    · rw [ite_eq_right h]
      exact List.filter_eq_nil_iff.mpr fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; simpa using h

/-- Entering what a new object or account holds, and then holding it, keeps the invariant. -/
private theorem holds_more {s t z : LedgerState} {es : List ResourceEntry} (start : Starts s) (entered : Entered s t es)
    (defined : ∀ e ∈ es, (s.definition? e.resourceId).isSome = true)
    (supply : z.supply = t.supply) (units : z.units = t.units) (definitions : z.definitions = t.definitions)
    (holds : z.held.Perm (es ++ s.held)) (ids : (z.objects.map (·.ref.objectId)).Nodup)
    (entries : ∀ o ∈ z.objects, (o.resources.map (·.resourceId)).Nodup) (tidy : Tidy z.accounts) : Good z ∧ Unburned z := by
  have good := start.good
  obtain ⟨un, circ⟩ := entered.supply start.unburned
  have record : ∀ r, z.supplyRecord r = t.supplyRecord r := fun r => by simp only [LedgerState.supplyRecord, supply]
  have once := entered.once good.once
  have all := entered.units.nodup_iff.mp once
  obtain ⟨newKeys, _, apart⟩ := List.nodup_append.mp all
  have heldUnits : ∀ r, (unitsOf r z.held).Perm (unitsOf r es ++ unitsOf r s.held) := fun r =>
    unitsOf_append r es s.held ▸ unitsOf_perm r holds
  refine ⟨⟨ids, entries, tidy, fun r => (heldUnits r).nodup_iff.mpr (List.nodup_append.mpr ⟨?_, good.units r, ?_⟩), fun r u hu => ?_,
    units ▸ once, fun r => ?_, fun r hr => ?_⟩, fun r => record r ▸ un r⟩
  · have := newKeys.sublist (List.filter_sublist (p := fun k : ResourceId × Digest32 => decide (k.1 = r)))
    rw [unitKeys_of] at this
    exact List.Pairwise.of_map _ (fun _ _ ne eq => ne (congrArg _ eq)) this
  · intro x hx y hy eq
    subst eq
    exact apart _ (mem_unitKeys.mpr hx) _ (good.recorded r x hy) rfl
  · rw [units]
    refine entered.units.mem_iff.mpr (List.mem_append.mpr ?_)
    rcases List.mem_append.mp ((heldUnits r).mem_iff.mp hu) with new | old
    · exact .inl (mem_unitKeys.mpr new)
    · exact .inr (good.recorded r u old)
  · have total : quantityOf r z.held = quantityOf r es + quantityOf r s.held := by
      rw [quantityOf_eq, quantityOf_eq, quantityOf_eq, amountOf_perm r holds, amountOf_append, (heldUnits r).length_eq, List.length_append]
      omega
    have old := (good.supply r).2
    obtain ⟨b, m⟩ := un r
    rw [record, total, circ, b, m, circ]
    omega
  · rw [supply] at hr
    rw [definitions, entered.definitions]
    rcases entered.named r hr with h | ⟨e, he, rfl⟩
    · exact good.defined r h
    · obtain ⟨d, hd, e⟩ := List.find?_isSome.mp (defined e he)
      exact ⟨d, hd, by simpa using e⟩

private theorem startProgram_ok {s t : LedgerState} {p : Program} (start : Starts s) (h : startProgram s p = .ok t) : Starts t := by
  simp only [startProgram, bind_ok, Except.ok.injEq] at h
  obtain ⟨_, _, rfl⟩ := h
  exact ⟨⟨start.good.ids, start.good.entries, start.good.accounts, start.good.units, start.good.recorded, start.good.once,
    start.good.supply, start.good.defined⟩, ⟨start.rooted.rows, start.rooted.aged⟩, start.bounded, start.unburned⟩

private theorem startResource_ok {s t : LedgerState} {d : ResourceDescriptor} (start : Starts s) (h : startResource s d = .ok t) :
    Starts t := by
  simp only [startResource, bind_ok, require_ok, Except.ok.injEq] at h
  obtain ⟨_, _, _, new, _, _, rfl⟩ := h
  have good := start.good
  have unknown : supplyOf s.supply d.resourceId = none := by
    cases hs : supplyOf s.supply d.resourceId with
    | none => rfl
    | some x =>
      obtain ⟨y, hy, e⟩ := good.defined d.resourceId (by simp [hs])
      exact absurd e (new y hy)
  have same : ∀ r, LedgerState.supplyRecord { s with definitions := d :: s.definitions, supply := { resourceId := d.resourceId } :: s.supply } r =
      s.supplyRecord r := by
    intro r
    by_cases h : d.resourceId = r
    · subst h; simp only [LedgerState.supplyRecord, unknown]; simp [supplyOf]
    · simp [LedgerState.supplyRecord, supplyOf, h]
  refine ⟨⟨good.ids, good.entries, good.accounts, good.units, good.recorded, good.once, fun r => ?_, fun r hr => ?_⟩,
    ⟨start.rooted.rows, start.rooted.aged⟩, start.bounded, fun r => same r ▸ start.unburned r⟩
  · rw [same r]; exact good.supply r
  · by_cases h : d.resourceId = r
    · exact ⟨d, List.mem_cons_self, h⟩
    · obtain ⟨x, hx, e⟩ := good.defined r (by simpa [supplyOf, h] using hr)
      exact ⟨x, List.mem_cons_of_mem _ hx, e⟩

private theorem startAccount_ok {s t : LedgerState} {w : Withdrawal} (start : Starts s) (h : startAccount s w = .ok t) : Starts t := by
  simp only [startAccount, bind_ok, require_ok, Except.ok.injEq] at h
  obtain ⟨_, free, _, checked, m, hm, rfl⟩ := h
  have entered := entered_one hm
  have positive : 0 < w.amount.val := by
    have := each_ok.mp checked (none, w.entry) (by simp)
    simp only [checkEntry, bind_ok] at this
    obtain ⟨_, _, _, _, this⟩ := this
    split at this
    · cases this
    · simp only [Withdrawal.entry, bind_ok, require_ok] at this
      exact this.choose_spec.2
  have tidy : Tidy ((w.account, w.amount) :: m.accounts) := by
    rw [entered.accounts]
    refine ⟨?_, fun x hx => ?_⟩
    · refine List.nodup_cons.mpr ⟨fun mem => ?_, start.good.accounts.1⟩
      obtain ⟨x, hx, e⟩ := List.mem_map.mp mem
      simp only [look, Option.map_eq_none_iff, List.find?_eq_none] at free
      exact free x hx (by simpa using e)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact positive
      · exact start.good.accounts.2 x hx
  obtain ⟨good, un⟩ := holds_more (z := { m with accounts := (w.account, w.amount) :: m.accounts }) start entered
    (entries_defined checked) rfl rfl rfl (by
      simp only [LedgerState.held, entered.objects, entered.accounts, accountEntries, List.map_cons]
      exact List.perm_middle) (by rw [show LedgerState.objects _ = s.objects from entered.objects]; exact start.good.ids)
    (by rw [show LedgerState.objects _ = s.objects from entered.objects]; exact start.good.entries) tidy
  refine ⟨good, ⟨fun id hid => ?_, fun o ho past => ?_⟩, fun id r hr => ?_, un⟩
  · have := start.rooted.rows id (by simpa only [entered.grants] using hid)
    simpa only [Taken, LedgerState.object?, LedgerState.isConsumed, entered.objects, entered.consumed] using this
  · have := start.rooted.aged o (by simpa only [entered.objects] using ho) past
    simpa only [LedgerState.isConsumed, entered.consumed] using this
  · exact start.bounded id r (by simpa only [entered.grants] using hr)

private theorem startGrant_ok {s : LedgerState} {o : VersionedObject} {g : Grants} (h : startGrant s o = .ok g) :
    g = s.grants ∨ ∃ c who, g = put s.grants o.ref.objectId (issued c who) := by
  unfold startGrant at h
  split at h
  · simp only [Except.ok.injEq] at h; exact .inl h.symm
  · simp only [bind_ok, Except.ok.injEq] at h
    obtain ⟨_, _, _, _, who, _, rfl⟩ := h
    exact .inr ⟨_, _, rfl⟩

private theorem startObject_ok {s t : LedgerState} {o : VersionedObject} (start : Starts s) (h : startObject s o = .ok t) : Starts t := by
  simp only [startObject, bind_ok, require_ok, Except.ok.injEq] at h
  obtain ⟨_, ⟨_, free, zero, _⟩, _, _, _, _, _, _, _, _, _, _, grants, hg, _, checked, m, hm, rfl⟩ := h
  have entered := entered_all hm
  have ids : ((o :: s.objects).map (·.ref.objectId)).Nodup := by
    refine List.nodup_cons.mpr ⟨fun mem => ?_, start.good.ids⟩
    obtain ⟨x, hx, e⟩ := List.mem_map.mp mem
    simp only [LedgerState.object?, List.find?_eq_none] at free
    exact free x hx (by simpa using e)
  have entries : ∀ x ∈ o :: s.objects, (x.resources.map (·.resourceId)).Nodup := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact checkEntries_nodup checked
    · exact start.good.entries x hx
  obtain ⟨good, un⟩ := holds_more (z := { m with objects := o :: m.objects, grants }) start entered (entries_defined checked) rfl rfl rfl
    (by simp [LedgerState.held, entered.objects, entered.accounts]) (by simpa only [entered.objects] using ids)
    (by simpa only [entered.objects] using entries) (by simpa only [entered.accounts] using start.good.accounts)
  have rows : ∀ id r, look grants id = some r → look s.grants id = some r ∨ (id = o.ref.objectId ∧ ∃ c who, r = issued c who) := by
    intro id r hr
    rcases startGrant_ok hg with rfl | ⟨c, who, rfl⟩
    · exact .inl hr
    · rw [look_put] at hr
      split at hr
      · rename_i e; cases hr; exact .inr ⟨e.symm, c, who, rfl⟩
      · exact .inl hr
  refine ⟨good, ⟨fun id hid => ?_, fun x hx past => ?_⟩, fun id r hr => ?_, un⟩
  · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hid
    rcases rows id r hr with old | ⟨rfl, _⟩
    · rcases start.rooted.rows id (by simp [old]) with live | gone
      · left
        simp only [LedgerState.object?, List.find?_isSome, entered.objects] at live ⊢
        obtain ⟨x, hx, e⟩ := live
        exact ⟨x, List.mem_cons_of_mem _ hx, e⟩
      · right
        simpa only [LedgerState.isConsumed, entered.consumed] using gone
    · left
      simp [LedgerState.object?]
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact absurd zero past
    · have := start.rooted.aged x (by simpa only [entered.objects] using hx) past
      simpa only [LedgerState.isConsumed, entered.consumed] using this
  · rcases rows id r hr with old | ⟨_, _, _, rfl⟩
    · exact start.bounded id r old
    · exact ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩

/-- **Every genesis `genesisState` accepts satisfies every hypothesis** of the theorems over runs:
    whatever programs, definitions, balances, objects and capabilities the ledger starts with. -/
theorem genesis_sound {g : Genesis} {s : LedgerState} (h : genesisState g = .ok s) : Good s ∧ Rooted s ∧ Bounded s := by
  simp only [genesisState, bind_ok] at h
  obtain ⟨s1, h1, s2, h2, s3, h3, h4⟩ := h
  obtain ⟨good, rooted, bounded⟩ := empty_sound g.logId g.domainId
  have start : Starts { logId := g.logId, domainId := g.domainId } :=
    ⟨good, rooted, bounded, fun r => by simp [LedgerState.supplyRecord, supplyOf]⟩
  have k1 := steps_invariant Starts (fun _ _ _ _ p e => startProgram_ok p e) start h1
  have k2 := steps_invariant Starts (fun _ _ _ _ p e => startResource_ok p e) k1 h2
  have k3 := steps_invariant Starts (fun _ _ _ _ p e => startAccount_ok p e) k2 h3
  have k4 := steps_invariant Starts (fun _ _ _ _ p e => startObject_ok p e) k3 h4
  exact ⟨k4.good, k4.rooted, k4.bounded⟩

end ChronologLedger

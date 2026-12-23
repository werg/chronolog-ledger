import ChronologLedger.Kernel
import ChronologLedger.Accounting

/-!
# What every accepted transition keeps, and what a history of them keeps

For any programs and any signature verifier. `Good` is the ledger's invariant: one live object per id, one row for each account and
each laid row, nothing in them but of assets that are defined and units that were made, no unit twice, and supply records that say
what lies there. Every accepted transition keeps it (`good_next`), so it holds after any run of them.

The one hypothesis is `NoCollision`: that SHA-256 gives different ids to the different things that one transition makes and the
ledger has.
-/

namespace ChronologLedger

open Rows (takenFrom sum_zero)

/-! ## The stages of an accepted transition -/

structure Stages (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) (a : Accepted) : Prop where
  syntaxOk : syntaxStage c s tx = .ok a.prepared
  authenticOk : authenticate c tx a.prepared.id = .ok a.statements
  readOk : readStage c s tx.body a.prepared.outputs = .ok a.authorized
  settleOk : settleStage c s tx.body a.authorized = .ok a.settled
  askedOk : ∃ required, requiredPredicates s.grants tx.body a.authorized.loaded a.authorized.takes (knownTo s tx.body a.authorized.published) = .ok required ∧
    (tx.body.once.at_ ∈ tx.body.requiredSigners ∨ required.any (answersFor s.grants tx.body a.authorized.loaded a.authorized.takes) = true) ∧
    runPredicates (checkedView c s tx.body a.prepared a.statements a.authorized) (knownTo s tx.body a.authorized.published) a.prepared.uses required = (a.steps, .ok a.effects)
  foundOk : checkFindings c s a.statements = .ok ()
  fuelIs : a.fuel = c.count tx.body + a.steps
  nextIs : a.next = commit c s tx.body a.prepared a.authorized a.settled a.effects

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
  split at h
  · contradiction
  split at h
  · contradiction
  · rename_i asked no _ _ _ ran _ _ _
    cases h
    exact ⟨by assumption, by assumption, by assumption, by assumption, ⟨_, by assumption, Classical.not_not.mp (by assumption), by assumption⟩, by assumption, rfl, rfl⟩

/-- A refused transition leaves the state as it was. -/
theorem refused_unchanged (c : BatchContext) (s : LedgerState) (tx : TransitionIntent)
    (h : ∀ a, transition c s tx ≠ .accepted a) : (transition c s tx).state s = s := by
  cases ht : transition c s tx with
  | accepted a => exact absurd ht (h a)
  | rejected => rfl

/-! ## What the stages read -/

structure Formed (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) (p : Prepared) : Prop where
  home : tx.body.logId = s.logId ∧ tx.body.domainId = s.domainId
  formed : wellFormed tx
  shapes : checkRowShapes tx.body = .ok ()
  made : materialize tx.body p.id = .ok p.outputs
  named : txId tx.body = .ok p.id
  first : ¬s.done tx.body.once
  /-- What has a time is tried before it, and not much before. -/
  inTime : ∀ n, tx.body.once.until_ = some n → c.effectiveTimeMs ≤ n * 60000 ∧ n ≤ c.effectiveTimeMs / 60000 + oncePeriod
theorem syntax_ok {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {p : Prepared}
    (h : syntaxStage c s tx = .ok p) : Formed c s tx p := by
  simp only [syntaxStage, bind_ok, require_ok, recode_ok] at h
  obtain ⟨_, _, _, _, id, named, _, home, _, window, _, tried, _, _, _, formed, _, shapes, _, _, outputs, made, _, _, _, _, _, first, h⟩ := h
  simp only [Except.ok.injEq] at h
  subst h
  refine ⟨home, formed, shapes, made, named, first, fun n hn => ?_⟩
  simp only [checkOnce, hn, bind_ok, require_ok] at tried
  obtain ⟨_, ⟨t, ht, le⟩, far⟩ := tried
  exact ⟨Nat.le_trans (window.2 t ht) le, far⟩

theorem input_mem {s : LedgerState} {x : Input} {o : VersionedObject} (h : readInput s x = .ok o) :
    o ∈ s.objects ∧ o.held = x.toHeldRef ∧ ¬s.isConsumed x.toHeldRef := by
  simp only [readInput, bind_ok, require_ok] at h
  obtain ⟨_, fresh, h⟩ := h
  unfold readLive at h
  split at h
  · rename_i found
    split at h
    · simp only [Except.ok.injEq] at h
      subst h
      exact ⟨List.mem_of_find?_eq_some found, by assumption, fresh⟩
    · simp at h
  · simp at h

structure Reads (s : LedgerState) (b : IntentBody) (made : List VersionedObject) (a : Authorized) : Prop where
  inputs : collect (readInput s) b.consumedInputs = .ok a.loaded.inputs
  spendable : ∀ o ∈ a.loaded.inputs, o.ownership ≠ .nobody
  outputs : a.loaded.outputs = made
  defined : ∀ d ∈ b.definitions, checkDescriptor d = .ok () ∧ d.issuerPrincipalId ∈ b.requiredSigners ∧ ∀ x ∈ s.definitions, x.resourceId ≠ d.resourceId
  guards : ∀ o ∈ b.proposedOutputs, ∀ r ∈ o.ownership.program?, ((knownTo s b a.published).program r).isSome = true
  takes : a.takes = b.gos made
  rows : loadRows (s.ledgered (knownTo s b a.published)) b s.accounts s.laid (b.gos made) = .ok a.rows

theorem read_ok {c : BatchContext} {s : LedgerState} {b : IntentBody} {outputs : List VersionedObject} {a : Authorized}
    (h : readStage c s b outputs = .ok a) : Reads s b outputs a := by
  simp only [readStage, bind_ok, require_ok, each_ok] at h
  obtain ⟨inputs, hin, refs, _, _, _, _, spendable, _, created, published, _, _, defs, _, guards, rows, hrows, _, _, _, _, h⟩ := h
  simp only [Except.ok.injEq] at h
  subst h
  refine ⟨hin, spendable, rfl, fun d hd => ?_, fun o ho => ?_, rfl, hrows⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
    have := defs (d, i) (List.mk_mem_zipIdx_iff_getElem?.mpr hi)
    simp only [checkDefinition, bind_ok, require_ok] at this
    obtain ⟨_, _, _, checked, _, signed, _, new, _⟩ := this
    exact ⟨checked, signed, new.1⟩
  · have := guards o ho
    simpa only [checkOutputGuard, require_ok] using this

/-! ## Marks -/

/-- A mark is there for good once it was left, unless it is one that may go some time. -/
theorem marked_mark (s : LedgerState) (x : Topic × Mark × Marked) (t : Topic) {m : Mark} (kept : m.half = none) :
    (s.mark x).marked t m = if x.1 = t ∧ x.2.1 = m then some x.2.2 else s.marked t m := by
  obtain ⟨t', m', b⟩ := x
  simp only [LedgerState.marked, kept, LedgerState.mark]
  cases h : m'.half with
  | none => simp only [look_put, Prod.mk.injEq]
  | some y =>
    simp only
    rw [ite_eq_right]
    rintro ⟨_, rfl⟩
    rw [h] at kept; cases kept

theorem marked_marks (t : Topic) {m : Mark} (kept : m.half = none) : ∀ (xs : List (Topic × Mark × Marked)) (s : LedgerState),
    ((xs.foldl LedgerState.mark s).marked t m).isSome = true ↔ (∃ b, (t, m, b) ∈ xs) ∨ (s.marked t m).isSome = true
  | [], s => by simp
  | x :: xs, s => by
    rw [List.foldl_cons, marked_marks t kept xs, marked_mark s x t kept]
    obtain ⟨t', m', b⟩ := x
    by_cases h : t' = t ∧ m' = m
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [ite_eq_right h]
      constructor
      · rintro (⟨b, hb⟩ | old)
        · exact .inl ⟨b, List.mem_cons_of_mem _ hb⟩
        · exact .inr old
      · rintro (⟨b', hb⟩ | old)
        · rcases List.mem_cons.mp hb with e | hb
          · cases e; exact absurd ⟨rfl, rfl⟩ h
          · exact .inl ⟨b', hb⟩
        · exact .inr old

theorem marked_next {c : BatchContext} {s : LedgerState} {b : IntentBody} {p : Prepared} {a : Authorized} {x : Settled} {es : List (Topic × EffectIntent)}
    (t : Topic) {m : Mark} (kept : m.half = none) :
    ((commit c s b p a x es).marked t m).isSome = true ↔ (∃ y, (t, m, y) ∈ marksOf s b p.id a) ∨ (s.marked t m).isSome = true := by
  rw [← marked_marks t kept (marksOf s b p.id a) s]
  simp only [LedgerState.marked, kept, commit]

/-! ## What there can be -/

/-- What this ledger can have some of: an asset defined here that is counted, or a unit that was made of a collection defined here. -/
def LedgerState.known (s : LedgerState) (y : SupplyOf) : Prop :=
  (∃ d ∈ s.definitions, d.resourceId = y.resourceId ∧ d.fungible = y.unit.isNone) ∧ ∀ u ∈ y.unit, (s.marked (.supply y.resourceId) (.unit u)).isSome = true

theorem what_wide {ds : List ResourceDescriptor} {y : SupplyOf} (h : ∃ d ∈ ds, d.resourceId = y.resourceId ∧ d.fungible = y.unit.isNone) : assetOf y.what < 2 ^ 256 := by
  have small : ∀ b : ByteArray, b.size ≤ 32 → fromBigEndian b < 2 ^ 256 := fun b h =>
    Nat.lt_of_lt_of_le (fromBigEndian_lt rfl) (Nat.pow_le_pow_right (by omega) h : 256 ^ b.size ≤ 256 ^ 32)
  obtain ⟨d, _, e, _⟩ := h
  unfold SupplyOf.what
  split
  · refine small _ ?_
    rw [← e, ResourceDescriptor.resourceId]
    simp only [prefixedCbor]
    cases encodeLedgerCbor d.encode <;> simp [Except.map, prefixedHash, sha256_size]
  · exact small _ (Nat.le_of_eq (sha256_size _))

/-- What lies there of some assets, in accounts and in rows. -/
def LedgerState.held (s : LedgerState) (P : Rows.Asset → Bool) : Nat := inAccounts s.accounts P + inRows s.laid P

/-- An asset's supply record; one never written says nothing was ever made. -/
def LedgerState.supplyRecord (s : LedgerState) (r : ResourceId) : SupplyRecord := (supplyOf s.supply r).getD { resourceId := r }

open Classical in
/-- What counts for an asset: itself, or every unit of it. -/
noncomputable def LedgerState.partOf (s : LedgerState) (r : ResourceId) : Rows.Asset → Bool := fun x => decide (∃ y, s.known y ∧ y.resourceId = r ∧ assetOf y.what = x)
theorem partOf_is {s : LedgerState} {r x} : s.partOf r x = true ↔ ∃ y, s.known y ∧ y.resourceId = r ∧ assetOf y.what = x := by simp [LedgerState.partOf]
def only (x : Rows.Asset) : Rows.Asset → Bool := fun y => y = x

/-- **The ledger's invariant.** -/
structure Good (s : LedgerState) : Prop where
  /-- One live object per id. -/
  ids : (s.objects.map (·.ref.objectId)).Nodup
  /-- One row for each account that holds something, and no other. -/
  accounts : Tidy s.accounts
  laid : (s.laid.map Prod.fst).Nodup ∧ ∀ x ∈ s.laid, 0 < x.2.n
  /-- Nothing lies there but of what there can be. -/
  lies : (∀ x ∈ s.accounts, ∃ y, s.known y ∧ assetOf y.what = assetOf x.1.2) ∧ ∀ x ∈ s.laid, ∃ y, s.known y ∧ assetOf y.what = x.2.what
  /-- Of a unit there is never more than one. -/
  units : ∀ y, s.known y → y.unit.isSome → s.held (only (assetOf y.what)) ≤ 1
  /-- What circulates is what was made and not destroyed, and is what lies in accounts and rows. -/
  supply : ∀ r, (s.supplyRecord r).totalBurned + (s.supplyRecord r).circulating = (s.supplyRecord r).totalMinted ∧
    (s.supplyRecord r).circulating < maxCirculating ∧ (s.supplyRecord r).circulating = s.held (s.partOf r)

theorem held_congr {s : LedgerState} (lies : (∀ x ∈ s.accounts, ∃ y, s.known y ∧ assetOf y.what = assetOf x.1.2) ∧ ∀ x ∈ s.laid, ∃ y, s.known y ∧ assetOf y.what = x.2.what)
    {P Q : Rows.Asset → Bool} (same : ∀ y, s.known y → P (assetOf y.what) = Q (assetOf y.what)) : s.held P = s.held Q := by
  unfold LedgerState.held inAccounts inRows
  congr 1
  · refine sum_congr fun x hx => ?_
    obtain ⟨y, hy, e⟩ := lies.1 x hx
    rw [← e, same y hy]
  · refine sum_congr fun x hx => ?_
    obtain ⟨y, hy, e⟩ := lies.2 x hx
    rw [← e, same y hy]
theorem held_none {s : LedgerState} (lies : (∀ x ∈ s.accounts, ∃ y, s.known y ∧ assetOf y.what = assetOf x.1.2) ∧ ∀ x ∈ s.laid, ∃ y, s.known y ∧ assetOf y.what = x.2.what)
    {P : Rows.Asset → Bool} (no : ∀ y, s.known y → P (assetOf y.what) = false) : s.held P = 0 := by
  rw [held_congr lies (Q := fun _ => false) no]
  simp only [LedgerState.held, inAccounts, inRows]
  rw [sum_zero fun _ _ => by simp, sum_zero fun _ _ => by simp]

/-! ## What one transition does -/

/-- The ids this transition derives for its fresh outputs differ. -/
def NoFreshCollision (b : IntentBody) (id : Digest32) : Prop :=
  ∀ i j, i < b.proposedOutputs.length → j < b.proposedOutputs.length → freshObjectId id i = freshObjectId id j → i = j

/-- What an output reference is: a fresh id at version 0, or an input's id at its next version. -/
theorem outputRef_ok {b : IntentBody} {id : Digest32} {p : ProposedObject} {j : Nat} {r : ObjectRef}
    (h : outputRef b id (p, j) = .ok r) :
    ((∀ i, p.identity ≠ .successor i) ∧ r = ⟨freshObjectId id j, 0⟩) ∨
    ∃ i q, p.identity = .successor i ∧ b.consumedInputs[i]? = some q ∧ r = ⟨q.objectId, q.version + 1⟩ ∧
      ∀ o ∈ b.proposedOutputs.take j, o.identity ≠ .successor i := by
  unfold outputRef at h
  split at h
  · rename_i hp
    simp only [Except.ok.injEq] at h
    exact .inl ⟨fun i e => (by rw [e] at hp; cases hp), h.symm⟩
  · rename_i i hi
    split at h
    · simp at h
    · rename_i q hq
      simp only [bind_ok, require_ok, Except.ok.injEq] at h
      obtain ⟨_, first, _, _, rfl⟩ := h
      exact .inr ⟨i, q, hi, hq, rfl, first⟩

/-- That different things have different names. Each is a hash of what makes the thing the one it is, so two with one name are a
    collision of SHA-256. -/
structure NoCollision (s : LedgerState) (tx : TransitionIntent) (a : Accepted) : Prop where
  /-- The objects it makes, among themselves and beside those there are. -/
  objects : NoFreshCollision tx.body a.prepared.id ∧ ∀ i < tx.body.proposedOutputs.length, s.object? (freshObjectId a.prepared.id i) = none
  /-- And beside those that ever carried a capability, whoever gave it. -/
  grants : ∀ i < tx.body.proposedOutputs.length, ∀ giver, look s.grants (giver, freshObjectId a.prepared.id i) = none
  /-- The rows it lays, in the same way. -/
  rows : ((List.range tx.body.takes.length).map (rowId a.prepared.id)).Nodup ∧ ∀ i < tx.body.takes.length, rowId a.prepared.id i ∉ s.laid.map Prod.fst
  /-- Assets and units: all that there can be here, and what the transition makes or destroys. -/
  assets : ∀ x y, (a.next.known x ∨ x ∈ tx.body.supplies) → (a.next.known y ∨ y ∈ tx.body.supplies) → assetOf x.what = assetOf y.what → x = y

/-- What stages 1, 3 and 4 let through, as far as it is about rows. -/
structure Deals (s : LedgerState) (tx : TransitionIntent) (a : Accepted) (l : Ledgered) (ts : List Go) (day : Nat) : Prop where
  shapes : checkRowShapes tx.body = .ok ()
  takes : ts = tx.body.gos a.prepared.outputs
  ledgered : l = s.ledgered (knownTo s tx.body a.authorized.published)
  loads : loadRows l tx.body s.accounts s.laid ts = .ok a.authorized.rows
  dealt : ∃ ms, day = ms / 86400000 ∧ deal ms tx.body a.authorized.rows ts = .ok a.settled.after
  supplies : settleSupplies l tx.body ts = .ok a.settled.supply
  accounts : a.next.accounts = settleAccounts s.accounts tx.body a.authorized.rows ts
  laid : a.next.laid = settleRows s.laid tx.body a.prepared.id a.settled.after
  definitions : a.next.definitions = tx.body.definitions ++ s.definitions
  written : a.next.supply = a.settled.supply ++ s.supply.filter fun r => r.resourceId ∉ a.settled.supply.map (·.resourceId)
  marks : ∀ t m, m.half = none → ((a.next.marked t m).isSome = true ↔ (∃ y, (t, m, y) ∈ marksOf s tx.body a.prepared.id a.authorized) ∨ (s.marked t m).isSome = true)
  made : a.authorized.takes = ts

theorem accepted_deals {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : transition c s tx = .accepted a) :
    Deals s tx a (s.ledgered (knownTo s tx.body a.authorized.published)) (tx.body.gos a.prepared.outputs) (c.effectiveTimeMs / 86400000) := by
  have st := accepted_stages h
  have formed := syntax_ok st.syntaxOk
  have reads := read_ok st.readOk
  have settled := st.settleOk
  simp only [settleStage, bind_ok, Except.ok.injEq, reads.takes] at settled
  obtain ⟨after, dealt, supply, supplies, grants, _, e⟩ := settled
  have e1 : a.settled.after = after := by rw [← e]
  have e2 : a.settled.supply = supply := by rw [← e]
  refine ⟨formed.shapes, rfl, rfl, reads.rows, ⟨_, rfl, e1 ▸ dealt⟩, e2 ▸ supplies, ?_, ?_, ?_, ?_, fun t m kept => ?_, reads.takes⟩
  · rw [st.nextIs]; simp only [commit, reads.takes]
  · rw [st.nextIs]; rfl
  · rw [st.nextIs]; rfl
  · rw [st.nextIs]; rfl
  · rw [st.nextIs]; exact marked_next t kept

/-- What was known stays known. -/
theorem known_next {s : LedgerState} {tx : TransitionIntent} {a : Accepted} {l ts day} (d : Deals s tx a l ts day) {y : SupplyOf} (h : s.known y) : a.next.known y := by
  obtain ⟨⟨x, hx, e⟩, marked⟩ := h
  exact ⟨⟨x, by rw [d.definitions]; exact List.mem_append_right _ hx, e⟩, fun u hu => (d.marks _ _ rfl).mpr (.inr (marked u hu))⟩

/-- A supply that a take goes to or comes from is of an asset defined here, and of the right kind. -/
theorem supply_defined {s : LedgerState} {tx : TransitionIntent} {a : Accepted} {l ts day} (d : Deals s tx a l ts day) {y : SupplyOf} {r : ResourceDescriptor}
    (h : checkSupply l.definitions y = .ok r) : ∃ x ∈ a.next.definitions, x.resourceId = y.resourceId ∧ x.fungible = y.unit.isNone := by
  rw [d.ledgered] at h
  unfold checkSupply at h
  split at h
  · cases h
  · rename_i x hx
    simp only [bind_ok, require_ok] at h
    obtain ⟨_, kind, _⟩ := h
    rw [d.definitions]
    have : (tx.body.definitions ++ s.definitions).find? (fun d => d.resourceId = y.resourceId) = some x := by
      rw [List.find?_append]; exact hx
    refine ⟨x, List.mem_of_find?_eq_some this, by simpa using List.find?_some this, ?_⟩
    cases hu : y.unit <;> cases hf : x.fungible <;> simp [hu, hf] at kind ⊢

/-- **Whatever is taken is of something there can be**: it lay there, or is made now. -/
theorem taken_known {s : LedgerState} {tx : TransitionIntent} {a : Accepted} {l ts day} (good : Good s) (d : Deals s tx a l ts day) {t : Go} (ht : t ∈ ts) :
    ∃ r, a.authorized.rows[t.row]? = some r ∧ ∃ y, a.next.known y ∧ assetOf y.what = r.what ∧ ∀ z ∈ t.mints, z = y := by
  have loads := loadRows_ok d.loads
  obtain ⟨ms, _, dealt⟩ := d.dealt
  obtain ⟨_, small⟩ := takes_ok d.shapes (d.takes ▸ loads)
  rw [← d.takes] at small
  obtain ⟨here, pos⟩ := small t ht
  have most := (dealt_is (fun t ht => (small t ht).1) dealt).2
  have at_ : t.row < tx.body.sources.length := loads.length ▸ here
  obtain ⟨r, hr, load⟩ := loads.row (List.getElem?_eq_getElem at_)
  have full : 0 < r.n := Nat.lt_of_lt_of_le pos (Nat.le_trans (taken_le t ht) (most _ r hr))
  have mints : t.mints = match tx.body.sources[t.row]? with | some (.supply y) => some y | _ => none := by
    rw [d.takes] at ht; obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht; rfl
  rw [List.getElem?_eq_getElem at_] at mints
  refine ⟨r, hr, ?_⟩
  cases hs : tx.body.sources[t.row] with
  | balance k =>
    rw [hs] at load mints
    simp only [loadRow, Except.ok.injEq] at load
    subst load
    have : ∃ x ∈ s.accounts, x.1 = k := by
      refine Classical.byContradiction fun no => ?_
      rw [balance_absent fun h => no (by obtain ⟨x, hx, e⟩ := List.mem_map.mp h; exact ⟨x, hx, e⟩)] at full
      exact absurd full (Nat.lt_irrefl 0)
    obtain ⟨x, hx, rfl⟩ := this
    obtain ⟨y, hy, e⟩ := good.lies.1 x hx
    exact ⟨y, known_next d hy, e, by simp [mints]⟩
  | row id =>
    rw [hs] at load mints
    simp only [loadRow] at load
    split at load
    · rename_i q e
      simp only [Except.ok.injEq] at load
      subst load
      obtain ⟨y, hy, e⟩ := good.lies.2 _ (lookup_mem e)
      exact ⟨y, known_next d hy, e, by simp [mints]⟩
    · cases load
  | supply y =>
    rw [hs] at load mints
    simp only at mints
    refine ⟨y, ⟨?_, fun u hu => ?_⟩, ?_, by simp [mints]⟩
    · simp only [loadRow, unmade, bind_ok] at load
      obtain ⟨x, hx, _⟩ := load
      exact supply_defined d hx
    · refine (d.marks _ _ rfl).mpr (.inl ⟨{ txId := a.prepared.id }, ?_⟩)
      simp only [marksOf, List.mem_append]
      refine .inl (.inl (.inr (List.mem_map.mpr ⟨(y.resourceId, u), ?_, rfl⟩)))
      rw [d.made]
      refine List.mem_filterMap.mpr ⟨t, ht, ?_⟩
      rw [mints]; simp [show y.unit = some u from hu]
    · obtain ⟨n, rfl⟩ := unmade_ok load; rfl

/-- **Conservation of the state.** Of any assets, what lies there after an accepted transition, with what it destroyed, is what lay
    there before with what it made. -/
theorem state_conservation {s : LedgerState} {tx : TransitionIntent} {a : Accepted} {l ts day} (good : Good s) (d : Deals s tx a l ts day) (P : Rows.Asset → Bool) :
    a.next.held P + burnedOf P ts = s.held P + mintedOf P ts := by
  obtain ⟨ms, _, dealt⟩ := d.dealt
  have wide : ∀ t ∈ tx.body.gos a.prepared.outputs, ∀ r ∈ a.authorized.rows[t.row]?, r.what < 2 ^ 256 := by
    intro t ht r hr
    obtain ⟨r', hr', y, hy, e, _⟩ := taken_known good d (d.takes ▸ ht)
    cases hr.symm.trans hr'
    rw [← e]; exact what_wide hy.1
  have := deal_books (tx := a.prepared.id) good.accounts good.laid.1 wide d.shapes (d.takes ▸ d.loads) (d.takes ▸ dealt) P
  rw [LedgerState.held, d.accounts, d.laid, d.takes]
  exact this

/-! ### Objects -/

theorem materialize_ok {b : IntentBody} {id : Digest32} {outputs : List VersionedObject} (h : materialize b id = .ok outputs) :
    collect (outputRef b id) b.proposedOutputs.zipIdx = .ok (outputs.map (·.ref)) ∧
    outputs.map (·.ownership) = b.proposedOutputs.map (·.ownership) ∧ outputs.map (·.capability) = b.proposedOutputs.map (·.capability) := by
  simp only [materialize, bind_ok] at h
  obtain ⟨refs, hrefs, h⟩ := h
  have len : refs.length = b.proposedOutputs.length := by simpa using collect_length hrefs
  have one : ∀ named p o, materializeOne named p = .ok o → o.ref = p.1 ∧ o.ownership = p.2.ownership ∧ o.capability = p.2.capability := by
    intro named p o ho
    simp only [materializeOne, bind_ok, Except.ok.injEq] at ho
    obtain ⟨_, _, rfl⟩ := ho
    exact ⟨rfl, rfl, rfl⟩
  have r1 := collect_map (·.ref) Prod.fst (fun p o e => (one _ p o e).1) h
  have r2 := collect_map (·.ownership) (·.2.ownership) (fun p o e => (one _ p o e).2.1) h
  have r3 := collect_map (·.capability) (·.2.capability) (fun p o e => (one _ p o e).2.2) h
  rw [List.map_fst_zip (by omega)] at r1
  refine ⟨r1 ▸ hrefs, r2.trans ?_, r3.trans ?_⟩
  · exact (List.map_map (f := Prod.snd) (g := ProposedObject.ownership)).symm.trans (by rw [List.map_snd_zip (by omega)])
  · exact (List.map_map (f := Prod.snd) (g := ProposedObject.capability)).symm.trans (by rw [List.map_snd_zip (by omega)])

/-- **One live object per id**, after a transition as before. -/
theorem objects_next {s : LedgerState} {b : IntentBody} {id : Digest32} {outputs inputs : List VersionedObject}
    (unique : (s.objects.map (·.ref.objectId)).Nodup) (made : materialize b id = .ok outputs) (read : collect (readInput s) b.consumedInputs = .ok inputs)
    (sorted : (b.consumedInputs.map (·.objectId)).Nodup) (hash : NoFreshCollision b id) (fresh : ∀ i < b.proposedOutputs.length, s.object? (freshObjectId id i) = none) :
    ((outputs ++ s.objects.filter fun o => o.ref.objectId ∉ b.consumedInputs.map (·.objectId)).map (·.ref.objectId)).Nodup := by
  have refs := (materialize_ok made).1
  have len : outputs.length = b.proposedOutputs.length := by simpa using collect_length refs
  have live : ∀ q ∈ b.consumedInputs, ∃ o ∈ s.objects, o.ref.objectId = q.objectId := by
    intro q hq
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
    obtain ⟨o, _, ho⟩ := collect_get read hi
    obtain ⟨mem, e, _⟩ := input_mem ho
    exact ⟨o, mem, congrArg (·.objectId) e⟩
  have absent : ∀ i < b.proposedOutputs.length, ∀ o ∈ s.objects, o.ref.objectId ≠ freshObjectId id i := by
    intro i hi o ho e
    have := fresh i hi
    simp only [LedgerState.object?, List.find?_eq_none] at this
    exact this o ho (by simpa using e)
  have at_ : ∀ i (h : i < outputs.length), ∃ p, b.proposedOutputs[i]? = some p ∧ outputRef b id (p, i) = .ok outputs[i].ref := by
    intro i h
    have hp : i < b.proposedOutputs.length := len ▸ h
    have hz : b.proposedOutputs.zipIdx[i]? = some (b.proposedOutputs[i], i) := by simp [hp]
    obtain ⟨y, hy, e⟩ := collect_get refs hz
    refine ⟨b.proposedOutputs[i], by simp [hp], ?_⟩
    simp only [List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some, Option.some.injEq] at hy
    exact hy ▸ e
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨?_, (List.filter_sublist.map _).nodup unique, ?_⟩
  · rw [List.Nodup, List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj lt e
    obtain ⟨p, hp, ri⟩ := at_ i hi
    obtain ⟨p', hp', rj⟩ := at_ j hj
    rcases outputRef_ok ri with ⟨_, ei⟩ | ⟨k, q, idk, hq, ei, _⟩ <;>
      rcases outputRef_ok rj with ⟨_, ej⟩ | ⟨k', q', idk', hq', ej, first⟩
    · rw [ei, ej] at e
      exact absurd (hash i j (len ▸ hi) (len ▸ hj) e) (Nat.ne_of_lt lt)
    · obtain ⟨o, ho, eo⟩ := live q' (List.mem_of_getElem? hq')
      rw [ei, ej] at e
      exact absent i (len ▸ hi) o ho (eo.trans e.symm)
    · obtain ⟨o, ho, eo⟩ := live q (List.mem_of_getElem? hq)
      rw [ei, ej] at e
      exact absent j (len ▸ hj) o ho (eo.trans e)
    · rw [ei, ej] at e
      have hk : k < (b.consumedInputs.map (·.objectId)).length := by simpa using (List.getElem?_eq_some_iff.mp hq).1
      have same : k = k' := (sorted.getElem?_inj hk).mp (by simpa [hq, hq'] using e)
      subst same
      exact first p (List.mem_take_iff_getElem.mpr ⟨i, by have := (List.getElem?_eq_some_iff.mp hp).1; omega,
        (List.getElem?_eq_some_iff.mp hp).2⟩) idk
  · intro x hx y hy eq
    subst eq
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    obtain ⟨z, hz, e⟩ := List.mem_map.mp hy
    obtain ⟨hz, notInput⟩ := List.mem_filter.mp hz
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
    obtain ⟨p, _, hp⟩ := at_ i hi
    rcases outputRef_ok hp with ⟨_, er⟩ | ⟨_, q, _, hq, er, _⟩
    · exact absent i (len ▸ hi) z hz (e.trans (by rw [er]))
    · refine absurd ?_ (of_decide_eq_true notInput)
      rw [e, er]
      exact List.mem_map.mpr ⟨q, List.mem_of_getElem? hq, rfl⟩

/-! ### Supplies -/

theorem supplyOf_replaced (new old : List SupplyRecord) (r : ResourceId) :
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

/-- What a transition writes of a supply: what there was, with what it makes and without what it destroys. -/
theorem settled_supply {l : Ledgered} {ts : List Go} {r : ResourceId} : ∀ {rs : List ResourceId} {xs : List SupplyRecord}, collect (settleSupply l ts) rs = .ok xs →
    (r ∉ rs → supplyOf xs r = none) ∧ (r ∈ rs → ∃ x, supplyOf xs r = some x ∧ settleSupply l ts r = .ok x)
  | [], xs, h => by simp only [collect, Except.ok.injEq] at h; subst h; simp [supplyOf]
  | q :: rs, xs, h => by
    simp only [collect, bind_ok, Except.ok.injEq] at h
    obtain ⟨x, hx, ys, hy, rfl⟩ := h
    have ih := settled_supply (r := r) hy
    have named : x.resourceId = q := by
      simp only [settleSupply, bind_ok, Except.ok.injEq] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl
    by_cases e : q = r
    · subst e
      exact ⟨fun h => absurd List.mem_cons_self h, fun _ => ⟨x, by simp [supplyOf, named], hx⟩⟩
    · have : supplyOf (x :: ys) r = supplyOf ys r := by simp [supplyOf, named, e]
      rw [this]
      exact ⟨fun h => ih.1 fun k => h (List.mem_cons_of_mem _ k), fun h => ih.2 ((List.mem_cons.mp h).resolve_left (Ne.symm e))⟩

theorem supply_next {s : LedgerState} {tx : TransitionIntent} {a : Accepted} {l ts day} (d : Deals s tx a l ts day) (r : ResourceId) :
    (r ∉ changedSupplies tx.body ts → a.next.supplyRecord r = s.supplyRecord r) ∧
    (r ∈ changedSupplies tx.body ts → settleSupply l ts r = .ok (a.next.supplyRecord r)) := by
  have := settled_supply (r := r) d.supplies
  constructor
  · intro h; rw [LedgerState.supplyRecord, d.written, supplyOf_replaced, this.1 h]; rfl
  · intro h
    obtain ⟨x, e, hx⟩ := this.2 h
    rw [hx, LedgerState.supplyRecord, d.written, supplyOf_replaced, e]; rfl

/-- What is neither made nor destroyed keeps its supply. -/
theorem unchanged_supply {b : IntentBody} {ts : List Go} {r : ResourceId} (back : ∀ t ∈ ts, ∀ y, t.to_ = .supply y → t.laid = none ∧ t.mints = none)
    (h : r ∉ changedSupplies b ts) : madeOf r ts = 0 ∧ destroyedOf r ts = 0 := by
  have no : ∀ t ∈ ts, ∀ x, t.supply = some x → x.resourceId ≠ r := by
    intro t ht x hx e
    refine h ?_
    rw [changedSupplies, List.mem_eraseDups, List.mem_append]
    exact .inr (List.mem_filterMap.mpr ⟨t, ht, by simp [hx, e]⟩)
  constructor
  · refine sum_zero fun t ht => ?_
    cases hm : t.mints with
    | none => simp
    | some x => simp [no t ht x (by simp [Go.supply, hm])]
  · refine sum_zero fun t ht => ?_
    cases hd : t.to_ with
    | one p => rfl
    | supply x => simp [no t ht x (by simp [Go.supply, (back t ht x hd).2, hd])]

/-! ### The step -/

theorem any_mem {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) : ∃ x ∈ o, p x = true := by
  cases o with
  | none => simp at h
  | some x => exact ⟨x, rfl, by simpa using h⟩
theorem mem_balance {a : Accounts} (tidy : Tidy a) {x : AccountKey × Nat} (h : x ∈ a) : balanceOf a x.1 = x.2 := by
  have nodup := tidy.1
  clear tidy
  induction a with
  | nil => cases h
  | cons y a ih =>
    simp only [List.map_cons, List.nodup_cons] at nodup
    rw [balance_cons]
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · rw [ite_eq_right fun e : y.1 = x.1 => nodup.1 (e ▸ List.mem_map_of_mem h), ih h nodup.2]

section step
variable {s : LedgerState} {tx : TransitionIntent} {a : Accepted} {l : Ledgered} {ts : List Go} {day : Nat}

/-- Nothing lies there afterwards but of what there can be. -/
theorem lies_next (good : Good s) (d : Deals s tx a l ts day) (apart : NoCollision s tx a) :
    Tidy a.next.accounts ∧ ((a.next.laid.map Prod.fst).Nodup ∧ ∀ x ∈ a.next.laid, 0 < x.2.n) ∧
    (∀ x ∈ a.next.accounts, ∃ y, a.next.known y ∧ assetOf y.what = assetOf x.1.2) ∧ ∀ x ∈ a.next.laid, ∃ y, a.next.known y ∧ assetOf y.what = x.2.what := by
  have loads := loadRows_ok d.loads
  obtain ⟨ms, _, dealt⟩ := d.dealt
  obtain ⟨once, small⟩ := takes_ok d.shapes (d.takes ▸ loads)
  have wide : ∀ t ∈ ts, ∀ r ∈ a.authorized.rows[t.row]?, r.what < 2 ^ 256 := by
    intro t ht r hr
    obtain ⟨r', hr', y, hy, e, _⟩ := taken_known good d ht
    cases hr.symm.trans hr'
    rw [← e]; exact what_wide hy.1
  have most := (dealt_is (fun t ht => (small t (d.takes ▸ ht)).1) dealt).2
  obtain ⟨tidy, each_, _⟩ := accounts_books good.accounts loads once wide most (fun _ => false)
  rw [← d.accounts] at tidy each_
  obtain ⟨nodup, lie⟩ := rows_next good.laid.1 good.laid.2 d.shapes (d.takes ▸ loads) (d.takes ▸ dealt) apart.rows.1 apart.rows.2
  rw [← d.laid] at nodup lie
  refine ⟨tidy, ⟨nodup, fun x hx => (lie x hx).1⟩, fun x hx => ?_, fun x hx => ?_⟩
  · have pos := tidy.2 x hx
    rw [← mem_balance tidy hx] at pos
    have := each_ x.1
    by_cases old : balanceOf s.accounts x.1 = 0
    · have : 0 < paidIn a.authorized.rows ts x.1 := by omega
      have : ∃ p ∈ ts.flatMap (·.credits a.authorized.rows), p.1 = x.1 := by
        refine Classical.byContradiction fun no => absurd this (Nat.not_lt.mpr (Nat.le_of_eq (sum_zero fun p hp => ite_eq_right fun e => no ⟨p, hp, e⟩)))
      obtain ⟨p, hp, e⟩ := this
      obtain ⟨t, ht, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨r, hr, y, hy, ey, _⟩ := taken_known good d ht
      refine ⟨y, hy, ?_⟩
      unfold Go.credits at hp
      rw [hr] at hp
      split at hp
      · rename_i h _ _
        cases h
        simp only [List.mem_singleton] at hp
        subst hp
        rw [← e, ey, assetOf, resourceOf, fromBigEndian_bigEndian]
        exact (Nat.mod_eq_of_lt (wide t ht _ hr)).symm
      · cases hp
    · have : ∃ q ∈ s.accounts, q.1 = x.1 := Classical.byContradiction fun no => old (balance_absent fun h => no (by obtain ⟨q, hq, e⟩ := List.mem_map.mp h; exact ⟨q, hq, e⟩))
      obtain ⟨q, hq, e⟩ := this
      obtain ⟨y, hy, ey⟩ := good.lies.1 q hq
      exact ⟨y, known_next d hy, by rw [ey, e]⟩
  · rcases (lie x hx).2 with ⟨q, hq, _, n, _, e⟩ | ⟨i, t, r, hi, _, hr, rfl⟩
    · obtain ⟨y, hy, ey⟩ := good.lies.2 q hq
      exact ⟨y, known_next d hy, by rw [ey, e]⟩
    · obtain ⟨r', hr', y, hy, ey, _⟩ := taken_known good d (d.takes ▸ List.mem_of_getElem? hi)
      cases hr.symm.trans hr'
      exact ⟨y, hy, by rw [ey]; simp only [Rows.laid]; split <;> rfl⟩

/-- What takes make of an asset, counted by what its rows are called or by what it is. -/
theorem minted_is (good : Good s) (d : Deals s tx a l ts day) (apart : NoCollision s tx a) (r : ResourceId) : mintedOf (a.next.partOf r) ts = madeOf r ts := by
  refine sum_congr fun t ht => ?_
  cases hm : t.mints with
  | none => simp
  | some x =>
    obtain ⟨_, _, y, hy, _, same⟩ := taken_known good d ht
    cases same x hm
    have : a.next.partOf r (assetOf x.what) = decide (x.resourceId = r) := by
      by_cases e : x.resourceId = r
      · rw [partOf_is.mpr ⟨x, hy, e, rfl⟩]; simp [e]
      · rw [decide_eq_false e, Bool.eq_false_iff]
        intro h
        obtain ⟨z, hz, ez, e'⟩ := partOf_is.mp h
        exact e (apart.assets z x (.inl hz) (.inl hy) e' ▸ ez)
    simp [this]

/-- The same for what they destroy: it is there, so it is of something known. -/
theorem burned_known (good : Good s) (d : Deals s tx a l ts day) (apart : NoCollision s tx a) {t : Go} (ht : t ∈ ts) {x : SupplyOf} (h : t.to_ = .supply x) : a.next.known x := by
  obtain ⟨r, hr, y, hy, e, _⟩ := taken_known good d ht
  have back := (loadRows_ok d.loads).back t ht
  simp only [checkReturn, h, bind_ok, require_ok, hr] at back
  obtain ⟨_, _, w⟩ := back
  have inside : x ∈ tx.body.supplies := by
    rw [d.takes] at ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨u, hu, ?_⟩)
    cases hu : u.to_ <;> simp [RowTake.go, hu] at h ⊢
    exact h
  exact apart.assets y x (.inl hy) (.inr inside) (e.trans (w r rfl)) ▸ hy
theorem burned_is (good : Good s) (d : Deals s tx a l ts day) (apart : NoCollision s tx a) (r : ResourceId) : burnedOf (a.next.partOf r) ts = destroyedOf r ts := by
  refine sum_congr fun t ht => ?_
  cases hm : t.to_ with
  | one p => rfl
  | supply x =>
    have hy := burned_known good d apart ht hm
    have : a.next.partOf r (assetOf x.what) = decide (x.resourceId = r) := by
      by_cases e : x.resourceId = r
      · rw [partOf_is.mpr ⟨x, hy, e, rfl⟩]; simp [e]
      · rw [decide_eq_false e, Bool.eq_false_iff]
        intro h
        obtain ⟨z, hz, ez, e'⟩ := partOf_is.mp h
        exact e (apart.assets z x (.inl hz) (.inl hy) e' ▸ ez)
    simp [this]

/-- Of a unit no more is made than one, and none if it was made before. -/
theorem unit_made (good : Good s) (d : Deals s tx a l ts day) (apart : NoCollision s tx a) {y : SupplyOf} (hy : a.next.known y) {u : Digest32} (hu : y.unit = some u) :
    mintedOf (only (assetOf y.what)) ts ≤ if (s.marked (.supply y.resourceId) (.unit u)).isSome then 0 else 1 := by
  have loads := loadRows_ok d.loads
  obtain ⟨ms, _, dealt⟩ := d.dealt
  obtain ⟨once, small⟩ := takes_ok d.shapes (d.takes ▸ loads)
  have most := (dealt_is (fun t ht => (small t (d.takes ▸ ht)).1) dealt).2
  have is : ∀ t ∈ ts, ∀ x ∈ t.mints, only (assetOf y.what) (assetOf x.what) = true → tx.body.sources[t.row]? = some (.supply y) := by
    intro t ht x hx e
    obtain ⟨_, _, z, hz, _, same⟩ := taken_known good d ht
    cases same x hx
    have e := apart.assets x y (.inl hz) (.inl hy) (by simpa [only] using e)
    subst e
    rw [d.takes] at ht
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
    simp only [RowTake.go] at hx ⊢
    split at hx
    · rename_i h; cases hx; exact h
    · cases hx
  by_cases some_ : ∃ t ∈ ts, ∃ x ∈ t.mints, only (assetOf y.what) (assetOf x.what) = true
  · obtain ⟨t, ht, x, hx, e⟩ := some_
    have at_ := is t ht x hx e
    obtain ⟨r, hr, load⟩ := loads.row at_
    have : mintedOf (only (assetOf y.what)) ts ≤ takenFrom t.row (ts.map (·.law)) := by
      rw [takenFrom_law]
      have : ∀ us : List Go, (∀ v ∈ us, v ∈ ts) → mintedOf (only (assetOf y.what)) us ≤ (us.map fun v => if v.row = t.row then v.amount.val else 0).sum := by
        intro us
        induction us with
        | nil => intro _; exact Nat.le_refl _
        | cons v us ih =>
          intro all
          have ih := ih fun w hw => all w (List.mem_cons_of_mem _ hw)
          simp only [mintedOf, List.map_cons, List.sum_cons] at ih ⊢
          refine Nat.add_le_add ?_ ih
          split
          · rename_i h
            obtain ⟨z, hz, e⟩ := any_mem h
            have := is v (all v List.mem_cons_self) z hz e
            have := (once.getElem?_inj (List.getElem?_eq_some_iff.mp this).1).mp (this.trans at_.symm)
            simp [this]
          · exact Nat.zero_le _
      exact this ts fun _ h => h
    refine Nat.le_trans (Nat.le_trans this (most _ r hr)) ?_
    simp only [loadRow, unmade, bind_ok, Except.ok.injEq, hu] at load
    obtain ⟨_, _, _, _, rfl⟩ := load
    simp [Rows.plain, d.ledgered, LedgerState.ledgered]
  · rw [show mintedOf (only (assetOf y.what)) ts = 0 from sum_zero fun t ht => ite_eq_right fun h => some_ (by
      exact ⟨t, ht, any_mem h⟩)]
    exact Nat.zero_le _

/-- **Every accepted transition keeps the invariant**, whatever its programs are. -/
theorem good_next {c : BatchContext} (good : Good s) (h : transition c s tx = .accepted a) (apart : NoCollision s tx a) : Good a.next := by
  have st := accepted_stages h
  have formed := syntax_ok st.syntaxOk
  have reads := read_ok st.readOk
  have d := accepted_deals h
  obtain ⟨tidy, laid, lies⟩ := lies_next good d apart
  refine ⟨?_, tidy, laid, lies, fun y hy hu => ?_, fun r => ?_⟩
  · rw [st.nextIs]
    exact objects_next good.ids formed.made reads.inputs (sortedIds_nodup formed.formed.2.2.2.2.1) apart.objects.1 apart.objects.2
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hu
    have made := unit_made good d apart hy hu
    have books := state_conservation good d (only (assetOf y.what))
    by_cases old : (s.marked (.supply y.resourceId) (.unit u)).isSome = true
    · rw [ite_eq_left old] at made
      have : s.held (only (assetOf y.what)) ≤ 1 := by
        by_cases k : s.known y
        · exact good.units y k (by simp [hu])
        · rw [held_none good.lies fun z hz => ?_]
          · exact Nat.zero_le _
          · simp only [only, decide_eq_false_iff_not]
            exact fun e => k (apart.assets z y (.inl (known_next d hz)) (.inl hy) e ▸ hz)
      omega
    · rw [ite_eq_right old] at made
      have : s.held (only (assetOf y.what)) = 0 := held_none good.lies fun z hz => by
        simp only [only, decide_eq_false_iff_not]
        exact fun e => old ((apart.assets z y (.inl (known_next d hz)) (.inl hy) e ▸ hz).2 u hu)
      omega
  · have books := state_conservation good d (a.next.partOf r)
    rw [minted_is good d apart, burned_is good d apart] at books
    have same : s.held (a.next.partOf r) = s.held (s.partOf r) := held_congr good.lies fun y hy => by
      rw [Bool.eq_iff_iff, partOf_is, partOf_is]
      constructor
      · rintro ⟨z, hz, ez, e⟩
        have := apart.assets z y (.inl hz) (.inl (known_next d hy)) e
        subst this; exact ⟨z, hy, ez, rfl⟩
      · rintro ⟨z, hz, ez, e⟩; exact ⟨z, known_next d hz, ez, e⟩
    rw [same] at books
    obtain ⟨one, two, three⟩ := good.supply r
    obtain ⟨keeps, moves⟩ := supply_next d r
    by_cases ch : r ∈ changedSupplies tx.body (tx.body.gos a.prepared.outputs)
    · have := moves ch
      simp only [settleSupply, bind_ok, require_ok, Except.ok.injEq] at this
      obtain ⟨_, ⟨_, _, small, _⟩, e⟩ := this
      rw [← e]
      simp only [Ledgered.current, LedgerState.ledgered, LedgerState.supplyRecord] at small one two three books ⊢
      refine ⟨?_, small, ?_⟩ <;> omega
    · obtain ⟨m0, b0⟩ := unchanged_supply (backs_ok d.shapes) ch
      rw [keeps ch]
      refine ⟨one, two, ?_⟩; omega

end step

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
      (accepted : transition c s tx = .accepted a) (apart : NoCollision s tx a) (more : Run a.next rest t) :
      Run s (⟨c, tx, a⟩ :: rest) t

theorem good_run {s t : LedgerState} {txs : List Step} (run : Run s txs t) (good : Good s) : Good t := by
  induction run with
  | nil => exact good
  | step accepted apart _ ih => exact ih (good_next good accepted apart)

/-- What a step makes and destroys of some assets. -/
def Step.minted (x : Step) (P : Rows.Asset → Bool) : Nat := mintedOf P (x.tx.body.gos x.did.prepared.outputs)
def Step.burned (x : Step) (P : Rows.Asset → Bool) : Nat := burnedOf P (x.tx.body.gos x.did.prepared.outputs)

/-- **Conservation over a history.** Of any assets, what lies in accounts and rows after a run, with everything it destroyed, is what
    lay there before with everything it made. -/
theorem run_conservation {s t : LedgerState} {txs : List Step} (run : Run s txs t) (good : Good s) (P : Rows.Asset → Bool) :
    t.held P + (txs.map (·.burned P)).sum = s.held P + (txs.map (·.minted P)).sum := by
  induction run with
  | nil => simp
  | step accepted apart _ ih =>
    have one := state_conservation good (accepted_deals accepted) P
    have more := ih (good_next good accepted apart)
    simp only [List.map_cons, List.sum_cons, Step.burned, Step.minted] at more ⊢
    omega

/-! ### What happens once -/

/-- **A mark stays.** What happened for good has happened in every later state. -/
theorem marks_stay {s t : LedgerState} {txs : List Step} (run : Run s txs t) (p : Topic) {m : Mark} (kept : m.half = none)
    (h : (s.marked p m).isSome = true) : (t.marked p m).isSome = true := by
  induction run with
  | nil => exact h
  | step accepted _ _ ih => exact ih (by rw [(accepted_stages accepted).nextIs]; exact (marked_next p kept).mpr (.inr h))

/-- Something that every step of a kind finds undone, and leaves done, no two steps of a run do. -/
theorem once_in_run {s t : LedgerState} {txs : List Step} (run : Run s txs t) (does : Step → List (Topic × Mark))
    (kept : ∀ x, ∀ m ∈ does x, m.2.half = none)
    (finds : ∀ {c : BatchContext} {s : LedgerState} {tx a}, transition c s tx = .accepted a → (does ⟨c, tx, a⟩).Nodup ∧ ∀ m ∈ does ⟨c, tx, a⟩, (s.marked m.1 m.2).isSome = false)
    (leaves : ∀ {c : BatchContext} {s : LedgerState} {tx a}, transition c s tx = .accepted a → ∀ m ∈ does ⟨c, tx, a⟩, ∃ y, (m.1, m.2, y) ∈ marksOf s tx.body a.prepared.id a.authorized) :
    (txs.flatMap does).Nodup ∧ ∀ m ∈ txs.flatMap does, (s.marked m.1 m.2).isSome = false := by
  induction run with
  | nil => simp
  | @step c s t tx a rest accepted _ _ ih =>
    have next : ∀ m : Topic × Mark, m.2.half = none → ((a.next.marked m.1 m.2).isSome = true ↔ (∃ y, (m.1, m.2, y) ∈ marksOf s tx.body a.prepared.id a.authorized) ∨ (s.marked m.1 m.2).isSome = true) := fun m k => by
      rw [(accepted_stages accepted).nextIs]; exact marked_next m.1 k
    obtain ⟨nodup, fresh⟩ := finds accepted
    rw [List.flatMap_cons]
    refine ⟨List.nodup_append.mpr ⟨nodup, ih.1, ?_⟩, fun m hm => ?_⟩
    · intro m hm m' hm' e
      subst e
      have := (next m (kept _ m hm)).mpr (.inl (leaves accepted m hm))
      rw [ih.2 m hm'] at this; cases this
    · rcases List.mem_append.mp hm with h | h
      · exact fresh m h
      · obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp h
        cases e : (s.marked m.1 m.2).isSome with
        | false => rfl
        | true =>
          have := (next m (kept x m hx)).mpr (.inr e)
          rw [ih.2 m h] at this; cases this

/-- **No version of an object is used up twice.** -/
theorem consumed_once {s t : LedgerState} {txs : List Step} (run : Run s txs t) :
    (txs.flatMap fun x => x.tx.body.consumedInputs.map fun r => r.mark).Nodup ∧
    ∀ m ∈ txs.flatMap fun x => x.tx.body.consumedInputs.map fun r => r.mark, (s.marked m.1 m.2).isSome = false := by
  refine once_in_run run (fun x => x.tx.body.consumedInputs.map fun r => r.mark) (fun x m hm => ?_) (fun {c s tx a} h => ⟨?_, fun m hm => ?_⟩) (fun {c s tx a} h m hm => ?_)
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm; rfl
  · have sorted := sortedIds_nodup (syntax_ok (accepted_stages h).syntaxOk).formed.2.2.2.2.1
    refine List.Pairwise.map _ (fun x y ne e => ne ?_) (List.Pairwise.of_map _ (fun _ _ ne e => ne e) sorted)
    simp only [HeldRef.mark, Prod.mk.injEq, Mark.used.injEq] at e
    exact congrArg (·.objectId) e.2
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    obtain ⟨_, _, ho⟩ := collect_get (read_ok (accepted_stages h).readOk).inputs hi
    simpa [LedgerState.isConsumed] using (input_mem ho).2.2
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    exact ⟨_, by simp only [marksOf, List.mem_append]; exact .inl (.inl (.inl (List.mem_map_of_mem hr)))⟩

/-- **What is for good is carried out once.** Whoever signs it and whatever statements it relies on: what members approved happens at
    most once. What has a time is in `once_until`. -/
theorem carried_out_once {s t : LedgerState} {txs : List Step} (run : Run s txs t) :
    ((txs.filter fun x => x.tx.body.once.until_ = none).map fun x => x.tx.body.once.mark).Nodup ∧
    ∀ x ∈ txs, x.tx.body.once.until_ = none → ¬s.done x.tx.body.once := by
  have := once_in_run run (fun x => if x.tx.body.once.until_ = none then [x.tx.body.once.mark] else []) (fun x m hm => ?_) (fun {c s tx a} h => ⟨?_, fun m hm => ?_⟩) (fun {c s tx a} h m hm => ?_)
  · obtain ⟨one, two⟩ := this
    have flat : ∀ xs : List Step, (xs.flatMap fun x => if x.tx.body.once.until_ = none then [x.tx.body.once.mark] else []) =
        (xs.filter fun x => x.tx.body.once.until_ = none).map fun x => x.tx.body.once.mark := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih => rw [List.flatMap_cons, ih, List.filter_cons]; split <;> simp_all
    refine ⟨flat txs ▸ one, fun x hx e => ?_⟩
    have := two x.tx.body.once.mark (List.mem_flatMap.mpr ⟨x, hx, by simp [e]⟩)
    simp [LedgerState.done, this]
  · split at hm
    · rename_i e; cases List.mem_singleton.mp hm; simpa [Once.mark, Mark.half, Once.until_] using e
    · cases hm
  · simp only; split <;> simp
  · split at hm
    · cases List.mem_singleton.mp hm; simpa [LedgerState.done] using (syntax_ok (accepted_stages h).syntaxOk).first
    · cases hm
  · split at hm
    · cases List.mem_singleton.mp hm; exact ⟨_, by simp only [marksOf, List.mem_append]; exact .inr (List.mem_singleton.mpr rfl)⟩
    · cases hm

/-! ### What has a time

Its mark goes when the next period but one begins (`LedgerState.mark`). By then it is too late to try it, if time never runs back. -/

/-- What a transition leaves of the marks that go some time: only its own is new. -/
theorem timed_next {c : BatchContext} {s : LedgerState} {b : IntentBody} {p : Prepared} {a : Authorized} {x : Settled} {es : List (Topic × EffectIntent)} :
    ∃ s' : LedgerState, s'.timed = s.timed ∧ (commit c s b p a x es).timed = (s'.mark (b.once.mark.1, b.once.mark.2, { txId := p.id })).timed := by
  have keep : ∀ (xs : List (Topic × Mark × Marked)) (s : LedgerState), (∀ x ∈ xs, x.2.1.half = none) → (xs.foldl LedgerState.mark s).timed = s.timed := by
    intro xs
    induction xs with
    | nil => intro s _; rfl
    | cons x xs ih =>
      intro s h
      rw [List.foldl_cons, ih _ fun y hy => h y (List.mem_cons_of_mem _ hy)]
      obtain ⟨t, m, y⟩ := x
      simp only [LedgerState.mark, show m.half = none from h _ List.mem_cons_self]
  let before := b.consumedInputs.map (fun r => (r.mark.1, r.mark.2, (⟨p.id, (s.object? r.objectId).map objectHash⟩ : Marked))) ++
    (madeUnits a.takes).map (fun (r, u) => (Topic.supply r, Mark.unit u, { txId := p.id })) ++ a.imports.map (fun x => (x.topic, .imported x.actor x.id, { txId := p.id }))
  refine ⟨before.foldl LedgerState.mark s, keep _ _ ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
  · simp only [commit]
    rw [show marksOf s b p.id a = before ++ [(b.once.mark.1, b.once.mark.2, { txId := p.id })] from rfl, List.foldl_append]
    rfl

/-- No mark is of a period later than the next. -/
def Timely (s : LedgerState) (ms : Nat) : Prop := ∀ k x, look s.timed k = some x → x.period ≤ ms / 60000 / oncePeriod + 1
/-- Time never runs back in a run that begins at `ms`. -/
def Forward : Nat → List Step → Prop
  | _, [] => True
  | ms, x :: xs => ms ≤ x.context.effectiveTimeMs ∧ Forward x.context.effectiveTimeMs xs

theorem timely_next {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} {ms : Nat} (h : transition c s tx = .accepted a)
    (timely : Timely s ms) (later : ms ≤ c.effectiveTimeMs) : Timely a.next c.effectiveTimeMs := by
  have st := accepted_stages h
  have inTime := (syntax_ok st.syntaxOk).inTime
  have grown : ms / 60000 / oncePeriod ≤ c.effectiveTimeMs / 60000 / oncePeriod := Nat.div_le_div_right (Nat.div_le_div_right later)
  intro k x hx
  obtain ⟨s', same, e⟩ := timed_next (c := c) (s := s) (b := tx.body) (p := a.prepared) (a := a.authorized) (x := a.settled) (es := a.effects)
  rw [st.nextIs, e] at hx
  simp only [LedgerState.mark, Once.mark, Mark.half] at hx
  cases u : untilMinute tx.body.once.id with
  | none =>
    simp only [u, Option.map_none] at hx
    rw [same] at hx
    have := timely k x hx; omega
  | some n =>
    simp only [u, Option.map_some, look_put] at hx
    split at hx
    · cases hx
      have := (inTime n u).2
      show n / oncePeriod ≤ _
      have : n / oncePeriod ≤ (c.effectiveTimeMs / 60000 + oncePeriod) / oncePeriod := Nat.div_le_div_right this
      rwa [Nat.add_div_right _ (by decide)] at this
    · rw [same] at hx
      have := timely k x hx; omega

/-- **What has a time is carried out once**, too: after it was done, no later transition of a run does it again. -/
theorem once_until {o : Once} {n : Nat} (time : o.until_ = some n) : ∀ {txs : List Step} {s t : LedgerState} {ms : Nat}, Run s txs t → Timely s ms → Forward ms txs →
    (s.done o ∨ n * 60000 < ms) → ∀ x ∈ txs, x.tx.body.once ≠ o
  | [], _, _, _, _, _, _, _ => by simp
  | ⟨c, tx, a⟩ :: rest, s, t, ms, .step accepted apart more, timely, ⟨later, forward⟩, past => by
    have st := accepted_stages accepted
    have formed := syntax_ok st.syntaxOk
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · intro e
      simp only at e
      rcases past with done_ | late
      · exact formed.first (e ▸ done_)
      · have := (formed.inTime n (e ▸ time)).1
        simp only at later; omega
    refine once_until time more (timely_next accepted timely later) forward ?_ x hx
    rcases past with done_ | late
    · -- Either its own period stands, or another took its place, and then it is too late
      have half : (Once.mark o).2.half = some (decide (n / oncePeriod % 2 = 1), n / oncePeriod) := by
        simp only [Once.mark, Mark.half]; rw [show untilMinute o.id = some n from time]; rfl
      simp only [LedgerState.done, LedgerState.marked, half] at done_ ⊢
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp done_
      obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.mp hy
      split at hy
      · rename_i period
        obtain ⟨s', same, e⟩ := timed_next (c := c) (s := s) (b := tx.body) (p := a.prepared) (a := a.authorized) (x := a.settled) (es := a.effects)
        rw [st.nextIs, e]
        simp only [LedgerState.mark, show tx.body.once.mark.2.half = (untilMinute tx.body.once.id).map fun n => (decide (n / oncePeriod % 2 = 1), n / oncePeriod) from rfl]
        cases u : untilMinute tx.body.once.id with
        | none => simp only [Option.map_none, same, hz, Option.bind_some, period, ↓reduceIte, hy]; exact .inl rfl
        | some m =>
          simp only [Option.map_some, look_put]
          by_cases k : (tx.body.once.mark.1, decide (m / oncePeriod % 2 = 1)) = (o.mark.1, decide (n / oncePeriod % 2 = 1))
          · rw [ite_eq_left k]
            simp only [Option.bind_some]
            by_cases p : m / oncePeriod = n / oncePeriod
            · left
              rw [ite_eq_left p, k, same, hz]
              simp only [period, p, ↓reduceIte, look_put, hy]
              split <;> rfl
            · right
              have parity := (Prod.mk.inj k).2
              have parity : m / oncePeriod % 2 = n / oncePeriod % 2 := by
                have := decide_eq_decide.mp parity; omega
              have old := timely _ z hz
              have grown : ms / 60000 / oncePeriod ≤ c.effectiveTimeMs / 60000 / oncePeriod := Nat.div_le_div_right (Nat.div_le_div_right later)
              obtain ⟨soon, far⟩ := formed.inTime m u
              have a1 : c.effectiveTimeMs / 60000 ≤ m := by omega
              have a1 : c.effectiveTimeMs / 60000 / oncePeriod ≤ m / oncePeriod := Nat.div_le_div_right a1
              have a2 : m / oncePeriod ≤ (c.effectiveTimeMs / 60000 + oncePeriod) / oncePeriod := Nat.div_le_div_right far
              rw [Nat.add_div_right _ (by decide)] at a2
              have more : n / oncePeriod + 1 ≤ c.effectiveTimeMs / 60000 / oncePeriod := by omega
              have : n < (n / oncePeriod + 1) * oncePeriod := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ n (by decide)
              have : (n / oncePeriod + 1) * oncePeriod ≤ c.effectiveTimeMs / 60000 := (Nat.le_div_iff_mul_le (by decide)).mp more
              show n * 60000 < c.effectiveTimeMs
              omega
          · left
            rw [ite_eq_right k, same, hz]
            simp only [Option.bind_some, period, ↓reduceIte, hy]; rfl
      · cases hy
    · have l : ms ≤ c.effectiveTimeMs := later
      exact .inr (Nat.lt_of_lt_of_le late l)

/-! ## Domains -/

/-- **A transition is for one ledger.** It names the one it is applied to, which keeps its name. -/
theorem transition_stays_home {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) :
    (tx.body.logId = s.logId ∧ tx.body.domainId = s.domainId) ∧ a.next.logId = s.logId ∧ a.next.domainId = s.domainId := by
  have st := accepted_stages h
  have : ∀ (xs : List (Topic × Mark × Marked)) (s : LedgerState), (xs.foldl LedgerState.mark s).logId = s.logId ∧ (xs.foldl LedgerState.mark s).domainId = s.domainId := by
    intro xs
    induction xs with
    | nil => intro s; exact ⟨rfl, rfl⟩
    | cons x xs ih =>
      intro s
      obtain ⟨t, m, b⟩ := x
      have := ih (s.mark (t, m, b))
      rw [List.foldl_cons, this.1, this.2]
      simp only [LedgerState.mark]
      split <;> exact ⟨rfl, rfl⟩
  refine ⟨(syntax_ok st.syntaxOk).home, ?_⟩
  rw [st.nextIs]
  exact this _ s

end ChronologLedger

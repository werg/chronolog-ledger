import ChronologLedger.Genesis
import ChronologLedger.Settlement

/-!
# Supply a predicate decides

Under the policy `predicate-controlled` a mint or burn needs no capability. What stands in its place
is the resource's policy predicate, which such a definition must name: supply moves only in a
transition whose every mint and burn of the resource that predicate accepted
(`predicate_decides_supply`).
-/

namespace ChronologLedger

/-- Every definition the ledger holds met the rules for one. -/
def Described (s : LedgerState) : Prop := ∀ d ∈ s.definitions, checkDescriptor d = .ok ()

private theorem definitions_checked {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) : ∀ d ∈ tx.body.definitions, checkDescriptor d = .ok () := by
  have read := (accepted_stages h).readOk
  simp only [readStage, bind_ok, require_ok, each_ok] at read
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, defs, _⟩ := read
  intro d hd
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
  have := defs (d, i) (List.mk_mem_zipIdx_iff_getElem?.mpr hi)
  simp only [checkDefinition, bind_ok, require_ok] at this
  obtain ⟨_, _, _, checked, _⟩ := this
  exact checked

theorem described_next {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (described : Described s)
    (h : transition c s tx = .accepted a) : Described a.next := by
  rw [(accepted_stages h).nextIs]
  intro d hd
  rcases List.mem_append.mp hd with new | old
  · exact definitions_checked h d new
  · exact described d old

theorem described_run {s t : LedgerState} {txs : List Step} (run : Run s txs t) (described : Described s) : Described t := by
  induction run with
  | nil => exact described
  | step accepted _ _ ih => exact ih (described_next described accepted)

private theorem entries_keep {mint : Digest32} {es : List ResourceEntry} {s t : LedgerState}
    (h : steps (startEntry mint) s es = .ok t) : t.definitions = s.definitions := by
  refine steps_rel (fun a b : LedgerState => b.definitions = a.definitions) (fun _ => rfl) (fun h k => k.trans h) (fun s e t _ e' => ?_) h
  simp only [startEntry, bind_ok, Except.ok.injEq] at e'
  obtain ⟨_, _, _, _, _, _, rfl⟩ := e'
  rfl

/-- Every genesis `genesisState` accepts starts from checked definitions. -/
theorem genesis_described {g : Genesis} {s : LedgerState} (h : genesisState g = .ok s) : Described s := by
  simp only [genesisState, bind_ok] at h
  obtain ⟨s1, h1, s2, h2, s3, h3, h4⟩ := h
  have k1 : Described s1 := steps_invariant Described (fun s p t _ k e => by
    simp only [startProgram, bind_ok, Except.ok.injEq] at e
    obtain ⟨_, _, rfl⟩ := e
    exact k) (fun _ h => by cases h) h1
  have k2 : Described s2 := steps_invariant Described (fun s d t _ k e => by
    simp only [startResource, bind_ok, Except.ok.injEq] at e
    obtain ⟨_, checked, _, _, _, _, rfl⟩ := e
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact checked
    · exact k x hx) k1 h2
  have k3 : Described s3 := steps_invariant Described (fun s w t _ k e => by
    simp only [startAccount, bind_ok, Except.ok.injEq] at e
    obtain ⟨_, _, _, _, m, hm, rfl⟩ := e
    have same : m.definitions = s.definitions := entries_keep (es := [w.entry]) (by simp only [steps, bind_ok]; exact ⟨m, hm, rfl⟩)
    intro x hx
    exact k x (same ▸ hx)) k2 h3
  exact steps_invariant Described (fun s o t _ k e => by
    simp only [startObject, bind_ok, Except.ok.injEq] at e
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, m, hm, rfl⟩ := e
    intro x hx
    exact k x (entries_keep hm ▸ hx)) k3 h4

/-- The policy predicate `ref` accepted the `i`-th mint or burn of an accepted transition, on a
    redeemer the signed intent gives it. -/
def PolicyAccepted (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) (a : Accepted) (i : Nat) (ref : Digest32) : Prop :=
  ∃ r ∈ tx.body.redeemersByTarget, r.target = .resourceDelta i ∧
    (runPredicate (checkedView c s tx.body a.prepared a.statements a.authorized) (knownTo s tx.body a.authorized.published)
      ((.resourceDelta i, ref), r)).2 = .ok ()

private theorem quantity_none {r : ResourceId} {es : List ResourceEntry} (h : ∀ e ∈ es, e.resourceId ≠ r) : quantityOf r es = 0 := by
  rw [quantityOf_eq, absent_amount r h, absent_units r h]
  rfl

/-- Supply moves only by a mint or burn. -/
theorem supply_moved {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (good : Good s)
    (h : transition c s tx = .accepted a) {r : ResourceId} (moved : a.next.supplyRecord r ≠ s.supplyRecord r) :
    ∃ d ∈ tx.body.resourceDeltas, d.entry.resourceId = r := by
  refine Classical.byContradiction fun none => moved ?_
  have away : ∀ d ∈ tx.body.resourceDeltas, d.entry.resourceId ≠ r := fun d hd e => none ⟨d, hd, e⟩
  have st := accepted_stages h
  have k := (accepted_moves good.ids h).conserves
  have now : supplyOf a.next.supply r = (supplyOf a.balance.supply r).or (supplyOf s.supply r) := by
    rw [st.nextIs]; exact supplyOf_replaced _ _ r
  cases hz : supplyOf a.balance.supply r with
  | none => simp [LedgerState.supplyRecord, now, hz]
  | some x =>
    have mints : quantityOf r (mintsOf tx.body.resourceDeltas) = 0 := quantity_none fun e he => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
      exact away d (List.mem_filter.mp hd).1
    have burns : quantityOf r (burnsOf tx.body.resourceDeltas) = 0 := quantity_none fun e he => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
      exact away d (List.mem_filter.mp hd).1
    obtain ⟨tm, tb, circ, _⟩ := k.supply r x hz
    have old := (good.supply r).1
    have own : x.resourceId = r := by simpa using List.find?_some hz
    have ownOld : (s.supplyRecord r).resourceId = r := by
      simp only [LedgerState.supplyRecord]
      cases hs : supplyOf s.supply r with
      | none => rfl
      | some y => simpa using List.find?_some hs
    have base : currentSupply (s.ledgered (knownTo s tx.body a.authorized.published))
        (tx.body.definitions.map fun d => { resourceId := d.resourceId }) r = s.supplyRecord r := by
      simp only [currentSupply, supplyOf_new, LedgerState.ledgered, LedgerState.supplyRecord]
      by_cases new : ∃ d ∈ tx.body.definitions, d.resourceId = r
      · have unrecorded : supplyOf s.supply r = Option.none := by
          cases hs : supplyOf s.supply r with
          | none => rfl
          | some y =>
            obtain ⟨d, hd, rfl⟩ := new
            obtain ⟨z, hz, e⟩ := good.defined d.resourceId (by simp [hs])
            exact absurd e ((read_ok st.readOk).defined d hd z hz)
        simp [new, unrecorded]
      · simp [new]
    rw [base, mints] at tm
    rw [base, burns] at tb
    have same : a.next.supplyRecord r = x := by simp [LedgerState.supplyRecord, now, hz]
    rw [same]
    have eta : ∀ y z : SupplyRecord, y.resourceId = z.resourceId → y.totalMinted = z.totalMinted → y.totalBurned = z.totalBurned →
        y.circulating = z.circulating → y = z := by
      intro y z e1 e2 e3 e4
      cases y; cases z
      simp only at e1 e2 e3 e4
      subst e1 e2 e3 e4
      rfl
    exact eta _ _ (own.trans ownOld.symm) (by omega) (by omega) (by omega)

/-- **A policy predicate decides its supply.** For a resource whose supply is predicate-controlled,
    every mint and burn in an accepted transition was accepted by the policy predicate its definition
    names, and without one its supply record stays as it was. `good` and `described` hold of every
    genesis (`genesis_sound`, `genesis_described`) and after every run (`good_run`, `described_run`). -/
theorem predicate_decides_supply {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (good : Good s)
    (described : Described s) (h : transition c s tx = .accepted a) {r : ResourceId} {d : ResourceDescriptor}
    (known : (knownTo s tx.body a.authorized.published).definition r = some d) (policy : d.supplyPolicy = .predicateControlled) :
    ∃ ref, d.policyPredicateRef = some ref ∧
      (∀ i m, tx.body.resourceDeltas[i]? = some m → m.entry.resourceId = r → PolicyAccepted c s tx a i ref) ∧
      (a.next.supplyRecord r ≠ s.supplyRecord r → ∃ (i : Nat) (m : ResourceDelta), tx.body.resourceDeltas[i]? = some m ∧ m.entry.resourceId = r) := by
  have st := accepted_stages h
  have checked : checkDescriptor d = .ok () := by
    simp only [knownTo, Option.or_eq_some_iff] at known
    rcases known with new | ⟨_, old⟩
    · exact definitions_checked h d (List.mem_of_find?_eq_some new)
    · exact described d (List.mem_of_find?_eq_some old)
  simp only [checkDescriptor, require_ok] at checked
  cases hp : d.policyPredicateRef with
  | none => exact absurd policy (checked.2.2.2 hp)
  | some ref =>
    refine ⟨ref, rfl, fun i m hm own => ?_, fun moved => ?_⟩
    · have targets := st.redeemersOk
      simp only [checkRedeemers, bind_ok, require_ok] at targets
      obtain ⟨_, _, targets⟩ := targets
      have required : (PredicateTarget.resourceDelta i, ref) ∈ requiredPredicates tx.body a.authorized.loaded.inputs
          (knownTo s tx.body a.authorized.published) := by
        simp only [requiredPredicates, List.mem_append, List.mem_filterMap]
        exact .inr ⟨(m, i), List.mk_mem_zipIdx_iff_getElem?.mpr hm, by simp [own, known, hp]⟩
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp required
      have place : (tx.body.redeemersByTarget.map (·.target))[j]? = some (.resourceDelta i) := by
        rw [targets, List.getElem?_map, hj]; rfl
      rw [List.getElem?_map, Option.map_eq_some_iff] at place
      obtain ⟨q, hq, target⟩ := place
      exact ⟨q, List.mem_of_getElem? hq, target, (runPredicates_ok st.runOk).2 ((.resourceDelta i, ref), q)
        (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hj, hq⟩))⟩
    · obtain ⟨m, hm, own⟩ := supply_moved good h moved
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
      exact ⟨i, m, hi, own⟩

end ChronologLedger

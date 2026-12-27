import ChronologLedger.GenesisSound
import ChronologLedger.Authorization

/-!
# Who decides how much there is of an asset

Its descriptor does, for good: nothing changes a definition (`definition_stays`). How much there is changes only by takes that make or destroy some (`supply_moved`), and
each that makes some has its issuer's leave (`issuer_decides_supply`). If nobody makes any
more, none is made after the transition that defines it (`fixed_supply`). And there is never more of it than it says
(`never_too_much`).
-/

namespace ChronologLedger

open Rows (sum_zero)

/-- Every definition here met the rules for one, and of nothing is there more than its definition lets there be. -/
structure Governed (s : LedgerState) : Prop where
  described : ∀ d ∈ s.definitions, checkDescriptor d = .ok ()
  within : ∀ r d, s.definition? r = some d → ∀ m ∈ d.maxSupply, (s.supplyRecord r).circulating ≤ m.val

section step
variable {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : transition c s tx = .accepted a)
include h

/-- What the ledger knows of an asset afterwards is what the transition's own rules went by. -/
theorem definition_next (r : ResourceId) : a.next.definition? r = (s.ledgered tx.body).definitions r := by
  rw [LedgerState.definition?, (accepted_deals h).definitions]; rfl

/-- **A definition never changes.** -/
theorem definition_stays {r : ResourceId} {d : ResourceDescriptor} (old : s.definition? r = some d) : a.next.definition? r = some d := by
  rw [definition_next h, Ledgered.definitions, List.find?_append]
  dsimp only [LedgerState.ledgered]
  have none : tx.body.definitions.find? (·.resourceId = r) = none := List.find?_eq_none.mpr fun x hx e => by
    have new := ((read_ok (accepted_stages h).readOk).defined x hx).2.2 d (List.mem_of_find?_eq_some old)
    have : d.resourceId = r := by simpa using List.find?_some old
    exact new (this.trans (by simpa using e : x.resourceId = r).symm)
  simp only [none, Option.none_or]
  exact old

theorem governed_next (governed : Governed s) : Governed a.next := by
  have d := accepted_deals h
  refine ⟨fun x hx => ?_, fun r x known m hm => ?_⟩
  · rw [d.definitions] at hx
    rcases List.mem_append.mp hx with new | old
    · exact ((read_ok (accepted_stages h).readOk).defined x new).1
    · exact governed.described x old
  · obtain ⟨keeps, moves⟩ := supply_next d r
    by_cases ch : r ∈ changedSupplies (s.ledgered tx.body) a.settled.takes
    · have := moves ch
      simp only [settleSupply, bind_ok, require_ok, Except.ok.injEq] at this
      obtain ⟨_, ⟨_, _, _, most⟩, e⟩ := this
      rw [← e]
      exact most x ((definition_next h r).symm.trans known) m hm
    · rw [keeps ch]
      refine governed.within r x ?_ m hm
      rw [definition_next h, Ledgered.definitions, List.find?_append] at known
      dsimp only [LedgerState.ledgered] at known
      have none : tx.body.definitions.find? (·.resourceId = r) = none := List.find?_eq_none.mpr fun y hy e => ch (by
        rw [changedSupplies, List.mem_eraseDups, List.mem_append]
        exact .inl (List.mem_map.mpr ⟨y, hy, by simpa using e⟩))
      simp only [none, Option.none_or] at known
      exact known

/-- **How much there is of an asset changes only by a take** that makes some or destroys some. What was defined just now
    starts with nothing. -/
theorem supply_moved (good : Good s) {r : ResourceId} (moved : a.next.supplyRecord r ≠ s.supplyRecord r) :
    ∃ t ∈ a.settled.takes, ∃ x, t.supply = some x ∧ x.resourceId = r := by
  refine Classical.byContradiction fun no => moved ?_
  have d := accepted_deals h
  have away : ∀ t ∈ a.settled.takes, ∀ x, t.supply = some x → x.resourceId ≠ r := by
    intro t ht x hx e
    exact no ⟨t, ht, x, hx, e⟩
  obtain ⟨keeps, moves⟩ := supply_next d r
  by_cases ch : r ∈ changedSupplies (s.ledgered tx.body) a.settled.takes
  · -- It was only defined: nothing was made of it before, and nothing is now
    have made : madeOf r a.settled.takes = 0 := sum_zero fun t ht => by
      cases hm : t.mints with
      | none => simp
      | some x => simp [away t ht x (by simp [Go.supply, hm])]
    have gone : destroyedOf r a.settled.takes = 0 := sum_zero fun t ht => by
      cases to_ : t.to_ with
      | one p => rfl
      | supply x => simp [away t ht x (by simp [Go.supply, (d.rests.back t ht x to_).2.1, to_])]
    have now := moves ch
    simp only [settleSupply, bind_ok, require_ok, Except.ok.injEq, made, gone, Nat.add_zero] at now
    obtain ⟨_, _, e⟩ := now
    rw [← e]
    obtain ⟨books, _, _⟩ := good.supply r
    have named : (s.supplyRecord r).resourceId = r := by
      unfold LedgerState.supplyRecord
      cases hs : supplyOf s.supply r with
      | none => rfl
      | some y => simpa using List.find?_some hs
    have same : (s.ledgered tx.body).current r = s.supplyRecord r := rfl
    rw [same]
    generalize s.supplyRecord r = y at books named ⊢
    cases y
    simp only [SupplyRecord.mk.injEq] at books named ⊢
    exact ⟨named.symm, trivial, trivial, by omega⟩
  · exact keeps ch

/-- **An issuer decides how much there is of their asset**: if more was made of it than before, its issuer gave leave for a take that makes some, as a
    signer or as a thing whose program answered so. -/
theorem issuer_decides_supply {r : ResourceId} (more : (s.supplyRecord r).totalMinted < (a.next.supplyRecord r).totalMinted) :
    ∃ t ∈ a.settled.takes, ∃ y d, t.mints = some y ∧ y.resourceId = r ∧ a.next.definition? r = some d ∧ Leave c s tx a t d.issuerPrincipalId := by
  have ds := accepted_deals h
  refine Classical.byContradiction fun no => ?_
  have made : madeOf r a.settled.takes = 0 := sum_zero fun t ht => by
    cases hm : t.mints with
    | none => simp
    | some y =>
      by_cases e : y.resourceId = r
      · obtain ⟨_, d, hd, _, leave⟩ := made_by_leave h ht hm
        exact absurd ⟨t, ht, y, d, hm, e, e ▸ hd, leave⟩ no
      · simp [e]
  obtain ⟨keeps, moves⟩ := supply_next ds r
  by_cases ch : r ∈ changedSupplies (s.ledgered tx.body) a.settled.takes
  · have now := moves ch
    simp only [settleSupply, bind_ok, Except.ok.injEq, made, Nat.add_zero] at now
    obtain ⟨_, _, e⟩ := now
    rw [← e] at more
    exact Nat.lt_irrefl _ more
  · rw [keeps ch] at more
    exact Nat.lt_irrefl _ more

/-- **Of what nobody makes, nobody makes any more**: once it is defined, only less of it can be left. -/
theorem fixed_supply {r : ResourceId} {d : ResourceDescriptor} (known : s.definition? r = some d) (fixed : d.mintedBy = .nobody) :
    (a.next.supplyRecord r).totalMinted = (s.supplyRecord r).totalMinted := by
  have ds := accepted_deals h
  have stays := definition_stays h known
  have made : madeOf r a.settled.takes = 0 := sum_zero fun t ht => by
    cases hm : t.mints with
    | none => simp
    | some x =>
      by_cases e : x.resourceId = r
      · exfalso
        obtain ⟨_, d', hd, may, _⟩ := made_by_leave h ht hm
        cases (e ▸ hd).symm.trans stays
        rcases may with issuer | here
        · rw [fixed] at issuer; cases issuer
        · obtain ⟨y, hy, ey⟩ := List.mem_map.mp here
          exact ((read_ok (accepted_stages h).readOk).defined y hy).2.2 d (List.mem_of_find?_eq_some known)
            ((by simpa using List.find?_some known : d.resourceId = r).trans (ey.trans e).symm)
      · simp [e]
  obtain ⟨keeps, moves⟩ := supply_next ds r
  by_cases ch : r ∈ changedSupplies (s.ledgered tx.body) a.settled.takes
  · have now := moves ch
    simp only [settleSupply, bind_ok, require_ok, Except.ok.injEq, made, Nat.add_zero] at now
    obtain ⟨_, _, e⟩ := now
    rw [← e]; rfl
  · rw [keeps ch]

end step

/-! ## Over a history -/

theorem governed_run {s t : LedgerState} {txs : List Step} (run : Run s txs os t) (governed : Governed s) : Governed t := by
  induction run with
  | nil => exact governed
  | paid _ _ _ ih => exact ih ⟨governed.described, governed.within⟩
  | step accepted _ _ ih => exact ih (governed_next accepted governed)

theorem definition_in_run {s t : LedgerState} {txs : List Step} (run : Run s txs os t) {r : ResourceId} {d : ResourceDescriptor}
    (known : s.definition? r = some d) : t.definition? r = some d := by
  induction run with
  | nil => exact known
  | paid _ _ _ ih => exact ih known
  | step accepted _ _ ih => exact ih (definition_stays accepted known)

/-- **No run makes any of what nobody makes.** -/
theorem fixed_in_run {s t : LedgerState} {txs : List Step} (run : Run s txs os t) {r : ResourceId} {d : ResourceDescriptor}
    (known : s.definition? r = some d) (fixed : d.mintedBy = .nobody) : (t.supplyRecord r).totalMinted = (s.supplyRecord r).totalMinted := by
  induction run with
  | nil => rfl
  | paid _ _ _ ih => exact ih known
  | step accepted _ _ ih => exact (ih (definition_stays accepted known)).trans (fixed_supply accepted known fixed)

/-! ## What a ledger starts from -/

private theorem defined_as {s : LedgerState} {x : SupplyOf} {d : ResourceDescriptor} (h : checkSupply s.definition? x = .ok d) : s.definition? x.resourceId = some d := by
  unfold checkSupply at h
  split at h
  · cases h
  · rename_i y hy
    simp only [bind_ok, Except.ok.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact hy

theorem genesis_governed {g : Genesis} {s : LedgerState} (h : genesisState g = .ok s) : Governed s := by
  simp only [genesisState, bind_ok] at h
  obtain ⟨s1, h1, s2, h2, s3, h3, h4⟩ := h
  have k1 : Governed s1 := steps_invariant Governed (fun s p t _ k e => by
    simp only [startProgram, bind_ok, Except.ok.injEq] at e
    obtain ⟨_, _, rfl⟩ := e
    exact ⟨k.described, k.within⟩) ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩ h1
  have kt : Governed s2 := steps_invariant Governed (fun s x t _ k e => by
    simp only [startThing, bind_ok, Except.ok.injEq] at e
    obtain ⟨_, _, _, _, rfl⟩ := e
    exact ⟨k.described, k.within⟩) k1 h2
  have k2 : Governed s3 := steps_invariant Governed (fun s d t _ k e => by
    simp only [startResource, bind_ok, Except.ok.injEq] at e
    obtain ⟨_, checked, _, _, rfl⟩ := e
    refine ⟨fun x hx => ?_, fun r x hx m hm => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact checked
      · exact k.described x hx
    · by_cases same : d.resourceId = r
      · simp [LedgerState.supplyRecord, supplyOf, same]
      · have := k.within r x (by simpa [LedgerState.definition?, same] using hx) m hm
        simpa [LedgerState.supplyRecord, supplyOf, same] using this) kt h3
  exact steps_invariant Governed (fun s w t _ k e => by
    simp only [startAccount, bind_ok, require_ok, Except.ok.injEq] at e
    obtain ⟨d, defined, _, _, _, ⟨_, most⟩, rfl⟩ := e
    refine ⟨k.described, fun r x hx m hm => ?_⟩
    by_cases same : w.supply.resourceId = r
    · subst same
      cases (defined_as defined).symm.trans hx
      simpa [LedgerState.supplyRecord, supplyOf] using most m hm
    · have other : ∀ y : SupplyRecord, y.resourceId = w.supply.resourceId → supplyOf (y :: s.supply.filter (·.resourceId ≠ w.supply.resourceId)) r = supplyOf s.supply r := by
        intro y hy
        simp only [supplyOf, List.find?_cons, hy, same, decide_false, List.find?_filter]
        refine find_congr fun y _ => ?_
        by_cases e : y.resourceId = r
        · simp [e, Ne.symm same]
        · simp [e]
      show ((supplyOf (_ :: _) r).getD _).circulating ≤ _
      rw [other _ rfl]
      exact k.within r x hx m hm) k2 h4

theorem start_governed {p : Place} {raw : ByteArray} {s : LedgerState} (h : startLedger p raw = .ok s) : Governed s := by
  simp only [startLedger, bind_ok] at h
  obtain ⟨_, _, h⟩ := h
  exact genesis_governed h

/-- **There is never more of an asset than its definition lets there be**, in whatever a ledger comes to. -/
theorem never_too_much {p : Place} {raw : ByteArray} {s t : LedgerState} (start : startLedger p raw = .ok s) {txs : List Step} (run : Run s txs os t)
    {r : ResourceId} {d : ResourceDescriptor} (known : t.definition? r = some d) {m : U256} (most : d.maxSupply = some m) :
    (t.supplyRecord r).circulating ≤ m.val :=
  (governed_run run (start_governed start)).within r d known m most

end ChronologLedger

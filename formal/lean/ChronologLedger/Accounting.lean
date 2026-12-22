import ChronologLedger.Conservation
import ChronologLedger.Order

/-!
# What stage 4 proves about a balance

Lemmas about `checkConservation` alone: no state, no predicate. For every resource the amounts on
the two sides are equal and below 2^256, the units on the two sides are the same with none twice, no
unit is minted twice or again, and the supply records move by exactly what was minted and burned.
-/

namespace ChronologLedger

section sums
variable (r : ResourceId)

theorem amountOf_append (a b : List ResourceEntry) : amountOf r (a ++ b) = amountOf r a + amountOf r b := by
  simp [amountOf]
theorem unitsOf_append (a b : List ResourceEntry) : unitsOf r (a ++ b) = unitsOf r a ++ unitsOf r b := by
  simp [unitsOf]
theorem quantityOf_append (a b : List ResourceEntry) : quantityOf r (a ++ b) = quantityOf r a + quantityOf r b := by
  simp [quantityOf]

theorem amountOf_perm {a b : List ResourceEntry} (h : a.Perm b) : amountOf r a = amountOf r b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [amountOf, List.map_cons, List.sum_cons] at ih ⊢; omega
  | swap x y l => simp only [amountOf, List.map_cons, List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem unitsOf_perm {a b : List ResourceEntry} (h : a.Perm b) : (unitsOf r a).Perm (unitsOf r b) :=
  h.flatMap_right _

/-- An entry holds an amount or units, so its quantity is the two together. -/
theorem quantityOf_eq (es : List ResourceEntry) : quantityOf r es = amountOf r es + (unitsOf r es).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [quantityOf, amountOf, unitsOf, List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih]
    by_cases h : e.resourceId = r
    · cases hh : e.holding <;> simp [h, ResourceEntry.quantity, ResourceEntry.unitIds, hh] <;> omega
    · simp [h]

theorem absent_amount {es : List ResourceEntry} (h : ∀ e ∈ es, e.resourceId ≠ r) : amountOf r es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [amountOf, List.map_cons, List.sum_cons] at this ⊢
    simp [h e List.mem_cons_self, this]

theorem absent_units {es : List ResourceEntry} (h : ∀ e ∈ es, e.resourceId ≠ r) : unitsOf r es = [] := by
  simp only [unitsOf, List.flatMap_eq_nil_iff]
  intro e he
  simp [h e he]

theorem mem_unitsOf {es : List ResourceEntry} {u : Digest32} :
    u ∈ unitsOf r es ↔ ∃ e ∈ es, e.resourceId = r ∧ u ∈ e.unitIds := by
  simp only [unitsOf, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hu⟩
    by_cases h : e.resourceId = r
    · exact ⟨e, he, h, by simpa [h] using hu⟩
    · simp [h] at hu
  · rintro ⟨e, he, h, hu⟩
    exact ⟨e, he, by simpa [h] using hu⟩
end sums

/-- A side that no sum overflows and no unit repeats in. -/
def Sound (side : List ResourceEntry) : Prop := ∀ r, amountOf r side < 2^256 ∧ (unitsOf r side).Nodup

theorem sound_nil : Sound [] := fun _ => ⟨by simp [amountOf], by simp [unitsOf]⟩

theorem addSide_ok {side next : List ResourceEntry} {e : ResourceEntry} (h : addSide side e = .ok next) :
    next = side ++ [e] ∧ (Sound side → Sound next) := by
  simp only [addSide, bind_ok, require_ok, Except.ok.injEq] at h
  obtain ⟨_, small, _, ⟨nodup, fresh⟩, rfl⟩ := h
  refine ⟨rfl, fun sound r => ?_⟩
  rw [amountOf_append, unitsOf_append]
  by_cases hr : e.resourceId = r
  · subst hr
    refine ⟨small, List.nodup_append.mpr ⟨(sound _).2, by simpa [unitsOf] using nodup, ?_⟩⟩
    intro a ha b hb same
    have hb' : b ∈ e.unitIds := by simpa [unitsOf] using hb
    exact fresh b hb' (same ▸ ha)
  · have none : ∀ x ∈ [e], x.resourceId ≠ r := by simpa using hr
    rw [absent_amount r none, absent_units r none]
    simpa using sound r

theorem addSides_ok {side next : List ResourceEntry} {es : List ResourceEntry} (h : steps addSide side es = .ok next) :
    next = side ++ es ∧ (Sound side → Sound next) := by
  induction es generalizing side with
  | nil => simp only [steps, Except.ok.injEq] at h; subst h; simp
  | cons e es ih =>
    simp only [steps, bind_ok] at h
    obtain ⟨m, hm, rest⟩ := h
    obtain ⟨rfl, s1⟩ := addSide_ok hm
    obtain ⟨rfl, s2⟩ := ih rest
    exact ⟨by simp, fun s => s2 (s1 s)⟩

/-! ## Deltas -/

def mintsOf (ds : List ResourceDelta) : List ResourceEntry := (ds.filter (·.mint)).map (·.entry)
def burnsOf (ds : List ResourceDelta) : List ResourceEntry := (ds.filter (!·.mint)).map (·.entry)
/-- Every `(resource, unit)` in a list of entries. -/
def unitKeys (es : List ResourceEntry) : List (ResourceId × Digest32) :=
  es.flatMap fun e => e.unitIds.map (e.resourceId, ·)

theorem mem_unitKeys {es : List ResourceEntry} {r : ResourceId} {u : Digest32} :
    (r, u) ∈ unitKeys es ↔ u ∈ unitsOf r es := by
  simp only [unitKeys, List.mem_flatMap, List.mem_map, Prod.mk.injEq, mem_unitsOf]
  constructor
  · rintro ⟨e, he, x, hx, h, rfl⟩
    exact ⟨e, he, h, hx⟩
  · rintro ⟨e, he, h, hu⟩
    exact ⟨e, he, u, hu, h, rfl⟩

theorem takeOuts_ok {l : Ledgered} : ∀ {ws : List Withdrawal} {side next : List ResourceEntry},
    steps (takeOut l) side ws = .ok next → next = side ++ ws.map (·.entry) ∧ (Sound side → Sound next)
  | [], side, next, h => by simp only [steps, Except.ok.injEq] at h; subst h; simp
  | w :: ws, side, next, h => by
    simp only [steps, bind_ok, takeOut] at h
    obtain ⟨m, ⟨_, _, hm⟩, rest⟩ := h
    obtain ⟨rfl, s1⟩ := addSide_ok hm
    obtain ⟨rfl, s2⟩ := takeOuts_ok rest
    exact ⟨by simp, fun s => s2 (s1 s)⟩

theorem supplyOf_put (records : List SupplyRecord) (s : SupplyRecord) (r : ResourceId) :
    supplyOf (putSupply records s) r = if s.resourceId = r then some s else supplyOf records r := by
  induction records with
  | nil => simp [putSupply, supplyOf, List.find?_cons]; split <;> simp_all
  | cons x xs ih =>
    simp only [supplyOf] at ih
    simp only [putSupply, supplyOf]
    by_cases h : x.resourceId = s.resourceId
    · by_cases hr : s.resourceId = r <;> simp [h, hr]
    · by_cases hr : s.resourceId = r
      · have : x.resourceId ≠ r := fun e => h (e.trans hr.symm)
        rw [ite_eq_right h, List.find?_cons_of_neg (by simpa using this), ih, ite_eq_left hr, ite_eq_left hr]
      · rw [ite_eq_right h, List.find?_cons, List.find?_cons, ih, ite_eq_right hr, ite_eq_right hr]

/-- How far a run of deltas has come from the balance it started at. -/
structure Moved (l : Ledgered) (start a : Balance) (ds : List ResourceDelta) : Prop where
  left : a.left = start.left ++ mintsOf ds
  right : a.right = start.right ++ burnsOf ds
  minted : a.minted = start.minted ++ unitKeys (mintsOf ds)
  unrecorded : ∀ k ∈ unitKeys (mintsOf ds), k ∉ l.units
  known : ∀ d ∈ ds, (l.definitions d.entry.resourceId).isSome = true
  named : ∀ d ∈ ds, (supplyOf a.supply d.entry.resourceId).isSome = true
  kept : ∀ r, (supplyOf start.supply r).isSome = true → (supplyOf a.supply r).isSome = true
  onlyNamed : ∀ r, (supplyOf a.supply r).isSome = true →
    (supplyOf start.supply r).isSome = true ∨ ∃ d ∈ ds, d.entry.resourceId = r
  mintedTotal : ∀ r, (currentSupply l a.supply r).totalMinted =
    (currentSupply l start.supply r).totalMinted + quantityOf r (mintsOf ds)
  burnedTotal : ∀ r, (currentSupply l a.supply r).totalBurned =
    (currentSupply l start.supply r).totalBurned + quantityOf r (burnsOf ds)

theorem checkEntries_known {defs : Definitions} {e : ResourceEntry} (h : checkEntries defs [e] = .ok ()) :
    (defs e.resourceId).isSome = true := by
  have h := each_ok.mp h (none, e) (by simp)
  simp only [checkEntry, bind_ok] at h
  obtain ⟨_, _, _, _, h⟩ := h
  cases hd : defs e.resourceId with
  | none => simp [hd] at h
  | some d => rfl

private theorem quantity_single (r : ResourceId) (e : ResourceEntry) :
    quantityOf r [e] = if e.resourceId = r then e.quantity else 0 := by simp [quantityOf]

theorem applyDelta_ok {l : Ledgered} {b : IntentBody} {a z : Balance} {d : ResourceDelta} (h : applyDelta l b a d = .ok z) :
    Moved l a z [d] ∧ (Sound a.left → Sound z.left) ∧ (Sound a.right → Sound z.right) := by
  simp only [applyDelta, bind_ok, require_ok] at h
  obtain ⟨_, entries, _, _, h⟩ := h
  have known := checkEntries_known entries
  cases hm : d.mint with
  | true =>
    simp only [hm, ↓reduceIte, bind_ok, require_ok, pure_ok, Except.ok.injEq] at h
    obtain ⟨_, _, _, fresh, left, hl, rfl⟩ := h
    obtain ⟨rfl, sound⟩ := addSide_ok hl
    refine ⟨⟨by simp [mintsOf, hm], by simp [burnsOf, hm], by simp [mintsOf, hm, unitKeys], ?_, by simpa using known,
      by simp [supplyOf_put], ?_, ?_, ?_, ?_⟩, sound, id⟩
    · intro k hk
      simp only [mintsOf, hm, List.filter_cons, List.filter_nil, ↓reduceIte, List.map_cons, List.map_nil, unitKeys,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at hk
      obtain ⟨u, hu, rfl⟩ := hk
      exact fresh u hu
    · intro r hr
      rw [supplyOf_put]
      split <;> simp_all
    · intro r hr
      rw [supplyOf_put] at hr
      split at hr
      · exact .inr ⟨d, by simp, by assumption⟩
      · exact .inl hr
    · intro r
      simp only [currentSupply, supplyOf_put, mintsOf, hm, List.filter_cons, List.filter_nil, ↓reduceIte, List.map_cons,
        List.map_nil, quantity_single]
      by_cases hr : d.entry.resourceId = r
      · subst hr; simp
      · simp [hr]
    · intro r
      simp only [currentSupply, supplyOf_put]
      by_cases hr : d.entry.resourceId = r
      · subst hr; simp [burnsOf, hm, quantityOf]
      · simp [burnsOf, hm, hr, quantityOf]
  | false =>
    simp only [hm, Bool.false_eq_true, ↓reduceIte, bind_ok, require_ok, pure_ok, Except.ok.injEq] at h
    obtain ⟨_, _, right, hrr, rfl⟩ := h
    obtain ⟨rfl, sound⟩ := addSide_ok hrr
    refine ⟨⟨by simp [mintsOf, hm], by simp [burnsOf, hm], by simp [mintsOf, hm, unitKeys], by simp [mintsOf, hm, unitKeys],
      by simpa using known, by simp [supplyOf_put], ?_, ?_, ?_, ?_⟩, id, sound⟩
    · intro r hr
      rw [supplyOf_put]
      split <;> simp_all
    · intro r hr
      rw [supplyOf_put] at hr
      split at hr
      · exact .inr ⟨d, by simp, by assumption⟩
      · exact .inl hr
    · intro r
      simp only [currentSupply, supplyOf_put]
      by_cases hr : d.entry.resourceId = r
      · subst hr; simp [mintsOf, hm, quantityOf]
      · simp [mintsOf, hm, hr, quantityOf]
    · intro r
      simp only [currentSupply, supplyOf_put, burnsOf, hm, List.filter_cons, List.filter_nil, Bool.not_false, ↓reduceIte,
        List.map_cons, List.map_nil, quantity_single]
      by_cases hr : d.entry.resourceId = r
      · subst hr; simp
      · simp [hr]

private theorem mintsOf_cons (d : ResourceDelta) (ds : List ResourceDelta) : mintsOf (d :: ds) = mintsOf [d] ++ mintsOf ds := by
  cases h : d.mint <;> simp [mintsOf, h]
private theorem burnsOf_cons (d : ResourceDelta) (ds : List ResourceDelta) : burnsOf (d :: ds) = burnsOf [d] ++ burnsOf ds := by
  cases h : d.mint <;> simp [burnsOf, h]
private theorem unitKeys_append (a b : List ResourceEntry) : unitKeys (a ++ b) = unitKeys a ++ unitKeys b := by
  simp [unitKeys]

theorem applyDeltas_ok {l : Ledgered} {b : IntentBody} : ∀ {ds : List ResourceDelta} {a z : Balance},
    steps (applyDelta l b) a ds = .ok z →
    Moved l a z ds ∧ (Sound a.left → Sound z.left) ∧ (Sound a.right → Sound z.right)
  | [], a, z, h => by
    simp only [steps, Except.ok.injEq] at h
    subst h
    exact ⟨⟨by simp [mintsOf], by simp [burnsOf], by simp [mintsOf, unitKeys], by simp [mintsOf, unitKeys], by simp, by simp,
      fun _ => id, fun _ => .inl, by simp [mintsOf, quantityOf], by simp [burnsOf, quantityOf]⟩, id, id⟩
  | d :: ds, a, z, h => by
    simp only [steps, bind_ok] at h
    obtain ⟨m, hm, rest⟩ := h
    obtain ⟨one, l1, r1⟩ := applyDelta_ok hm
    obtain ⟨more, l2, r2⟩ := applyDeltas_ok rest
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, fun r hr => more.kept r (one.kept r hr), ?_, fun r => ?_, fun r => ?_⟩, l2 ∘ l1, r2 ∘ r1⟩
    · rw [more.left, one.left, mintsOf_cons d ds, List.append_assoc]
    · rw [more.right, one.right, burnsOf_cons d ds, List.append_assoc]
    · rw [more.minted, one.minted, mintsOf_cons d ds, unitKeys_append, List.append_assoc]
    · intro k hk
      rw [mintsOf_cons, unitKeys_append, List.mem_append] at hk
      exact hk.elim (one.unrecorded k) (more.unrecorded k)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact one.known x (by simp)
      · exact more.known x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact more.kept _ (one.named x (by simp))
      · exact more.named x hx
    · intro r hr
      rcases more.onlyNamed r hr with h | ⟨x, hx, e⟩
      · rcases one.onlyNamed r h with h | ⟨x, hx, e⟩
        · exact .inl h
        · exact .inr ⟨x, by simp_all, e⟩
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, e⟩
    · rw [more.mintedTotal, one.mintedTotal, mintsOf_cons d ds, quantityOf_append, Nat.add_assoc]
    · rw [more.burnedTotal, one.burnedTotal, burnsOf_cons d ds, quantityOf_append, Nat.add_assoc]

/-! ## The whole of stage 4 -/

theorem balanced_all {left right : List ResourceEntry} (h : Balanced left right) (r : ResourceId) :
    amountOf r left = amountOf r right ∧ (unitsOf r left).Perm (unitsOf r right) := by
  by_cases hr : ∃ e ∈ left ++ right, e.resourceId = r
  · obtain ⟨e, he, rfl⟩ := hr
    refine ⟨(h e he).1, List.perm_iff_count.mpr fun u => ?_⟩
    by_cases hu : u ∈ unitsOf e.resourceId (left ++ right)
    · obtain ⟨x, hx, hxr, hxu⟩ := (mem_unitsOf _).mp hu
      have := (h x hx).2 u hxu
      rwa [hxr] at this
    · rw [unitsOf_append, List.mem_append, not_or] at hu
      rw [List.count_eq_zero.mpr hu.1, List.count_eq_zero.mpr hu.2]
  · have none : ∀ e ∈ left ++ right, e.resourceId ≠ r := fun e he c => hr ⟨e, he, c⟩
    have nl : ∀ e ∈ left, e.resourceId ≠ r := fun e he => none e (List.mem_append_left _ he)
    have nr : ∀ e ∈ right, e.resourceId ≠ r := fun e he => none e (List.mem_append_right _ he)
    simp [absent_amount r nl, absent_amount r nr, absent_units r nl, absent_units r nr]

/-- An object's entries name each resource once. -/
theorem checkEntries_nodup {defs : Definitions} {es : List ResourceEntry} (h : checkEntries defs es = .ok ()) :
    (es.map (·.resourceId)).Nodup := by
  have chain : ∀ (p : Option ResourceEntry) (es : List ResourceEntry),
      (∀ x ∈ (p :: es.map some).zip es, checkEntry defs x.1 x.2 = .ok ()) →
      (∀ q ∈ p, ∀ e ∈ es.head?, bytesLT q.resourceId e.resourceId = true) ∧ sortedIds (es.map (·.resourceId)) := by
    intro p es
    induction es generalizing p with
    | nil => intro _; exact ⟨by simp, rfl⟩
    | cons e es ih =>
      intro all
      have one := all (p, e) (by simp)
      simp only [checkEntry, bind_ok, require_ok] at one
      obtain ⟨_, _, _, lt, _⟩ := one
      obtain ⟨next, sorted⟩ := ih (some e) fun x hx => all x (by
        rw [List.map_cons, List.zip_cons_cons]; exact List.mem_cons_of_mem _ hx)
      refine ⟨fun q hq x hx => by simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; exact hx ▸ lt q hq, ?_⟩
      cases es with
      | nil => simp [sortedIds, strictlySorted]
      | cons f fs =>
        have := next e rfl f (by simp)
        simp only [sortedIds, List.map_cons, strictlySorted, List.zip_cons_cons, List.tail_cons, List.all_cons, this, Bool.true_and] at sorted ⊢
        exact sorted
  exact sortedIds_nodup (chain none es (each_ok.mp h)).2

/-- What an accepted stage 4 says of what came in, what went out and the supply. -/
structure Conserves (l : Ledgered) (b : IntentBody) (consumed created : List ResourceEntry) (z : Balance) : Prop where
  /-- Fungible: consumed plus minted is created plus burned, and nothing wrapped around. -/
  amounts : ∀ r, amountOf r consumed + amountOf r (mintsOf b.resourceDeltas) =
    amountOf r created + amountOf r (burnsOf b.resourceDeltas) ∧
    amountOf r consumed + amountOf r (mintsOf b.resourceDeltas) < 2^256
  /-- Non-fungible: the same units on both sides, none twice. -/
  units : ∀ r, (unitsOf r consumed ++ unitsOf r (mintsOf b.resourceDeltas)).Perm
    (unitsOf r created ++ unitsOf r (burnsOf b.resourceDeltas)) ∧
    (unitsOf r consumed ++ unitsOf r (mintsOf b.resourceDeltas)).Nodup
  minted : z.minted = unitKeys (mintsOf b.resourceDeltas)
  unrecorded : ∀ k ∈ z.minted, k ∉ l.units
  /-- Every changed record is the old one plus what was minted and burned, within the cap. -/
  supply : ∀ r s, supplyOf z.supply r = some s →
    let old := currentSupply l (b.definitions.map fun d => { resourceId := d.resourceId }) r
    s.totalMinted = old.totalMinted + quantityOf r (mintsOf b.resourceDeltas) ∧
    s.totalBurned = old.totalBurned + quantityOf r (burnsOf b.resourceDeltas) ∧
    s.totalBurned + s.circulating = s.totalMinted ∧
    ∀ d ∈ l.definitions r, ∀ m ∈ d.maxSupply, s.circulating ≤ m.val
  /-- A record not written had nothing minted or burned, and is not a new definition's. -/
  unchanged : ∀ r, supplyOf z.supply r = none →
    quantityOf r (mintsOf b.resourceDeltas) = 0 ∧ quantityOf r (burnsOf b.resourceDeltas) = 0 ∧
    ∀ d ∈ b.definitions, d.resourceId ≠ r
  /-- Each output names a resource once. -/
  entries : ∀ o ∈ b.proposedOutputs, (o.resources.map (·.resourceId)).Nodup
  written : ∀ r, (supplyOf z.supply r).isSome = true →
    (∃ d ∈ b.definitions, d.resourceId = r) ∨ (l.definitions r).isSome = true

theorem closeSupply_ok {defs : Definitions} {s z : SupplyRecord} (h : closeSupply defs s = .ok z) :
    z.resourceId = s.resourceId ∧ z.totalMinted = s.totalMinted ∧ z.totalBurned = s.totalBurned ∧
    z.totalBurned + z.circulating = z.totalMinted ∧ ∀ d ∈ defs s.resourceId, ∀ m ∈ d.maxSupply, z.circulating ≤ m.val := by
  simp only [closeSupply, bind_ok, require_ok, pure_ok, Except.ok.injEq] at h
  obtain ⟨_, le, _, cap, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, by simp only; omega, cap⟩

/-- Closing keeps every record under its resource. -/
theorem supplyOf_close {defs : Definitions} (r : ResourceId) : ∀ {xs ys : List SupplyRecord},
    collect (closeSupply defs) xs = .ok ys →
    (supplyOf xs r = none ∧ supplyOf ys r = none) ∨
    ∃ x y, supplyOf xs r = some x ∧ supplyOf ys r = some y ∧ closeSupply defs x = .ok y
  | [], ys, h => by simp only [collect, Except.ok.injEq] at h; subst h; simp [supplyOf]
  | x :: xs, ys, h => by
    simp only [collect, bind_ok, Except.ok.injEq] at h
    obtain ⟨y, hy, rest, hr, rfl⟩ := h
    have id := (closeSupply_ok hy).1
    by_cases hx : x.resourceId = r
    · exact .inr ⟨x, y, by simp [supplyOf, hx], by simp [supplyOf, id, hx], hy⟩
    · have := supplyOf_close r hr
      simpa [supplyOf, List.find?_cons, hx, id] using this

private theorem supplyOf_id {xs : List SupplyRecord} {r : ResourceId} {s : SupplyRecord} (h : supplyOf xs r = some s) :
    s.resourceId = r := by simpa using List.find?_some h

private theorem quantity_absent {r : ResourceId} {es : List ResourceEntry} (h : ∀ e ∈ es, e.resourceId ≠ r) :
    quantityOf r es = 0 := by rw [quantityOf_eq, absent_amount r h, absent_units r h]; rfl

theorem checkConservation_ok {l : Ledgered} {b : IntentBody} {inputs : List VersionedObject} {z : Balance}
    (h : checkConservation l b inputs = .ok z) :
    Conserves l b (inputs.flatMap (·.resources) ++ b.withdrawals.map (·.entry)) (b.proposedOutputs.flatMap (·.resources)) z := by
  simp only [checkConservation, bind_ok, require_ok, pure_ok, Except.ok.injEq] at h
  obtain ⟨_, _, _, checked, consumed, hl, left, hw, right, hr, a, ha, supply, hs, _, balanced, rfl⟩ := h
  obtain ⟨rfl, sl⟩ := addSides_ok hl
  obtain ⟨rfl, sw⟩ := takeOuts_ok hw
  obtain ⟨rfl, _⟩ := addSides_ok hr
  obtain ⟨moved, soundLeft, _⟩ := applyDeltas_ok ha
  have sound := soundLeft (sw (sl sound_nil))
  have hleft := moved.left
  have hright := moved.right
  simp only [List.nil_append] at hleft hright
  generalize inputs.flatMap (·.resources) ++ b.withdrawals.map (·.entry) = consumed at hleft ⊢
  refine ⟨fun r => ?_, fun r => ?_, by simpa using moved.minted, ?_, fun r s hsr => ?_, fun r hnone => ?_,
    fun o ho => checkEntries_nodup (each_ok.mp checked o ho), fun r hsome => ?_⟩
  · have eq := (balanced_all balanced r).1
    have small := (sound r).1
    rw [hleft, amountOf_append] at small
    rw [hleft, hright, amountOf_append, amountOf_append] at eq
    exact ⟨eq, small⟩
  · have eq := (balanced_all balanced r).2
    have nodup := (sound r).2
    rw [hleft, unitsOf_append] at nodup
    rw [hleft, hright, unitsOf_append, unitsOf_append] at eq
    exact ⟨eq, nodup⟩
  · intro k hk
    have : k ∈ unitKeys (mintsOf b.resourceDeltas) := by simpa [moved.minted] using hk
    exact moved.unrecorded k this
  · rcases supplyOf_close r hs with ⟨_, none⟩ | ⟨x, y, hx, hy, close⟩
    · simp [none] at hsr
    · obtain rfl : y = s := by simpa [hy] using hsr
      obtain ⟨_, m, bn, circ, cap⟩ := closeSupply_ok close
      have cur : currentSupply l a.supply r = x := by simp [currentSupply, hx]
      have tm := moved.mintedTotal r
      have tb := moved.burnedTotal r
      rw [cur] at tm tb
      exact ⟨m.trans tm, bn.trans tb, circ, by rw [supplyOf_id hx] at cap; exact cap⟩
  · rcases supplyOf_close r hs with ⟨none, _⟩ | ⟨x, y, _, hy, _⟩
    · have noDelta : ∀ d ∈ b.resourceDeltas, d.entry.resourceId ≠ r := by
        intro d hd e
        have := moved.named d hd
        rw [e, none] at this
        simp at this
      refine ⟨quantity_absent ?_, quantity_absent ?_, ?_⟩
      · intro e he
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
        exact noDelta d (List.mem_filter.mp hd).1
      · intro e he
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
        exact noDelta d (List.mem_filter.mp hd).1
      · intro d hd e
        have some : (supplyOf (b.definitions.map fun d => ({ resourceId := d.resourceId } : SupplyRecord)) r).isSome = true := by
          simp only [supplyOf, List.find?_isSome, List.mem_map]
          exact ⟨_, ⟨d, hd, rfl⟩, by simpa using e⟩
        have := moved.kept r some
        rw [none] at this
        simp at this
    · simp [hy] at hnone
  · rcases supplyOf_close r hs with ⟨_, none⟩ | ⟨x, y, hx, _, _⟩
    · simp [none] at hsome
    · rcases moved.onlyNamed r (by simp [hx]) with h | ⟨d, hd, rfl⟩
      · simp only [supplyOf, List.find?_isSome, List.mem_map] at h
        obtain ⟨_, ⟨d, hd, rfl⟩, e⟩ := h
        exact .inl ⟨d, hd, by simpa using e⟩
      · exact .inr (moved.known d hd)

end ChronologLedger

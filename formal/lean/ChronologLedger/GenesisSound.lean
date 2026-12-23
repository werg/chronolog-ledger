import ChronologLedger.GrantHistory
import ChronologLedger.GenesisForm

/-!
# What a ledger starts from satisfies the invariants (`Genesis.lean`)
-/

namespace ChronologLedger

open CRL (Program)

/-- That what a state can have some of goes by different names: a hash of each definition, and one of each unit. -/
def Apart (s : LedgerState) : Prop := ∀ x y, s.known x → s.known y → assetOf x.what = assetOf y.what → x = y

private structure Starts (s : LedgerState) : Prop where
  good : Good s
  bounded : Bounded s
  unburned : ∀ r, (s.supplyRecord r).totalBurned = 0

/-- What is known stays known, so names that differ in the end differed before. -/
private theorem apart_before {s t : LedgerState} (grows : ∀ y, s.known y → t.known y) (apart : Apart t) : Apart s :=
  fun x y hx hy => apart x y (grows x hx) (grows y hy)

private theorem startProgram_ok {s t : LedgerState} {p : Program} (h : startProgram s p = .ok t) :
    (∀ y, s.known y → t.known y) ∧ (Starts s → Starts t) := by
  simp only [startProgram, bind_ok, Except.ok.injEq] at h
  obtain ⟨_, _, rfl⟩ := h
  exact ⟨fun _ h => h, fun ⟨g, b, u⟩ => ⟨⟨g.ids, g.accounts, g.laid, g.lies, g.units, g.supply⟩, b, u⟩⟩

private theorem startResource_ok {s t : LedgerState} {d : ResourceDescriptor} (h : startResource s d = .ok t) :
    (∀ y, s.known y → t.known y) ∧ (Apart t → Starts s → Starts t) := by
  simp only [startResource, bind_ok, require_ok, Except.ok.injEq] at h
  obtain ⟨_, _, _, new, _, _, rfl⟩ := h
  have grows : ∀ y, s.known y → LedgerState.known { s with definitions := d :: s.definitions, supply := { resourceId := d.resourceId } :: s.supply } y :=
    fun y ⟨⟨x, hx, e⟩, m⟩ => ⟨⟨x, List.mem_cons_of_mem _ hx, e⟩, m⟩
  refine ⟨grows, fun apart ⟨good, bounded, unburned⟩ => ?_⟩
  -- Nothing was there of what is defined only now
  have empty : s.held (s.partOf d.resourceId) = 0 := held_none good.lies fun y hy => by
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨z, ⟨⟨x, hx, e, _⟩, _⟩, e', _⟩ := partOf_is.mp h
    exact new x hx (e.trans e')
  have same : ∀ r, (LedgerState.supplyRecord { s with definitions := d :: s.definitions, supply := { resourceId := d.resourceId } :: s.supply } r).totalBurned = (s.supplyRecord r).totalBurned ∧
      (LedgerState.supplyRecord { s with definitions := d :: s.definitions, supply := { resourceId := d.resourceId } :: s.supply } r).circulating = (s.supplyRecord r).circulating ∧
      (LedgerState.supplyRecord { s with definitions := d :: s.definitions, supply := { resourceId := d.resourceId } :: s.supply } r).totalMinted = (s.supplyRecord r).totalMinted := by
    intro r
    by_cases h : d.resourceId = r
    · subst h
      obtain ⟨one, _, three⟩ := good.supply d.resourceId
      rw [empty] at three
      rw [unburned, three] at one
      rw [unburned, three, ← one]
      simp [LedgerState.supplyRecord, supplyOf]
    · simp [LedgerState.supplyRecord, supplyOf, h]
  refine ⟨⟨good.ids, good.accounts, good.laid, ⟨fun x hx => ?_, fun x hx => ?_⟩, fun y hy hu => ?_, fun r => ?_⟩, bounded, fun r => (same r).1.trans (unburned r)⟩
  · obtain ⟨y, hy, e⟩ := good.lies.1 x hx; exact ⟨y, grows y hy, e⟩
  · obtain ⟨y, hy, e⟩ := good.lies.2 x hx; exact ⟨y, grows y hy, e⟩
  · show s.held _ ≤ 1
    by_cases k : s.known y
    · exact good.units y k hu
    · rw [held_none good.lies fun z hz => ?_]
      · exact Nat.zero_le _
      · simp only [only, decide_eq_false_iff_not]
        exact fun e => k (apart z y (grows z hz) hy e ▸ hz)
  · obtain ⟨one, two, three⟩ := good.supply r
    obtain ⟨b, c, m⟩ := same r
    rw [b, c, m]
    refine ⟨one, two, three.trans ?_⟩
    show s.held _ = s.held _
    refine held_congr good.lies fun y hy => ?_
    rw [Bool.eq_iff_iff, partOf_is, partOf_is]
    constructor
    · rintro ⟨z, hz, e⟩; exact ⟨z, grows z hz, e⟩
    · rintro ⟨z, hz, e, e'⟩
      have := apart z y hz (grows y hy) e'
      subst this; exact ⟨z, hy, e, rfl⟩

private theorem supplyOf_put (l : List SupplyRecord) (x : SupplyRecord) (r : ResourceId) :
    supplyOf (x :: l.filter (·.resourceId ≠ x.resourceId)) r = if x.resourceId = r then some x else supplyOf l r := by
  by_cases h : x.resourceId = r
  · simp [supplyOf, h]
  · rw [supplyOf, List.find?_cons_of_neg (by simpa using h), List.find?_filter, ite_eq_right h]
    refine find_congr fun y _ => ?_
    by_cases hy : y.resourceId = r
    · simp [hy, Ne.symm h]
    · simp [hy]

private theorem look_append {κ α : Type} [DecidableEq κ] (x : Option (κ × α)) (l : List (κ × α)) (k : κ) :
    (look (x.toList ++ l) k).isSome = true ↔ (∃ v, x = some (k, v)) ∨ (look l k).isSome = true := by
  cases x with
  | none => simp
  | some x =>
    obtain ⟨j, v⟩ := x
    by_cases h : j = k <;> simp [look, h]

private theorem startAccount_ok {tx : Digest32} {s t : LedgerState} {w : StartAccount} (h : startAccount tx s w = .ok t) :
    (∀ y, s.known y → t.known y) ∧ (Apart t → Starts s → Starts t) := by
  simp only [startAccount, bind_ok, require_ok, Except.ok.injEq] at h
  obtain ⟨d, defined, _, isNew, _, ⟨small, _⟩, rfl⟩ := h
  let r := w.supply.resourceId
  let n := (s.supplyRecord r).circulating + w.amount.val
  let t : LedgerState := { s with
    supply := { resourceId := r, totalMinted := n, circulating := n } :: s.supply.filter (·.resourceId ≠ r)
    marks := (w.supply.unit.map fun u => ((Topic.supply r, Mark.unit u), ({ txId := tx } : Marked))).toList ++ s.marks
    accounts := put s.accounts w.key w.amount.val }
  show (∀ y, s.known y → t.known y) ∧ (Apart t → Starts s → Starts t)
  have marks : ∀ (q : ResourceId) (u : Digest32), (t.marked (.supply q) (.unit u)).isSome = true ↔ (q = r ∧ w.supply.unit = some u) ∨ (s.marked (.supply q) (.unit u)).isSome = true := by
    intro q u
    show (look (_ ++ s.marks) _).isSome = true ↔ _
    rw [look_append]
    refine or_congr ⟨?_, ?_⟩ Iff.rfl
    · rintro ⟨v, h⟩
      obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq, Topic.supply.injEq, Mark.unit.injEq] at e
      exact ⟨e.1.1.symm, e.1.2 ▸ hx⟩
    · rintro ⟨rfl, h⟩; exact ⟨{ txId := tx }, by rw [h]; rfl⟩
  have grows : ∀ y, s.known y → t.known y := fun y ⟨a, m⟩ => ⟨a, fun u hu => (marks _ _).mpr (.inr (m u hu))⟩
  have mine : t.known w.supply := by
    refine ⟨?_, fun u hu => (marks _ _).mpr (.inl ⟨rfl, hu⟩)⟩
    unfold checkSupply at defined
    split at defined
    · cases defined
    · rename_i x hx
      simp only [bind_ok, require_ok] at defined
      obtain ⟨_, kind, _⟩ := defined
      refine ⟨x, List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx, ?_⟩
      cases hu : w.supply.unit <;> cases hf : x.fungible <;> simp [hu, hf] at kind ⊢
  -- Only what it is of itself is new
  have others : ∀ y, t.known y → y = w.supply ∨ s.known y := by
    rintro y ⟨a, m⟩
    cases hu : y.unit with
    | none => exact .inr ⟨a, fun u h => by rw [hu] at h; cases h⟩
    | some u =>
      rcases (marks _ _).mp (m u hu) with ⟨e, e'⟩ | old
      · left; cases y; cases hw : w.supply; simp_all [r]
      · exact .inr ⟨a, fun v hv => by rw [hu] at hv; cases hv; exact old⟩
  refine ⟨grows, fun apart ⟨good, bounded, unburned⟩ => ?_⟩
  have positive : 0 < w.amount.val := by
    unfold StartAccount.isNew at isNew; split at isNew
    · omega
    · exact isNew.1
  have unknown : ∀ u, w.supply.unit = some u → ¬s.known w.supply := by
    intro u hu k
    have := k.2 u hu
    simp only [StartAccount.isNew, hu] at isNew
    rw [isNew.2] at this; cases this
  have nobody : balanceOf s.accounts w.key = 0 := by
    cases hu : w.supply.unit with
    | none => simp only [StartAccount.isNew, hu] at isNew; simp [balanceOf, isNew.2]
    | some u =>
      refine balance_absent fun h => ?_
      obtain ⟨x, hx, e⟩ := List.mem_map.mp h
      obtain ⟨y, hy, e'⟩ := good.lies.1 x hx
      exact unknown u hu (apart y _ (grows y hy) mine (e'.trans (by rw [e]; rfl)) ▸ hy)
  have is : t.accounts = setBalance s.accounts w.key w.amount.val := by
    rw [setBalance, ite_eq_right (Nat.ne_of_gt positive)]
  have more : ∀ P : Rows.Asset → Bool, t.held P = s.held P + if P (assetOf w.supply.what) then w.amount.val else 0 := by
    intro P
    have := setBalance_sum good.accounts w.key w.amount.val P
    rw [nobody, ite_self] at this
    show inAccounts t.accounts P + inRows s.laid P = _
    rw [is, show assetOf w.supply.what = assetOf w.key.2 from rfl]
    simp only [LedgerState.held]; omega
  have record : ∀ q, t.supplyRecord q = if r = q then { resourceId := r, totalMinted := n, circulating := n } else s.supplyRecord q := by
    intro q
    simp only [LedgerState.supplyRecord]
    rw [show t.supply = _ from rfl, supplyOf_put s.supply { resourceId := r, totalMinted := n, circulating := n }]
    split <;> rfl
  refine ⟨⟨good.ids, is ▸ setBalance_tidy good.accounts _ _, good.laid, ⟨fun x hx => ?_, fun x hx => ?_⟩, fun y hy hu => ?_, fun q => ?_⟩, bounded, fun q => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, mine, rfl⟩
    · obtain ⟨y, hy, e⟩ := good.lies.1 x (List.mem_filter.mp hx).1; exact ⟨y, grows y hy, e⟩
  · obtain ⟨y, hy, e⟩ := good.lies.2 x hx; exact ⟨y, grows y hy, e⟩
  · rw [more]
    rcases others y hy with rfl | old
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hu
      rw [held_none good.lies fun z hz => ?_]
      · simp only [StartAccount.isNew, hu] at isNew
        simp only [only, decide_true, ↓reduceIte]; omega
      · simp only [only, decide_eq_false_iff_not]
        exact fun e => unknown u hu (apart z _ (grows z hz) mine e ▸ hz)
    · have := good.units y old hu
      by_cases e : assetOf w.supply.what = assetOf y.what
      · have := apart _ y mine hy e
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hu
        exact absurd (this ▸ old) (unknown u (this ▸ hu))
      · simp only [only, e, decide_false, Bool.false_eq_true, ↓reduceIte]; exact this
  · obtain ⟨one, two, three⟩ := good.supply q
    have there : t.partOf q (assetOf w.supply.what) = decide (r = q) := by
      by_cases e : r = q
      · rw [partOf_is.mpr ⟨_, mine, e, rfl⟩]; simp [e]
      · rw [decide_eq_false e, Bool.eq_false_iff]
        intro h
        obtain ⟨z, hz, ez, e'⟩ := partOf_is.mp h
        have := apart z _ hz mine e'
        subst this; exact e ez
    have same : s.held (t.partOf q) = s.held (s.partOf q) := held_congr good.lies fun y hy => by
      rw [Bool.eq_iff_iff, partOf_is, partOf_is]
      constructor
      · rintro ⟨z, hz, e, e'⟩
        have := apart z y hz (grows y hy) e'
        subst this; exact ⟨z, hy, e, rfl⟩
      · rintro ⟨z, hz, e⟩; exact ⟨z, grows z hz, e⟩
    rw [more, there, same, record, ← three]
    by_cases e : r = q
    · subst e
      simp only [↓reduceIte, decide_true]
      exact ⟨Nat.zero_add _, small, rfl⟩
    · simp only [e, ↓reduceIte, decide_false, Bool.false_eq_true]
      exact ⟨one, two, rfl⟩
  · rw [record]; split
    · rfl
    · exact unburned q

private theorem startObject_ok {s t : LedgerState} {o : VersionedObject} (h : startObject s o = .ok t) :
    (∀ y, s.known y → t.known y) ∧ (Starts s → Starts t) := by
  simp only [startObject, bind_ok, require_ok, Except.ok.injEq] at h
  obtain ⟨_, ⟨free, _⟩, _, _, _, _, _, _, _, _, _, _, grants, hg, rfl⟩ := h
  refine ⟨fun _ h => h, fun ⟨g, b, u⟩ => ⟨⟨?_, g.accounts, g.laid, g.lies, g.units, g.supply⟩, fun id r hr => ?_, u⟩⟩
  · refine List.nodup_cons.mpr ⟨fun mem => ?_, g.ids⟩
    obtain ⟨x, hx, e⟩ := List.mem_map.mp mem
    simp only [LedgerState.object?, List.find?_eq_none] at free
    exact free x hx (by simpa using e)
  · unfold startGrant at hg
    split at hg
    · cases hg; exact b id r hr
    · simp only [bind_ok, Except.ok.injEq] at hg
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hg
      simp only [look_put] at hr
      split at hr
      · cases hr; exact ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
      · exact b id r hr

/-- What each step keeps, given that the end has it, all of them keep. -/
private theorem steps_starts {α : Type} {f : LedgerState → α → Result LedgerState}
    (one : ∀ {s t : LedgerState} {x : α}, f s x = .ok t → (∀ y, s.known y → t.known y) ∧ (Apart t → Starts s → Starts t)) :
    ∀ {xs : List α} {s t : LedgerState}, steps f s xs = .ok t → (∀ y, s.known y → t.known y) ∧ (Apart t → Starts s → Starts t)
  | [], s, t, h => by simp only [steps, Except.ok.injEq] at h; subst h; exact ⟨fun _ h => h, fun _ h => h⟩
  | x :: xs, s, t, h => by
    simp only [steps, bind_ok] at h
    obtain ⟨m, hm, rest⟩ := h
    obtain ⟨g1, k1⟩ := one hm
    obtain ⟨g2, k2⟩ := steps_starts one rest
    exact ⟨fun y h => g2 y (g1 y h), fun apart start => k2 apart (k1 (apart_before g2 apart) start)⟩

/-- **Every genesis `genesisState` accepts satisfies every hypothesis** of the theorems over runs:
    whatever programs, definitions, balances, objects and capabilities the ledger starts with. -/
theorem genesis_sound {g : Genesis} {s : LedgerState} (h : genesisState g = .ok s) (apart : Apart s) : Good s ∧ Bounded s := by
  simp only [genesisState, bind_ok] at h
  obtain ⟨s1, h1, s2, h2, s3, h3, h4⟩ := h
  obtain ⟨good, bounded⟩ := empty_sound g.logId g.domainId
  obtain ⟨_, k1⟩ := steps_starts (fun h => ⟨(startProgram_ok h).1, fun _ => (startProgram_ok h).2⟩) h1
  obtain ⟨g2, k2⟩ := steps_starts startResource_ok h2
  obtain ⟨g3, k3⟩ := steps_starts startAccount_ok h3
  obtain ⟨g4, k4⟩ := steps_starts (fun h => ⟨(startObject_ok h).1, fun _ => (startObject_ok h).2⟩) h4
  have a3 := apart_before g4 apart
  have a2 := apart_before g3 a3
  have last := k4 apart (k3 a3 (k2 a2 (k1 (apart_before g2 a2) ⟨good, bounded, fun _ => rfl⟩)))
  exact ⟨last.good, last.bounded⟩

/-- Whatever a genesis says, a ledger that starts satisfies every hypothesis of the theorems over runs. -/
theorem start_sound {p : Place} {raw : ByteArray} {s : LedgerState} (h : startLedger p raw = .ok s) (apart : Apart s) :
    Good s ∧ Bounded s := by
  simp only [startLedger, bind_ok] at h
  obtain ⟨⟨g, ps⟩, _, programs, _, h⟩ := h
  exact genesis_sound h apart

end ChronologLedger

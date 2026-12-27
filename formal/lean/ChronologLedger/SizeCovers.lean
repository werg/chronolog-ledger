import ChronologLedger.SizeSound
import ChronologLedger.FreezingSound

/-!
# What a step comes to rests on nothing but the rows its size counts (Spec 07 §7.2)

Whoever is shown a step gets just the rows that are counted (`reached`). So it has to come to the same for them as for the ledger, and nothing that the rules read may be missing in
that list. `outcome_rests_on` says so for every transaction, whether it goes through or not: from two states that have the same in those rows comes the same outcome, with the same code.
-/

namespace ChronologLedger

/-! ## Two states that agree -/

/-- Whether two states have the same in a place. A mark is read with the period that it lies under, so it counts with that. -/
def LedgerState.sameAt (s t : LedgerState) : RowKey → Prop
  | (topic, .balances, r) => ∀ p, topic = .account p → balanceOf s.accounts (p, r) = balanceOf t.accounts (p, r)
  | (topic, .definitions, _) => ∀ r, topic = .asset r → s.definitions.find? (·.resourceId = r) = t.definitions.find? (·.resourceId = r)
  | (topic, .marks, key) | (topic, .marksEven, key) | (topic, .marksOdd, key) => ∀ m : Mark, m.key = key → s.marked topic m = t.marked topic m
  | (topic, .supply, _) => ∀ r, topic = .supply r → supplyOf s.supply r = supplyOf t.supply r
  | (topic, .rows, _) => ∀ id, topic = .row id → s.laid.lookup id = t.laid.lookup id
  | (topic, .state, key) => ∀ p, topic = .account p → look s.said (p, key) = look t.said (p, key)
  | (topic, .programs, _) => ∀ id, topic = .program id → s.programs.lookup id = t.programs.lookup id
  | (topic, .admitted, key) => ∀ id, topic = .admitted id → (key = .empty → look s.admitted id = look t.admitted id) ∧
      ∀ checker, admitCommitKey checker = key → look s.admitCommits (id, checker) = look t.admitCommits (id, checker)
  | (topic, .frozen, _) => ∀ k, topic = frozenTopic k → look s.frozen k = look t.frozen k
  -- What only fees are about, which a ledger that others check takes none of
  | (topic, .seat, _) => ∀ p, topic = .account p → look s.seats p = look t.seats p
  | (topic, .agreed, _) => ∀ p, topic = .account p → look s.agreed p = look t.agreed p
  | (topic, .work, _) => ∀ m, topic = .member m → look s.shares m = look t.shares m

/-- Two states of one ledger that have the same in every row that a transaction can reach. What they have elsewhere is open. -/
structure SameWhere (s t : LedgerState) (b : IntentBody) (tx : Digest32) : Prop where
  log : s.logId = t.logId
  domain : s.domainId = t.domainId
  rows : ∀ k ∈ reached s.sizes b tx, s.sameAt t k

section congruence
variable {α β : Type}
private theorem bind_same {m n : Result α} {f g : α → Result β} (h : m = n) (k : ∀ a, m = .ok a → f a = g a) : (m >>= f) = (n >>= g) := by
  subst h
  cases m with
  | error e => rfl
  | ok a => exact k a rfl
private theorem require_same {p q : Prop} [Decidable p] [Decidable q] {e : String} (h : p ↔ q) : require p e = require q e := by
  unfold require
  by_cases k : p
  · rw [ite_eq_left k, ite_eq_left (h.mp k)]
  · rw [ite_eq_right k, ite_eq_right fun q => k (h.mpr q)]
private theorem each_same {f g : α → Result Unit} : ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → each f xs = each g xs
  | [], _ => rfl
  | x :: _, h => bind_same (h x List.mem_cons_self) fun _ _ => each_same fun y hy => h y (List.mem_cons_of_mem _ hy)
private theorem collect_same {f g : α → Result β} : ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → collect f xs = collect g xs
  | [], _ => rfl
  | x :: xs, h => bind_same (h x List.mem_cons_self) fun _ _ => by rw [collect_same fun y hy => h y (List.mem_cons_of_mem _ hy)]
private theorem numbered {l : List α} {x : α × Nat} (h : x ∈ l.zipIdx) : x.1 ∈ l ∧ l[x.2]? = some x.1 :=
  have at_ := List.mk_mem_zipIdx_iff_getElem?.mp (show (x.1, x.2) ∈ l.zipIdx from h)
  ⟨List.mem_of_getElem? at_, at_⟩
end congruence

/-! ## What the rules read, row by row -/

/-- The assets of which some may be made or destroyed here, and those that begin here. -/
def IntentBody.counted (b : IntentBody) : List ResourceId := b.supplies.map (·.resourceId) ++ b.definitions.map (·.resourceId)

namespace SameWhere
variable {s t : LedgerState} {b : IntentBody} {tx : Digest32} (h : SameWhere s t b tx)
include h

theorem once : s.marked b.once.mark.1 b.once.mark.2 = t.marked b.once.mark.1 b.once.mark.2 := by
  have in_ : ∀ k ∈ markRows (.account b.once.at_) (.once b.once.id), k ∈ reached s.sizes b tx := fun k hk => by simp only [reached, List.mem_append]; simp [hk]
  unfold markRows at in_
  split at in_
  · exact h.rows _ (in_ _ List.mem_cons_self) _ rfl
  · rename_i odd _ _
    have := h.rows _ (in_ _ (List.mem_cons_of_mem _ List.mem_cons_self))
    cases odd <;> exact this _ rfl
theorem unit {x : SupplyOf} (hx : .supply x ∈ b.sources) {u : Digest32} (hu : u ∈ x.unit) : s.marked (.supply x.resourceId) (.unit u) = t.marked (.supply x.resourceId) (.unit u) := by
  have in_ : (.supply x.resourceId, .marks, (Mark.unit u).key) ∈ reached s.sizes b tx := by
    have : (.supply x.resourceId, .marks, (Mark.unit u).key) ∈ b.sources.flatMap (·.reached) :=
      List.mem_flatMap.mpr ⟨_, hx, List.mem_flatMap.mpr ⟨u, by simpa using hu, List.mem_cons_self⟩⟩
    simp only [reached, List.mem_append]; simp [this]
  exact h.rows _ in_ _ rfl
theorem defined {r : ResourceId} (hr : r ∈ b.counted ∨ ∃ f ∈ b.freezes, f.of_.resourceId = r) : s.definitions.find? (·.resourceId = r) = t.definitions.find? (·.resourceId = r) := by
  refine h.rows (.asset r, .definitions, .empty) ?_ r rfl
  simp only [reached, List.mem_append, List.mem_flatMap, supplyRows]
  rcases hr with hr | ⟨f, hf, rfl⟩
  · rcases List.mem_append.mp hr with hr | hr <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    · simp only [or_assoc]; exact .inr (.inl ⟨x, hx, List.mem_cons_self⟩)
    · simp only [or_assoc]; exact .inr (.inr (.inl ⟨x, hx, List.mem_cons_self⟩))
  · simp only [or_assoc]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨f, hf, List.mem_cons_self⟩))))))
theorem supplied {r : ResourceId} (hr : r ∈ b.counted) : supplyOf s.supply r = supplyOf t.supply r := by
  refine h.rows (.supply r, .supply, .empty) ?_ r rfl
  simp only [reached, List.mem_append, List.mem_flatMap, supplyRows]
  rcases List.mem_append.mp hr with hr | hr <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  · simp only [or_assoc]; exact .inr (.inl ⟨x, hx, List.mem_cons_of_mem _ List.mem_cons_self⟩)
  · simp only [or_assoc]; exact .inr (.inr (.inl ⟨x, hx, List.mem_cons_of_mem _ List.mem_cons_self⟩))
theorem balance {k : AccountKey} (hk : .balance k ∈ b.sources) : balanceOf s.accounts k = balanceOf t.accounts k := by
  refine h.rows (.account k.1, .balances, k.2) ?_ k.1 rfl
  have : (.account k.1, .balances, k.2) ∈ b.sources.flatMap (·.reached) := List.mem_flatMap.mpr ⟨_, hk, List.mem_cons_self⟩
  simp only [reached, List.mem_append]; simp [this]
theorem laid {id : Digest32} (hr : .row id ∈ b.sources) : s.laid.lookup id = t.laid.lookup id := by
  refine h.rows (.row id, .rows, .empty) ?_ id rfl
  have : (.row id, .rows, .empty) ∈ b.sources.flatMap (·.reached) := List.mem_flatMap.mpr ⟨_, hr, List.mem_cons_self⟩
  simp only [reached, List.mem_append]; simp [this]
theorem frozen {k : AccountKey} (hk : k ∈ b.looksFrozen ∨ ∃ f ∈ b.freezes, f.key = k) : look s.frozen k = look t.frozen k := by
  refine h.rows (frozenTopic k, .frozen, .empty) ?_ k rfl
  simp only [reached, List.mem_append]
  rcases hk with hk | ⟨f, hf, rfl⟩
  · have := List.mem_map_of_mem (f := fun k => (frozenTopic k, Slot.frozen, ByteArray.empty)) hk
    simp [this]
  · simp only [or_assoc]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_of_mem _ List.mem_cons_self⟩)))))))

private theorem asked {k : RowKey} {x : Ask × Nat} (hx : x ∈ b.asks.zipIdx) (hk : k ∈ Ask.reached tx (b.programs.map programName) x) : s.sameAt t k := by
  refine h.rows _ ?_
  have : k ∈ b.asks.zipIdx.flatMap (Ask.reached tx (b.programs.map programName)) := List.mem_flatMap.mpr ⟨x, hx, hk⟩
  simp only [reached, List.mem_append]; simp only [this, or_true, true_or]
theorem said {x : Ask × Nat} (hx : x ∈ b.asks.zipIdx) : look s.said (x.1.id tx x.2, .empty) = look t.said (x.1.id tx x.2, .empty) :=
  h.asked (k := (.account (x.1.id tx x.2), .state, .empty)) hx (by simp [Ask.reached]) _ rfl
theorem read {x : Ask × Nat} (hx : x ∈ b.asks.zipIdx) {k : StateKey} (hk : k ∈ x.1.reads) :
    look s.said (k.at_.getD (x.1.id tx x.2), k.key) = look t.said (k.at_.getD (x.1.id tx x.2), k.key) :=
  h.asked (k := (.account (k.at_.getD (x.1.id tx x.2)), .state, k.key)) hx (by simp only [Ask.reached, List.mem_append, List.mem_map]; exact .inl (.inl (.inl (.inr ⟨k, hk, rfl⟩)))) _ rfl
theorem program {a : Ask} (ha : a ∈ b.asks) : s.programs.lookup a.program = t.programs.lookup a.program := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
  exact h.asked (k := (.program a.program, .programs, .empty)) (x := (a, i)) (List.mk_mem_zipIdx_iff_getElem?.mpr hi) (by simp [Ask.reached]) _ rfl
theorem letIn {a : Ask} (ha : a ∈ b.asks) {l id : Digest32} (hl : l ∈ a.named) (hid : id = a.own ∨ id ∈ b.programs.map programName) :
    look s.admitted (admittedId l id) = look t.admitted (admittedId l id) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
  refine (h.asked (k := (.admitted (admittedId l id), .admitted, .empty)) (x := (a, i)) (List.mk_mem_zipIdx_iff_getElem?.mpr hi) ?_ _ rfl).1 rfl
  simp only [Ask.reached, List.mem_append, List.mem_flatMap, List.mem_map]
  exact .inr ⟨l, hl, id, List.mem_cons.mpr hid, rfl⟩
private theorem act {k : RowKey} {a : AdmissionAct} (ha : a ∈ b.admissions) (hk : k ∈ a.reached) : s.sameAt t k := by
  refine h.rows _ ?_
  have : k ∈ b.admissions.flatMap (·.reached) := List.mem_flatMap.mpr ⟨a, ha, hk⟩
  simp only [reached, List.mem_append]; simp only [this, or_true]
theorem target {a : AdmissionAct} (ha : a ∈ b.admissions) : look s.admitted a.target = look t.admitted a.target :=
  (h.act (k := (.admitted a.target, .admitted, .empty)) ha List.mem_cons_self _ rfl).1 rfl
theorem promised {a : AdmissionAct} (ha : a ∈ b.admissions) {checker : PrincipalId} (hk : (.admitted a.target, .admitted, admitCommitKey checker) ∈ a.reached) :
    look s.admitCommits (a.target, checker) = look t.admitCommits (a.target, checker) :=
  (h.act ha hk _ rfl).2 _ rfl

/-! ## The stages -/

theorem size {bytes topics : Nat} : stepSize s.sizes b tx bytes topics = stepSize t.sizes b tx bytes topics :=
  size_rests_on (fun a ha _ => by simp only [LedgerState.sizes, h.program ha]) fun id hid => by simp only [LedgerState.sizes, h.laid hid]

/-- What is known of an asset. -/
theorem definition {r : ResourceId} (hr : r ∈ b.counted ∨ ∃ f ∈ b.freezes, f.of_.resourceId = r) : (s.ledgered b).definitions r = (t.ledgered b).definitions r := by
  simp only [Ledgered.definitions, LedgerState.ledgered, List.find?_append, h.defined hr]
theorem supplyCheck {x : SupplyOf} (hr : x.resourceId ∈ b.counted ∨ ∃ f ∈ b.freezes, f.of_.resourceId = x.resourceId) : checkSupply (s.ledgered b).definitions x = checkSupply (t.ledgered b).definitions x := by
  simp only [checkSupply, h.definition hr]
theorem mint {x : SupplyOf} (hr : x.resourceId ∈ b.counted) (speaks : PrincipalId → Bool) (by_ : PrincipalId) : mayMint (s.ledgered b) speaks x by_ = mayMint (t.ledgered b) speaks x by_ := by
  simp only [mayMint, h.definition (.inl hr)]; rfl
omit h in
theorem _root_.ChronologLedger.IntentBody.counted_source {x : SupplyOf} (hx : .supply x ∈ b.sources) : x.resourceId ∈ b.counted :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, hx, rfl⟩)))
omit h in
theorem _root_.ChronologLedger.IntentBody.counted_mints {i : Nat} {x : SupplyOf} (hx : mintsOf b.sources i = some x) : x.resourceId ∈ b.counted := by
  unfold mintsOf at hx
  obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.mp hx
  cases y with
  | supply z => cases e; exact IntentBody.counted_source (List.mem_of_getElem? hy)
  | _ => cases e
omit h in
theorem _root_.ChronologLedger.IntentBody.counted_go {g : Go} (hg : g ∈ b.gos tx) {x : SupplyOf} (hx : g.to_ = .supply x) : x.resourceId ∈ b.counted := by
  obtain ⟨⟨r, i⟩, hr, rfl⟩ := List.mem_map.mp hg
  have mem := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hr)
  simp only [RowTake.go] at hx
  split at hx
  · cases hx
  · cases hx
  · rename_i y e
    cases hx
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ (List.mem_filterMap.mpr ⟨r, mem, by rw [e]; rfl⟩)))

theorem load : loadRows (s.ledgered b) b.sources s.accounts s.laid (b.gos tx) = loadRows (t.ledgered b) b.sources t.accounts t.laid (b.gos tx) := by
  refine bind_same (collect_same fun x hx => ?_) fun rows _ => bind_same (each_same fun g hg => ?_) fun _ _ => rfl
  · cases x with
    | balance k => simp only [loadRow, h.balance hx]
    | row id => simp only [loadRow, h.laid hx]
    | supply y =>
      have known := IntentBody.counted_source hx
      refine bind_same (h.supplyCheck (.inl known)) fun _ _ => ?_
      have made : ∀ u ∈ y.unit, (s.ledgered b).made y.resourceId u = (t.ledgered b).made y.resourceId u := fun u hu => by simp only [LedgerState.ledgered, h.unit hx hu]
      have now : (s.ledgered b).current y.resourceId = (t.ledgered b).current y.resourceId := by simp only [Ledgered.current, LedgerState.ledgered, h.supplied known]
      cases e : y.unit with
      | none => simp only [now]
      | some u => simp only [made u e]
  · unfold checkReturn
    split
    · rfl
    · rename_i y e
      exact bind_same (h.supplyCheck (.inl (IntentBody.counted_go hg e))) fun _ _ => rfl

theorem readThings : collect (readThing s.said s.admitted tx) b.asks.zipIdx = collect (readThing t.said t.admitted tx) b.asks.zipIdx := by
  refine collect_same fun x hx => ?_
  have mem : x.1 ∈ b.asks := (numbered hx).1
  refine bind_same (bind_same ?_ fun _ _ => ?_) fun _ _ => ?_
  · unfold checkThingMeta
    split
    · rfl
    · rename_i id e
      have := h.said hx
      simp only [Ask.id, e, Option.getD_some] at this
      rw [this]
  · unfold checkThingLaws
    split
    · rfl
    · rename_i l e
      have named : l ∈ x.1.named := by simp [Ask.named, e]
      split
      · rename_i none_
        have := h.letIn mem named (.inl rfl)
        simp only [Ask.own, none_] at this
        simp only [requireAdmitted, this]
      · rename_i own some_
        have := h.letIn mem named (.inl rfl)
        simp only [Ask.own, some_] at this
        simp only [requireConvicted, this]
  · have : (x.1.reads.map fun k => (k, look s.said (k.at_.getD (x.1.id tx x.2), k.key))) = x.1.reads.map fun k => (k, look t.said (k.at_.getD (x.1.id tx x.2), k.key)) :=
      List.map_congr_left fun k hk => by rw [h.read hx hk]
    simp only [this]

theorem admissions {policy : Option AdmissionPolicy} {signers : List PrincipalId} {statements : List (Digest32 × StatementCore)} {nowMs : Nat} :
    checkAdmissions s policy b.admissions signers statements nowMs = checkAdmissions t policy b.admissions signers statements nowMs := by
  unfold checkAdmissions
  split
  · rfl
  · split
    · rfl
    · rename_i p
      refine collect_same fun a ha => ?_
      have there := h.target ha
      cases a with
      | commit laws module checker commitment =>
        have := h.promised (checker := checker) ha (by simp [AdmissionAct.reached])
        simp only [checkAdmissionAct, there, this]
      | letIn laws module proof claims =>
        simp only [checkAdmissionAct, there]
        refine bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same (each_same fun x hx => ?_) fun _ _ => rfl
        have := h.promised (checker := x.checker) ha (by simp only [AdmissionAct.reached, List.mem_cons, List.mem_map]; exact .inr ⟨x, hx, rfl⟩)
        simp only [checkCheckerClaim, this]
      | convict laws module refuters statement => simp only [checkAdmissionAct, there]

theorem definitions {speaks : PrincipalId → Bool} : each (checkDefinition s b speaks) b.definitions.zipIdx = each (checkDefinition t b speaks) b.definitions.zipIdx := by
  refine each_same fun d hd => ?_
  have mem : d.1 ∈ b.definitions := (numbered hd).1
  have same := h.defined (r := d.1.resourceId) (.inl (List.mem_append_right _ (List.mem_map_of_mem mem)))
  have free : ∀ l : List ResourceDescriptor, (∀ x ∈ l, x.resourceId ≠ d.1.resourceId) ↔ l.find? (·.resourceId = d.1.resourceId) = none := by intro l; simp
  refine bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun _ _ => require_same ?_
  rw [free s.definitions, free t.definitions, same]

theorem reads {c : BatchContext} {p : Prepared} (id : p.id = tx) {statements : List (Digest32 × StatementCore)} : readStage c s b p statements = readStage c t b p statements := by
  subst id
  refine bind_same h.readThings fun _ _ => bind_same h.admissions fun _ _ => bind_same rfl fun _ _ => bind_same h.definitions fun _ _ => bind_same h.load fun _ _ =>
    bind_same (each_same fun g hg => ?_) fun _ _ => rfl
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hg
  unfold checkTake
  split
  · rename_i y e; exact h.mint (IntentBody.counted_mints e) _ _
  · rfl

/-- One thing's answer is heard the same way. -/
theorem hears {uses : Uses} {rows : Rows.State} {x : (Thing × Answer) × Nat} (ask : x.1.1.ask ∈ b.asks) :
    hearThing ⟨s.ledgered b, uses, b.sources, rows, b.programs.map programName, s.admitted⟩ x = hearThing ⟨t.ledgered b, uses, b.sources, rows, b.programs.map programName, t.admitted⟩ x := by
  unfold hearThing
  split
  · rfl
  · rename_i y _
    refine bind_same rfl fun _ _ => bind_same rfl fun _ may => bind_same ?_ fun _ _ => bind_same (collect_same fun g _ => ?_) fun _ _ => rfl
    · obtain ⟨_, becomes, laws⟩ := require_ok.mp may
      unfold checkBecomes
      split
      · rename_i l e
        have named : l ∈ x.1.1.ask.named := by
          cases own : y.laws with
          | some k => rw [own] at e; cases e; simp [Ask.named, laws l own]
          | none => rw [own] at e; simp only [Option.none_or] at e; simp [Ask.named, e]
        have which : y.becomes.getD x.1.1.ask.own = x.1.1.ask.own ∨ y.becomes.getD x.1.1.ask.own ∈ b.programs.map programName := by
          cases b' : y.becomes with
          | none => exact .inl rfl
          | some id => exact .inr (becomes id b')
        simp only [requireAdmitted, h.letIn ask named which]
      · rfl
    · unfold hearTake
      dsimp only
      split
      · rfl
      · refine bind_same ?_ fun _ _ => rfl
        unfold heardBy
        split
        · rfl
        · rename_i z e
          exact bind_same (h.mint (IntentBody.counted_mints e) _ _) fun _ _ => rfl

theorem asks {c : BatchContext} {p : Prepared} (brought : p.brought = b.programs.map fun q => (programName q, q)) {statements : List (Digest32 × StatementCore)} {a : Loaded}
    (things : ∀ x ∈ a.things, x.ask ∈ b.asks) : askStage c s b p statements a = askStage c t b p statements a := by
  have names : p.brought.map Prod.fst = b.programs.map programName := by rw [brought, List.map_map]; rfl
  have there : (∀ x ∈ a.things, hasProgram s p x.ask.program = true) ↔ ∀ x ∈ a.things, hasProgram t p x.ask.program = true := by
    have one : ∀ x ∈ a.things, hasProgram s p x.ask.program = hasProgram t p x.ask.program := fun x hx => by simp only [hasProgram, h.program (things x hx)]
    exact ⟨fun k x hx => one x hx ▸ k x hx, fun k x hx => (one x hx).symm ▸ k x hx⟩
  unfold askStage
  rw [names]
  refine bind_same (require_same there) fun _ _ => bind_same rfl fun answers _ => bind_same (collect_same fun x hx => h.hears (things _ ?_)) fun _ _ => rfl
  have := (numbered hx).1
  exact (List.of_mem_zip (a := x.1.1) (b := x.1.2) this).1

/-- Whatever lies in one of the rows it takes from is of an account whose freezes were looked at, if it can be frozen at all. -/
private theorem holder_looked (sized : Sized b) {today : Nat} {takes : List Go} {rows : Rows.State} (loaded : loadRows (s.ledgered b) b.sources s.accounts s.laid (b.gos tx) = .ok rows) :
    checkFrozen s.frozen b rows takes today = checkFrozen t.frozen b rows takes today := by
  refine each_same fun x hx => ?_
  unfold checkFrozenRow
  dsimp only
  split
  · rfl
  · rename_i can
    simp only [not_or, Bool.not_eq_true, Bool.not_eq_false] at can
    refine bind_same rfl fun _ who => ?_
    have mem : holderOf x.1.2 ∈ b.looksFrozen := by
      refine List.mem_filter.mpr ⟨?_, can.2⟩
      rcases require_ok.mp who with own | named
      · obtain ⟨from_, there⟩ := List.getElem?_zip_eq_some.mp (numbered hx).2
        cases e : x.1.1 with
        | balance k =>
          simp only [loadRows, bind_ok, Except.ok.injEq] at loaded
          obtain ⟨_, all, _, _, rfl⟩ := loaded
          obtain ⟨r, hr, load⟩ := collect_get all from_
          cases there.symm.trans hr
          rw [e] at load from_
          simp only [loadRow, Except.ok.injEq] at load
          have mem := List.mem_of_getElem? from_
          have size := sized.sources _ mem
          have : holderOf x.1.2 = k := by rw [← load]; exact Prod.ext (principalOf_placeOf size.1) (Review.resourceOf_assetOf size.2)
          rw [this]
          exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, mem, rfl⟩)
        | row id => rw [e] at own; cases own
        | supply y => rw [e] at own; cases own
      · exact List.mem_append_right _ named
    rw [h.frozen (.inl mem)]

theorem freezes {who : PrincipalId → Bool} {nowMs : Nat} :
    collect (settleFreeze s.frozen (s.ledgered b).definitions who nowMs) b.freezes = collect (settleFreeze t.frozen (t.ledgered b).definitions who nowMs) b.freezes := by
  refine collect_same fun f hf => ?_
  unfold settleFreeze
  rw [h.frozen (.inr ⟨f, hf, rfl⟩), h.supplyCheck (.inr ⟨f, hf, rfl⟩)]

theorem supplies {ts : List Go} (known : ∀ g ∈ ts, ∀ x, g.supply = some x → x.resourceId ∈ b.counted) : settleSupplies (s.ledgered b) ts = settleSupplies (t.ledgered b) ts := by
  refine collect_same fun r hr => ?_
  have mem : r ∈ b.counted := by
    rcases List.mem_append.mp (List.mem_eraseDups.mp hr) with hr | hr
    · exact List.mem_append_right _ hr
    · obtain ⟨g, hg, e⟩ := List.mem_filterMap.mp hr
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp e
      exact known g hg x hx
  have now : (s.ledgered b).current r = (t.ledgered b).current r := by simp only [Ledgered.current, LedgerState.ledgered, h.supplied mem]
  simp only [settleSupply, now, h.definition (.inl mem)]
end SameWhere

/-! ## What a thing may make or destroy was named -/

private theorem used {xs : Uses} : ∀ {acc : Uses} {y : Topic × How}, y ∈ xs.foldl Uses.use acc → (∃ z ∈ acc, z.1 = y.1) ∨ ∃ z ∈ xs, z.1 = y.1 := by
  induction xs with
  | nil => intro acc y hy; exact .inl ⟨y, hy, rfl⟩
  | cons x xs ih =>
    intro acc y hy
    rcases ih hy with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
    · unfold Uses.use at hz
      split at hz
      · rcases List.mem_append.mp hz with hz | hz
        · exact .inl ⟨z, hz, e⟩
        · cases List.mem_singleton.mp hz; exact .inr ⟨x, List.mem_cons_self, e⟩
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
        refine .inl ⟨w, hw, ?_⟩
        rw [← e]; split <;> rfl
    · exact .inr ⟨z, List.mem_cons_of_mem _ hz, e⟩

/-- A supply is only among the topics of a transaction if something of that asset may be made or destroyed, or it begins here. -/
theorem supply_named {c : BatchContext} {b : IntentBody} {tx : Digest32} {r : ResourceId} {how : How} (h : (c.uses b tx).how (.supply r) = some how) : r ∈ b.counted := by
  obtain ⟨y, hy, _⟩ := Option.map_eq_some_iff.mp h
  have is : y.1 = .supply r := by simpa using List.find?_some hy
  rcases used (List.mem_of_find?_eq_some hy) with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
  · rcases used hz with ⟨_, no, _⟩ | ⟨w, hw, e'⟩
    · cases no
    · have w1 : w.1 = .supply r := e'.trans (e.trans is)
      simp only [List.mem_append, or_assoc] at hw
      rcases hw with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
      · cases List.mem_singleton.mp hw; cases w1
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; cases w1
      · obtain ⟨x, _, e⟩ := List.mem_filterMap.mp hw
        cases x <;> simp only [RowSource.topic, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at e <;> (subst e; cases w1)
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; cases w1
      · obtain ⟨_, _, hw⟩ := List.mem_flatMap.mp hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> cases w1
      · obtain ⟨topic, lands, rfl⟩ := List.mem_map.mp hw
        obtain ⟨x, _, lands⟩ := List.mem_flatMap.mp lands
        cases w1
        unfold RowTake.landTopics at lands
        split at lands <;> split at lands <;> simp at lands
      · obtain ⟨x, _, hw⟩ := List.mem_flatMap.mp hw
        simp only [Ask.uses, List.mem_append, or_assoc] at hw
        rcases hw with hw | hw | hw | hw
        · cases List.mem_singleton.mp hw; cases w1
        · obtain ⟨k, _, e⟩ := List.mem_filterMap.mp hw
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e; cases w1
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; cases w1
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; cases w1
      · obtain ⟨_, _, hw⟩ := List.mem_flatMap.mp hw
        obtain ⟨_, _, hw⟩ := List.mem_flatMap.mp hw
        rcases List.mem_cons.mp hw with rfl | hw
        · cases w1
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; cases w1
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; cases w1
      · obtain ⟨x, hx, hw⟩ := List.mem_flatMap.mp hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> cases w1
        exact List.mem_append_left _ (List.mem_map_of_mem hx)
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; cases w1
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; cases w1
      · obtain ⟨d, hd, hw⟩ := List.mem_flatMap.mp hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> cases w1
        exact List.mem_append_right _ (List.mem_map_of_mem hd)
  · split at hz
    · rcases List.mem_append.mp hz with hz | hz
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> cases e.trans is
      · obtain ⟨m, _, hz⟩ := List.mem_flatMap.mp hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> cases e.trans is
    · cases hz

/-! ## What it leaves is the same too -/

section tables
variable {κ α : Type} [DecidableEq κ]
/-- What an entry leaves under a key rests on what was there alone, and on nothing under another one. -/
private def Local (j : κ) (f : List (κ × α) → List (κ × α)) : Prop := ∀ s t, look s j = look t j → look (f s) j = look (f t) j
private theorem local_put (j k : κ) (v : α) : Local j (put · k v) := fun s t h => by simp only [look_put, h]
private theorem local_drop (j k : κ) : Local (α := α) j (·.filter (·.1 ≠ k)) := fun s t h => by simp only [look_filter, h]
private theorem local_foldl {β : Type} {j : κ} {f : List (κ × α) → β → List (κ × α)} (one : ∀ x, Local j (f · x)) : ∀ xs : List β, Local j (xs.foldl f)
  | [], _, _, h => h
  | x :: xs, s, t, h => local_foldl one xs _ _ (one x s t h)
end tables

private theorem local_said (j : PrincipalId × ByteArray) (h : Heard) : Local j h.write := by
  have set_ : ∀ k v, Local j (setSaid · k v) := fun k v s t e => by
    unfold setSaid
    split
    · exact local_put j _ _ s t e
    · exact local_drop j _ s t e
  intro s t e
  unfold Heard.write
  dsimp only
  refine local_foldl (fun p => ?_) h.said.state _ _ ?_
  · intro s t e; dsimp only; split
    · exact set_ _ _ s t e
    · exact e
  · split
    · exact set_ _ _ s t e
    · split
      · exact set_ _ _ s t e
      · exact e

private theorem balances_after {f : AccountKey → Nat} {j : AccountKey} : ∀ {ks : List AccountKey} {a : Accounts},
    balanceOf (ks.foldl (fun t k => setBalance t k (f k)) a) j = if j ∈ ks then f j else balanceOf a j
  | [], _ => by simp
  | k :: ks, a => by
    rw [List.foldl_cons, balances_after, balance_set]
    by_cases e : k = j
    · subst e; simp
    · have e' : j ≠ k := fun h => e h.symm
      simp [e, e']

private theorem lookup_kept {α : Type} (gone : List Digest32) (id : Digest32) : ∀ l : List (Digest32 × α), (l.filter fun x => x.1 ∉ gone).lookup id = if id ∈ gone then none else l.lookup id
  | [] => by simp
  | (k, v) :: l => by
    by_cases g : k ∈ gone
    · rw [List.filter_cons_of_neg (by simpa using g), lookup_kept gone id l, List.lookup_cons]
      by_cases e : id = k
      · subst e; simp [g]
      · simp [beq_eq_false_iff_ne.mpr e]
    · rw [List.filter_cons_of_pos (by simpa using g), List.lookup_cons, List.lookup_cons, lookup_kept gone id l]
      by_cases e : id = k
      · subst e; simp [g]
      · simp [beq_eq_false_iff_ne.mpr e]

private theorem supply_kept (gone : List ResourceId) (r : ResourceId) (l : List SupplyRecord) :
    supplyOf (l.filter fun x => x.resourceId ∉ gone) r = if r ∈ gone then none else supplyOf l r := by
  unfold supplyOf
  rw [List.find?_filter]
  by_cases g : r ∈ gone
  · rw [ite_eq_left g, List.find?_eq_none]
    intro x _ h
    simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
    exact h.1 (h.2 ▸ g)
  · rw [ite_eq_right g]
    refine find_congr fun x _ => ?_
    by_cases e : x.resourceId = r
    · simp [e, g]
    · simp [e]

private theorem marked_same {s t : LedgerState} {p : Topic} {m : Mark} (h : s.marked p m = t.marked p m) (x : Topic × Mark × Marked) : (s.mark x).marked p m = (t.mark x).marked p m := by
  obtain ⟨q, n, by_⟩ := x
  cases hm : m.half with
  | none =>
    simp only [LedgerState.marked, hm] at h
    cases hn : n.half with
    | none => simp only [LedgerState.marked, LedgerState.mark, hm, hn, look_put, h]
    | some _ => simp only [LedgerState.marked, LedgerState.mark, hm, hn, h]
  | some y =>
    obtain ⟨odd, period⟩ := y
    simp only [LedgerState.marked, hm] at h
    cases hn : n.half with
    | none => simp only [LedgerState.marked, LedgerState.mark, hm, hn, h]
    | some z =>
      obtain ⟨odd', period'⟩ := z
      simp only [LedgerState.marked, LedgerState.mark, hm, hn, look_put]
      by_cases e : (q, odd') = (p, odd)
      · cases e
        simp only [↓reduceIte, Option.bind_some]
        by_cases f : period' = period
        · subst f
          simp only [↓reduceIte, look_put]
          by_cases g : n = m
          · simp only [g, ↓reduceIte]
          · simp only [g, ↓reduceIte]
            cases hs : look s.timed (p, odd) <;> cases ht : look t.timed (p, odd) <;> simp only [hs, ht, Option.bind_none, Option.bind_some] at h ⊢
            · split
              · rename_i k; rw [ite_eq_left k] at h; exact h
              · rfl
            · split
              · rename_i k; rw [ite_eq_left k] at h; exact h
              · rfl
            · split <;> split <;> rename_i k l <;> simp only [k, l, ↓reduceIte] at h <;> first | exact h | rfl
        · simp only [f, ↓reduceIte]
      · simp only [e, ↓reduceIte]; exact h

private theorem marks_same {p : Topic} {m : Mark} : ∀ {xs : List (Topic × Mark × Marked)} {s t : LedgerState}, s.marked p m = t.marked p m →
    (xs.foldl LedgerState.mark s).marked p m = (xs.foldl LedgerState.mark t).marked p m
  | [], _, _, h => h
  | x :: xs, _, _, h => marks_same (xs := xs) (marked_same h x)

private theorem marks_keep : ∀ (xs : List (Topic × Mark × Marked)) (s : LedgerState),
    (xs.foldl LedgerState.mark s).seats = s.seats ∧ (xs.foldl LedgerState.mark s).agreed = s.agreed ∧ (xs.foldl LedgerState.mark s).shares = s.shares
  | [], _ => ⟨rfl, rfl, rfl⟩
  | x :: xs, s => by
    have one : (s.mark x).seats = s.seats ∧ (s.mark x).agreed = s.agreed ∧ (s.mark x).shares = s.shares := by unfold LedgerState.mark; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
    obtain ⟨a, b, c⟩ := marks_keep xs (s.mark x)
    exact ⟨a.trans one.1, b.trans one.2.1, c.trans one.2.2⟩

private theorem programs_same {id : Digest32} : ∀ {ps : List (Digest32 × ByteArray)} {s t : List (Digest32 × ByteArray)}, s.lookup id = t.lookup id →
    (ps.foldl (fun t (r, q) => put t r q) s).lookup id = (ps.foldl (fun t (r, q) => put t r q) t).lookup id
  | [], _, _, h => h
  | x :: ps, _, _, h => programs_same (ps := ps) (by simp only [lookup_put, h])

/-- **What a step leaves in a row rests on what was there**, and on what the step came to, whatever there is elsewhere. -/
theorem commit_same {s t : LedgerState} {b : IntentBody} {p : Prepared} {a : Loaded} {heard : List Heard} {x : Settled} {k : RowKey} (h : s.sameAt t k) :
    (commit s b p a heard x).sameAt (commit t b p a heard x) k := by
  obtain ⟨topic, slot, key⟩ := k
  cases slot with
  | balances =>
    intro q e
    simp only [commit, settleAccounts, balances_after, h q e]
  | definitions => intro r e; simp only [commit, List.find?_append, h r e]
  | marks | marksEven | marksOdd => intro m e; exact marks_same (h m e)
  | supply =>
    intro r e
    have := h r e
    simp only [supplyOf] at this
    have kept := fun l => supply_kept (x.supply.map (·.resourceId)) r l
    simp only [supplyOf] at kept
    simp only [commit, supplyOf, List.find?_append, kept, this]
  | rows => intro id e; simp only [commit, settleRows, List.lookup_append, lookup_kept, h id e]
  | state => intro q e; exact local_foldl (fun h => local_said _ h) heard _ _ (h q e)
  | programs => intro id e; exact programs_same (h id e)
  | admitted =>
    intro id e
    refine ⟨fun f => local_foldl (fun y => ?_) a.admitted _ _ ((h id e).1 f), fun checker f => local_foldl (fun y => ?_) a.admitted _ _ ((h id e).2 checker f)⟩
    · intro s t e; unfold applyAdmitted; split
      · exact e
      · exact local_put _ _ _ s t e
      · exact local_put _ _ _ s t e
    · intro s t e; unfold applyAdmitCommits; split
      · exact local_put _ _ _ s t e
      · exact e
      · exact e
  | frozen =>
    intro q e
    refine local_foldl (fun y => ?_) x.frozen _ _ (h q e)
    intro s t e; unfold writeFrozen; split
    · exact local_put _ _ _ s t e
    · exact local_drop _ _ s t e
  | seat => intro q e; simp only [commit, (marks_keep _ _).1]; exact h q e
  | agreed => intro q e; simp only [commit, (marks_keep _ _).2.1]; exact h q e
  | work => intro q e; simp only [commit, (marks_keep _ _).2.2]; exact h q e

/-! ## The transition -/

/-- What it names people and assets by was read from bytes. -/
private theorem sized_of_reads {b : IntentBody} (back : readsBack b = true) : Sized b := by
  unfold readsBack at back
  split at back
  · split at back
    · rename_i bytes _ b' read
      simp only [decide_eq_true_eq] at back
      subst back
      unfold decodeAs at read
      split at read
      · exact read_sized read
      · cases read
    · cases back
  · cases back

/-- Where others check the steps, nobody hands in a finding. -/
private theorem no_findings {c : BatchContext} {tx : TransitionIntent} {id : Digest32} {statements : List (Digest32 × StatementCore)} (checked : c.home.isSome)
    (ok : authenticate c tx id = .ok statements) : findingsOf statements = [] := by
  simp only [authenticate, bind_ok, require_ok] at ok
  obtain ⟨_, _, _, _, all⟩ := ok
  simp only [findingsOf, List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
  intro x hx is
  obtain ⟨y, _, one⟩ := collect_mem all hx
  simp only [checkStatement, bind_ok, require_ok, Except.ok.injEq] at one
  obtain ⟨_, _, _, _, _, _, _, ⟨kind, _⟩, _, _, rfl⟩ := one
  rw [ite_eq_left is] at kind
  rw [kind.2.2] at checked; cases checked

section
/-- A transaction's id. One that has no bytes has none, and is refused before anything is read. -/
def IntentBody.idOf (b : IntentBody) : Digest32 := (txId b).toOption.getD .empty
variable {c : BatchContext} {s t : LedgerState} {tx : TransitionIntent} (h : SameWhere s t tx.body tx.body.idOf)
include h

private theorem same_at {id : Digest32} (named : txId tx.body = .ok id) : SameWhere s t tx.body id := by
  have : tx.body.idOf = id := by simp only [IntentBody.idOf, named]; rfl
  exact this ▸ h
private theorem syntax_same : syntaxStage c s tx = syntaxStage c t tx := by
  unfold syntaxStage
  refine bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun id named => ?_
  have k := same_at h (recode_ok.mp named)
  refine bind_same rfl fun _ _ => bind_same (by rw [h.log, h.domain]) fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun _ _ =>
    bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun _ _ => bind_same rfl fun _ _ =>
    bind_same rfl fun _ _ => bind_same (require_same (by unfold canBeShown; rw [k.size])) fun _ _ => bind_same (require_same (by unfold LedgerState.done; rw [k.once])) fun _ _ => rfl

/-- **What a step comes to rests on nothing but the rows that its size counts.** In two states of a ledger that have the same in all of them, the same transaction is refused at the
    same stage with the same code, or goes through with the same things, answers, takes and supplies, and leaves the same wherever the same was. So whoever is shown those rows judges as
the ledger did. -/
theorem outcome_rests_on (checked : c.home.isSome) :
    (∃ e n f, transition c s tx = .rejected e n f ∧ transition c t tx = .rejected e n f) ∨
    ∃ a next, transition c s tx = .accepted a ∧ transition c t tx = .accepted { a with next } ∧ ∀ k, s.sameAt t k → a.next.sameAt next k := by
  unfold transition
  dsimp only
  rw [← syntax_same h]
  cases syn : syntaxStage c s tx with
  | error e => exact .inl ⟨_, _, _, rfl, rfl⟩
  | ok p =>
    dsimp only
    have formed := syntax_ok syn
    have k := same_at h formed.named
    cases auth : authenticate c tx p.id with
    | error e => exact .inl ⟨_, _, _, rfl, rfl⟩
    | ok statements =>
      dsimp only
      rw [← k.reads rfl]
      cases rd : readStage c s tx.body p statements with
      | error e => exact .inl ⟨_, _, _, rfl, rfl⟩
      | ok a =>
        dsimp only
        have got := read_ok rd
        have things : ∀ x ∈ a.things, x.ask ∈ tx.body.asks := fun x hx => by
          obtain ⟨y, hy, one⟩ := collect_mem got.things hx
          simp only [readThing, bind_ok, Except.ok.injEq] at one
          obtain ⟨_, _, rfl⟩ := one
          exact (numbered hy).1
        rw [← k.asks formed.brought things]
        cases ak : askStage c s tx.body p statements a with
        | error e => exact .inl ⟨_, _, _, rfl, rfl⟩
        | ok heard =>
          dsimp only
          have same : settleStage c s tx.body statements a heard = settleStage c t tx.body statements a heard := by
            unfold settleStage
            refine bind_same rfl fun _ _ => bind_same (k.holder_looked (sized_of_reads formed.reads) (got.takes ▸ got.rows)) fun _ _ => bind_same k.freezes fun _ _ => bind_same (k.supplies ?_) fun _ _ =>
              bind_same ?_ fun _ _ => rfl
            · intro g hg x hx
              have from_ : ∀ {y}, g.mints = some y → g.mints = mintsOf tx.body.sources g.row → x.resourceId ∈ tx.body.counted := fun {y} e is => by
                simp only [Go.supply, e, Option.some_or, Option.some.injEq] at hx
                exact IntentBody.counted_mints (hx ▸ is ▸ e)
              have to_ : g.mints = none → g.to_ = .supply x := fun e => by
                simp only [Go.supply, e, Option.none_or] at hx
                split at hx
                · rename_i to_; cases hx; exact to_
                · cases hx
              rcases List.mem_append.mp hg with hg | hg
              · rw [got.takes] at hg
                cases e : g.mints with
                | some y => refine from_ e ?_; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl
                | none => exact IntentBody.counted_go hg (to_ e)
              · obtain ⟨w, hw, took⟩ := List.mem_flatMap.mp hg
                simp only [askStage, bind_ok, Except.ok.injEq] at ak
                obtain ⟨_, _, _, _, _, all, _, _, rfl⟩ := ak
                obtain ⟨_, _, one⟩ := collect_mem all hw
                obtain ⟨_, _, take⟩ := collect_mem (hearThing_ok one).takes took
                have allows := hearTake_ok take
                cases e : g.mints with
                | some y => exact from_ e allows.mints
                | none =>
                  have how := (allows.back x (to_ e)).2.2
                  rw [formed.uses] at how
                  exact supply_named how
            · unfold checkFindings
              rw [no_findings checked auth]
              rfl
          rw [← same]
          cases settleStage c s tx.body statements a heard with
          | error e => exact .inl ⟨_, _, _, rfl, rfl⟩
          | ok x => exact .inr ⟨_, _, rfl, rfl, fun _ => commit_same⟩
end

end ChronologLedger

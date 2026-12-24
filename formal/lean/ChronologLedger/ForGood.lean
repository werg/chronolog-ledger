import ChronologLedger.SupplyHistory

/-!
# What is refused for good

A refusal of the first three stages that names nothing of what may change (`changes`) stands: whatever the ledger takes in after it, and
however late it is, the same bytes are refused again (`refused_for_good`). So nobody waits for them.
-/

namespace ChronologLedger

/-- It fails with nothing but what may change. -/
def Passes {α : Type} (m : Result α) : Prop := ∀ e, m = .error e → e ∈ changes

section passes
variable {α β : Type}

theorem passes_ok {a : α} : Passes (.ok a : Result α) := fun _ h => by cases h
theorem passes_of {m : Result α} {a : α} (h : m = .ok a) : Passes m := h ▸ passes_ok
theorem passes_error {e : String} (h : e ∈ changes) : Passes (.error e : Result α) := fun _ x => by cases x; exact h
theorem passes_bind {m : Result α} {f : α → Result β} (one : Passes m) (two : ∀ a, m = .ok a → Passes (f a)) : Passes (m >>= f) := by
  cases m with
  | error e => exact fun x h => one x (by simpa [bind, Except.bind] using h)
  | ok a => exact fun x h => two a rfl x (by simpa [bind, Except.bind] using h)
theorem passes_require {c : Prop} [Decidable c] {code : String} (h : c ∨ code ∈ changes) : Passes (require c code) := by
  unfold require; split
  · exact passes_ok
  · rename_i no; exact passes_error (h.resolve_left no)
theorem passes_each {f : α → Result Unit} : ∀ {xs : List α}, (∀ x ∈ xs, Passes (f x)) → Passes (each f xs)
  | [], _ => passes_ok
  | x :: _, h => passes_bind (h x List.mem_cons_self) fun _ _ => passes_each fun y hy => h y (List.mem_cons_of_mem _ hy)
theorem passes_collect {f : α → Result β} : ∀ {xs : List α}, (∀ x ∈ xs, Passes (f x)) → Passes (collect f xs)
  | [], _ => passes_ok
  | x :: _, h => passes_bind (h x List.mem_cons_self) fun _ _ =>
      passes_bind (passes_collect fun y hy => h y (List.mem_cons_of_mem _ hy)) fun _ _ => passes_ok

/-- Every element of a list that was collected was right. -/
theorem collected {f : α → Result β} : ∀ {xs : List α} {ys : List β}, collect f xs = .ok ys → ∀ x ∈ xs, ∃ y, f x = .ok y
  | [], _, _, _, h => by cases h
  | x :: xs, _, h, z, hz => by
    simp only [collect, bind_ok] at h
    obtain ⟨y, one, zs, more, _⟩ := h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨y, one⟩
    · exact collected more z hz
end passes

/-- The things are those that the bytes name, whatever the state. -/
theorem things_named {said : Said} {tx : Digest32} : ∀ {xs : List (Ask × Nat)} {ts : List Thing}, collect (readThing said tx) xs = .ok ts →
    ts.map (·.id) = xs.map fun x => x.1.id tx x.2
  | [], _, h => by cases h; rfl
  | x :: xs, _, h => by
    simp only [collect, readThing, bind_ok, Except.ok.injEq] at h
    obtain ⟨y, ⟨_, _, rfl⟩, zs, more, rfl⟩ := h
    simp only [List.map_cons, things_named more]

/-! ## What stays -/

/-- What was done stays done until it is too late to try it, over a whole run. -/
theorem past_run {o : Once} {n : Nat} (time : o.until_ = some n) {now : Nat} : ∀ {txs : List Step} {s t : LedgerState} {ms : Nat}, Run s txs t → Timely s ms →
    Forward ms txs → ms ≤ now → (∀ x ∈ txs, x.context.effectiveTimeMs ≤ now) → (s.done o ∨ n * 60000 < ms) → t.done o ∨ n * 60000 < now
  | [], _, _, _, .nil _, _, _, le, _, past => past.imp_right fun h => Nat.lt_of_lt_of_le h le
  | ⟨_, _, _⟩ :: _, _, _, _, .step accepted _ more, timely, ⟨later, forward⟩, _, before, past =>
    past_run time more (timely_next accepted timely later) forward (before _ List.mem_cons_self) (fun x hx => before x (List.mem_cons_of_mem _ hx))
      (past_next time accepted timely later past)

/-! ## The stages -/

/-- The context in which the same bytes are judged at a later time. -/
def BatchContext.at_ (c : BatchContext) (now : Nat) : BatchContext := { c with effectiveTimeMs := now }

/-- A run in which time never runs back and which ends by `now`, from a state that was reached the same way. -/
structure Later (c : BatchContext) (s : LedgerState) (txs : List Step) (t : LedgerState) (now : Nat) : Prop where
  run : Run s txs t
  timely : Timely s c.effectiveTimeMs
  forward : Forward c.effectiveTimeMs txs
  before : ∀ x ∈ txs, x.context.effectiveTimeMs ≤ now
  later : c.effectiveTimeMs ≤ now

theorem home_stays {s t : LedgerState} {txs : List Step} (run : Run s txs t) : t.logId = s.logId ∧ t.domainId = s.domainId := by
  induction run with
  | nil => exact ⟨rfl, rfl⟩
  | step accepted _ _ ih =>
    have := (transition_stays_home accepted).2
    exact ⟨ih.1.trans this.1, ih.2.trans this.2⟩

theorem done_stays {c : BatchContext} {s t : LedgerState} {txs : List Step} {now : Nat} (goes : Later c s txs t now) {o : Once} (h : s.done o) :
    t.done o ∨ ∃ n, o.until_ = some n ∧ n * 60000 < now := by
  cases time : o.until_ with
  | none =>
    refine .inl (marks_stay goes.run _ ?_ h)
    simpa [Once.mark, Mark.half, Once.until_] using time
  | some n =>
    rcases past_run time goes.run goes.timely goes.forward goes.later goes.before (.inl h) with h | h
    · exact .inl h
    · exact .inr ⟨n, rfl, h⟩

section later
variable {c : BatchContext} {s t : LedgerState} {tx : TransitionIntent} {txs : List Step} {now : Nat} {p : Prepared} {a : Accepted}

/-- What takes it later finds nothing wrong with its form today, but that it is too early. -/
theorem syntax_passes (goes : Later c s txs t now) (h : syntaxStage (c.at_ now) t tx = .ok p) : Passes (syntaxStage c s tx) := by
  have f := syntax_ok h
  have home := home_stays goes.run
  unfold syntaxStage
  refine passes_bind (passes_require (.inl f.reads)) fun _ _ => ?_
  refine passes_bind (passes_of (recode_ok.mpr f.named)) fun id hid => ?_
  have : id = p.id := by rw [recode_ok, f.named] at hid; exact (Except.ok.inj hid).symm
  subst this
  refine passes_bind (passes_of (recode_ok.mpr f.planned)) fun _ _ => ?_
  refine passes_bind (passes_require (.inl ⟨f.home.1.trans home.1, f.home.2.trans home.2⟩)) fun _ _ => ?_
  refine passes_bind (passes_require (.inr (by decide))) fun _ _ => ?_
  refine passes_bind (passes_require (.inl fun x hx => Nat.le_trans goes.later (f.window.2 x hx))) fun _ _ => ?_
  refine passes_bind ?_ fun _ _ => ?_
  · unfold checkOnce
    cases time : tx.body.once.until_ with
    | none => exact passes_ok
    | some n =>
      refine passes_bind (passes_require (.inl ?_)) fun _ _ => passes_require (.inr (by decide))
      simp only [syntaxStage, bind_ok, checkOnce, time, require_ok] at h
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, inside, _⟩, _⟩ := h
      exact inside
  refine passes_bind (passes_require (.inl f.bounds)) fun _ _ => ?_
  refine passes_bind (passes_require (.inl f.formed)) fun _ _ => ?_
  refine passes_bind (passes_of f.shapes) fun _ _ => ?_
  refine passes_bind (passes_of f.asks) fun _ _ => ?_
  refine passes_bind (passes_require (.inl f.says)) fun _ _ => ?_
  refine passes_bind (passes_require (.inl fun done_ => ?_)) fun _ _ => passes_ok
  rcases done_stays goes done_ with h | ⟨n, time, late⟩
  · exact f.first h
  · exact absurd (f.inTime n time).1 (Nat.not_le_of_lt late)

/-- With what is defined and brought there, an asset is what it is today, if it is anything today. -/
theorem known_here (goes : Later c s txs t now) {b : IntentBody}
    {r : ResourceId} {d : ResourceDescriptor} (h : (s.ledgered b).definitions r = some d) : (t.ledgered b).definitions r = some d := by
  simp only [Ledgered.definitions, LedgerState.ledgered, List.find?_append] at h ⊢
  cases own : b.definitions.find? (·.resourceId = r) with
  | some x => rw [own] at h; simpa using h
  | none =>
    rw [own, Option.none_or] at h
    rw [Option.none_or]; exact definition_in_run goes.run h

theorem supply_passes (goes : Later c s txs t now) {b : IntentBody}
    {x : SupplyOf} {d : ResourceDescriptor} (h : checkSupply (t.ledgered b).definitions x = .ok d) : Passes (checkSupply (s.ledgered b).definitions x) := by
  unfold checkSupply at h ⊢
  cases e : (s.ledgered b).definitions x.resourceId with
  | none => exact passes_error (by decide)
  | some y =>
    rw [known_here goes e] at h
    simp only [bind_ok, require_ok] at h
    exact passes_bind (passes_require (.inl h.choose_spec.1)) fun _ _ => passes_ok

theorem mint_passes (goes : Later c s txs t now) {b : IntentBody}
    {speaks : PrincipalId → Bool} {x : SupplyOf} {who : PrincipalId} (h : mayMint (t.ledgered b) speaks x who = .ok ()) : Passes (mayMint (s.ledgered b) speaks x who) := by
  unfold mayMint at h ⊢
  cases e : (s.ledgered b).definitions x.resourceId with
  | none => exact passes_error (by decide)
  | some y =>
    rw [known_here goes e] at h
    simp only [bind_ok, require_ok] at h
    obtain ⟨_, one, two⟩ := h
    exact passes_bind (passes_require (.inl one)) fun _ _ => passes_require (.inl two)

/-- And what it reads is wrong today only in what may change. -/
theorem read_passes (goes : Later c s txs t now) {b : IntentBody} {l : Loaded} (h : readStage (c.at_ now) t b p = .ok l) : Passes (readStage c s b p) := by
  have r := read_ok h
  have again := h
  simp only [readStage, bind_ok, require_ok, each_ok] at again
  obtain ⟨things', hthings', _, _, _, _, _, _, _, defs, rows', hrows, _, _, _⟩ := again
  have named' := things_named hthings'
  unfold readStage
  refine passes_bind (passes_collect fun x _ => ?_) fun things hthings => ?_
  · refine passes_bind ?_ fun _ _ => passes_ok
    unfold checkThing
    split
    · exact passes_ok
    · split
      · exact passes_error (by decide)
      · exact passes_require (.inr (by decide))
  have ids : things.map (·.id) = things'.map (·.id) := (things_named hthings).trans named'.symm
  have ids' : things.map (·.id) = l.things.map (·.id) := (things_named hthings).trans (things_named r.things).symm
  refine passes_bind (passes_require (.inl r.carried)) fun _ _ => ?_
  refine passes_bind (passes_collect fun x hx => ?_) fun _ _ => ?_
  · obtain ⟨y, hy⟩ := collected r.imports x hx
    simp only [readImport, bind_ok, recode_ok, require_ok] at hy ⊢
    obtain ⟨id, hid, _, same, _, shown, rest⟩ := hy
    refine passes_bind (passes_of (recode_ok.mpr hid)) fun id' hid' => ?_
    have : id' = id := by rw [recode_ok, hid] at hid'; exact (Except.ok.inj hid').symm
    subst this
    refine passes_bind (passes_require (.inl same)) fun _ _ => ?_
    refine passes_bind (passes_of shown) fun _ _ => ?_
    have at_ : (things[x.1.ask]?).map (·.id) = (l.things[x.1.ask]?).map (·.id) := by rw [← List.getElem?_map, ← List.getElem?_map, ids']
    cases one : l.things[x.1.ask]? with
    | none => rw [one] at rest; simp [throw, throwThe, MonadExceptOf.throw] at rest
    | some u =>
      rw [one] at rest at_
      cases two : things[x.1.ask]? with
      | none => rw [two] at at_; cases at_
      | some v =>
        rw [two] at at_
        have same : v.id = u.id := by simpa using at_
        simp only [bind_ok, require_ok] at rest
        obtain ⟨_, fresh, _⟩ := rest
        refine passes_bind (passes_require (.inl ?_)) fun _ _ => passes_ok
        cases used : s.marked (.account v.id) (.imported id') with
        | none => rfl
        | some y =>
          have := marks_stay goes.run (.account v.id) (m := .imported id') rfl (by rw [used]; rfl)
          rw [same, fresh] at this; cases this
  refine passes_bind (passes_each fun raw hraw => ?_) fun _ _ => ?_
  · have := r.programs raw hraw
    exact passes_bind (passes_require (.inl this.1)) fun _ _ => passes_require (.inl this.2)
  refine passes_bind (passes_each fun d hd => ?_) fun _ _ => ?_
  · have := defs d hd
    simp only [checkDefinition, bind_ok, require_ok] at this ⊢
    obtain ⟨_, here, _, checked, _, signed, fresh, own⟩ := this
    refine passes_bind (passes_require (.inl here)) fun _ _ => ?_
    refine passes_bind (passes_of checked) fun _ _ => ?_
    refine passes_bind (passes_require (.inl (by rw [ids]; exact signed))) fun _ _ => passes_require (.inl ⟨fun x hx e => ?_, own⟩)
    cases there : s.definitions.find? (·.resourceId = d.1.resourceId) with
    | none => exact absurd e (by simpa using List.find?_eq_none.mp there x hx)
    | some y =>
      have stays := definition_in_run goes.run there
      have same := List.find?_some stays
      exact fresh y (List.mem_of_find?_eq_some stays) (by simpa using same)
  refine passes_bind ?_ fun rows _ => ?_
  · have got := r.rows
    rw [r.takes] at got
    simp only [loadRows, bind_ok, each_ok] at got
    obtain ⟨_, all, _, returns, _⟩ := got
    refine passes_bind (passes_collect fun x hx => ?_) fun _ _ => passes_bind (passes_each fun g hg => ?_) fun _ _ => passes_ok
    · obtain ⟨y, hy⟩ := collected all x hx
      cases x with
      | balance => exact passes_ok
      | row id =>
        simp only [loadRow]
        split
        · exact passes_ok
        · exact passes_error (by decide)
      | supply x =>
        simp only [loadRow, unmade, bind_ok] at hy ⊢
        obtain ⟨_, known, _⟩ := hy
        exact passes_bind (supply_passes goes known) fun _ _ => passes_ok
    · have back := returns g hg
      unfold checkReturn at back ⊢
      split
      · exact passes_ok
      · rename_i e
        rw [e] at back
        simp only [bind_ok] at back
        obtain ⟨_, known, _⟩ := back
        exact passes_bind (supply_passes goes known) fun _ _ => passes_require (.inr (by decide))
  refine passes_bind (passes_each fun g hg => ?_) fun _ _ => passes_ok
  have leave := r.leave g (r.takes ▸ hg)
  unfold checkTake at leave ⊢
  split
  · rename_i e; rw [e] at leave; exact mint_passes goes leave
  · rename_i e; rw [e] at leave; exact passes_of leave

/-- **What is refused for good stays refused.** If a ledger refuses a transition at one of the first three stages and names nothing of what may change
    (`lasts`), then no state it comes to and no later time makes the same transition good. -/
theorem refused_for_good (goes : Later c s txs t now) {e : String} {n fuel : Nat} (refused : transition c s tx = .rejected e n fuel) (good : lasts e n = true) :
    ∀ a, transition (c.at_ now) t tx ≠ .accepted a := by
  intro a h
  have st := accepted_stages h
  simp only [lasts, decide_eq_true_eq] at good
  have one := syntax_passes goes st.syntaxOk
  unfold transition at refused
  simp only at refused
  split at refused
  · rename_i x hx
    injection refused with e1; subst e1
    exact good.2 (one _ hx)
  rename_i q hq
  have same : q = a.prepared := by
    have f := syntax_ok hq; have g := syntax_ok st.syntaxOk
    obtain ⟨id, plan, brought, uses⟩ := q
    cases ha : a.prepared with
    | mk id' plan' brought' uses' =>
      rw [ha] at g
      have i : id = id' := Except.ok.inj (f.named.symm.trans g.named)
      have j : plan = plan' := Except.ok.inj (f.planned.symm.trans g.planned)
      have k : brought = brought' := f.brought.trans g.brought.symm
      have u : uses = uses' := by have a1 := f.uses; have a2 := g.uses; subst i; exact a1.trans a2.symm
      subst i j k u; rfl
  subst same
  split at refused
  · rename_i x hx
    have : authenticate c tx a.prepared.id = .ok a.statements := st.authenticOk
    rw [this] at hx; cases hx
  split at refused
  · rename_i x hx
    injection refused with e1; subst e1
    exact good.2 (read_passes goes st.readOk _ hx)
  split at refused
  · injection refused with _ e2; subst e2; omega
  split at refused
  · injection refused with _ e2; subst e2; omega
  · cases refused

/-- The same of the bytes as they came. -/
theorem received_for_good (goes : Later c s txs t now) {intent : ByteArray} {whole : Bool} {e : String} {n fuel : Nat}
    (refused : receive c s intent whole = .rejected e n fuel) (good : lasts e n = true) : ∀ a, receive (c.at_ now) t intent whole ≠ .accepted a := by
  intro a h
  unfold receive at refused h
  simp only at refused h
  split at h
  · cases h
  rename_i fits
  rw [ite_eq_right (show ¬c.maxFuel < bytesCost c.bytes c.evidence from fits)] at refused
  split at h
  · rename_i e1; rw [e1] at refused
    exact refused_for_good goes refused good _ h
  · cases h
end later

end ChronologLedger

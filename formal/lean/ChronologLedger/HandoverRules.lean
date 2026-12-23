import ChronologLedger.VaultData

/-!
# A handover, as a guard judges it

The guards of vaults come to believe the next committee of another ledger only when the committee they
believe says so (`handover` in `Vault.lean`). `accepts_handover` says what it means that one was
accepted: members of more than two thirds of that committee's weight signed the very statement.
-/

namespace ChronologLedger.Bridge

open CRL Build VaultProgram

/-- What the guard, under the reference `ref`, sees when it judges `place` in the transition `t`. -/
structure Sees (t : CheckedTx) (place : PredicateTarget) (ref : Digest32) (ctx : TransitionContext) : Prop where
  target : ctx.target = targetView place
  self : ctx.programRef = ref
  now : ctx.effectiveTimeMs = t.effectiveTimeMs
  small : t.effectiveTimeMs < 2 ^ 64
  signers : ctx.signers = t.body.requiredSigners
  logId : ctx.logId = t.body.logId
  domain : ctx.domainIdHash = hashText t.body.domainId
  inputs : ctx.inputs = t.loaded.inputs.map objectView
  refs : ctx.refInputs = t.loaded.refs.map objectView
  outputs : ctx.outputs = (t.loaded.outputs.zip t.body.proposedOutputs).map fun (o, q) => outputView o q
  deltas : ctx.resourceDeltas = t.body.resourceDeltas.map deltaView
  imports : ctx.imports = t.imports.map (importView t.sources)
  accounts : ctx.accounts = (touchedAccounts t.body).map (accountView t)
  caps : ctx.caps = t.caps
  statements : ctx.statements = t.statements.map statementView
  plan : planId t.body = .ok ctx.planId

/-- A field of what the kernel shows. -/
macro "shows" : tactic => `(tactic| simp [objectView, outputView, accountView, importView, entryView, deltaView, fields, CborVal.field?] <;> rfl)

/-- The statements `said` bring, at `time`, the handover `h` for `contract`, which believes the committee `trust` after `era`
    handovers: `h` names all three, and members of that committee who hold more than two thirds of its
    weight signed a statement that says `h`. The last state it names is not from the future. -/
structure HandsOver (said : List (Digest32 × StatementCore)) (time : Nat) (contract trust : Digest32) (era : Nat) (h : Handover) : Prop where
  here : h.contract = contract
  now : h.era = era
  past : h.last.throughMs ≤ time
  named : committeeHash h.members = .ok trust
  signed : ∃ signers : List (PrincipalId × Nat), signers.Sublist h.members ∧ (h.members.map (·.2)).sum * 2 < (signers.map (·.2)).sum * 3 ∧
    ∀ m ∈ signers, ∃ x ∈ said, x.2.typeId = handoverType ∧ m.1 ∈ x.2.signers ∧ ∃ y, decodeLedgerCbor x.2.payload = .ok y ∧ h.Is y

section rules
variable {t : CheckedTx} {place : PredicateTarget} {ref : Digest32} {ctx : TransitionContext} {red : Ty} {Δ : Scope}

theorem is_field {a : Term} {fs : List (String × Ty)} {x : Val} {i : Nat} {name : String} {τ : Ty} {Q : Val → Prop}
    (h : Is ctx red Δ a (.record fs) x) (field : fs[i]? = some (name, τ)) (val : FieldIs x name Q) : ∃ v, Is ctx red Δ (get a i) τ v ∧ Q v := by
  obtain ⟨v, hv, q⟩ := val
  exact ⟨v, is_get h field hv, q⟩

/-- What the statements say together, if anything: one handover, the same in each. -/
theorem inv_said (s : Sees t place ref ctx) {σ : Ty} {v : Val} (h : At ctx red Δ said σ (.ok v)) : σ = .option handoverTy ∧
    (v = .null ∨ ∃ y, v = someVal y ∧ conforms handoverTy y = true ∧ ∀ x ∈ t.statements, x.2.typeId = handoverType ∧ decodeLedgerCbor x.2.payload = .ok y) := by
  refine ⟨inv_match_none okNe h, ?_⟩
  obtain ⟨τ, ⟨_, g⟩ | ⟨x, g, h⟩⟩ := gives_matchOpt okNe ⟨_, h⟩
  · exact .inl (is_none.gives g)
  · obtain ⟨ty, val⟩ := is_at is_statements is_u64 [] _ _ g
    cases ty
    rw [s.statements, List.getElem?_map] at val
    cases first : t.statements[(0 : UInt64).toNat]? with
    | none => rw [first] at val; simp [someVal] at val
    | some st =>
      rw [first] at val
      have e : x = statementView st := by simpa [someVal] using val
      subst e
      have payload := is_get (i := 1) (v := .bytes st.2.payload) (is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (statementTy, statementView st))) rfl
        (by simp [statementView, fields, CborVal.field?])
      rcases gives_ite okNe h with ⟨same, h⟩ | ⟨_, h⟩
      · obtain ⟨_, h⟩ := h
        obtain ⟨_, bs, hb, _, e⟩ := inv_decode h
        obtain rfl : bs = st.2.payload := by simpa using (payload [] _ _ hb).2
        rcases e with rfl | ⟨y, rfl, dec, ok⟩
        · exact .inl rfl
        · refine .inr ⟨y, rfl, ok, fun x hx => ?_⟩
          obtain ⟨p, h⟩ := holds_every is_statements same (statementView x) (by rw [s.statements]; exact List.mem_map.mpr ⟨x, hx, rfl⟩)
          obtain ⟨kind, says⟩ := holds_and2 h
          have inS := is_bound (ctx := ctx) (red := red) (Δ := p :: (statementTy, statementView st) :: Δ) (p := (statementTy, statementView x))
          refine ⟨holds_eq_bytes (is_get (i := 3) inS rfl (by simp [statementView, fields, CborVal.field?])) is_id kind, ?_⟩
          rw [holds_eq_bytes (is_get (i := 1) (v := .bytes x.2.payload) inS rfl (by simp [statementView, fields, CborVal.field?])) payload.push2 says]
          exact dec
      · exact .inl (is_none.gives h)

private theorem sum_filter {α : Type} (p : α → Prop) [DecidablePred p] (w : α → Nat) : ∀ zs : List α,
    (zs.map fun z => if p z then w z else 0).sum = ((zs.filter (p ·)).map w).sum
  | [] => rfl
  | z :: zs => by by_cases h : p z <;> simp [h, sum_filter p w zs]

/-- More than two thirds, counted exactly. -/
theorem holds_twoThirds (s : Sees t place ref ctx) {a : Term} {ms : List (PrincipalId × Nat)} {x : Val} (hm : Is ctx red Δ a committeeTy x) (are : MembersAre ms x)
    (h : Holds ctx red Δ (twoThirds a)) : ∃ signers : List (PrincipalId × Nat), signers.Sublist ms ∧ (ms.map (·.2)).sum * 2 < (signers.map (·.2)).sum * 3 ∧
      ∀ m ∈ signers, ∃ x ∈ t.statements, m.1 ∈ x.2.signers := by
  classical
  obtain ⟨zs, rfl, rfl, few, each_⟩ := are
  have small : ∀ zs : List ((PrincipalId × Nat) × Val), (∀ z ∈ zs, MemberIs z.1 z.2) → (zs.map (·.1.2)).sum ≤ zs.length * 2 ^ 64 := by
    intro zs
    induction zs with
    | nil => simp
    | cons z zs ih =>
      intro h
      have one := (h z List.mem_cons_self).1
      have rest := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have fits := small zs each_
  have weigh : ∀ {Δ : Scope} {z : (PrincipalId × Nat) × Val} {y : Val}, z ∈ zs → Gives ctx red ((memberRowTy, z.2) :: Δ) (weight (bound Δ.length)) (.ok y) → asNat y = some z.1.2 := by
    intro Δ z y hz g
    have is := each_ z hz
    rw [(is_wide (is_get (i := 1) is_bound rfl is.weight)).gives g, asNat_u256, Nat.mod_eq_of_lt (by have := is.1; omega)]
  unfold twoThirds has at h
  obtain ⟨τ, ⟨_, h⟩ | ⟨two, g, h⟩⟩ := gives_matchOpt okNe h
  · exact (no_holds h).elim
  obtain ⟨σ, ⟨_, h⟩ | ⟨three, g', h⟩⟩ := gives_matchOpt okNe h
  · exact (no_holds h).elim
  obtain ⟨_, all_, is2⟩ := gives_mul (by decide) ⟨_, g⟩
  obtain ⟨b, e, total⟩ := total_eq (view := Prod.snd) (fun z => z.1.2) hm (fun z hz p y g => weigh hz g) (by omega) all_
  have is2 := is2 b e
  obtain ⟨_, some_, is3⟩ := gives_mul (by decide) ⟨_, g'⟩
  obtain ⟨b', e', most⟩ := total_le (view := Prod.snd) (fun z => if ∃ x ∈ t.statements, z.1.1 ∈ x.2.signers then z.1.2 else 0) hm.push (fun z hz p y g => by
    rcases gives_ite okNe g with ⟨signs, g⟩ | ⟨_, g⟩
    · obtain ⟨x, hx, q, h⟩ := holds_any is_statements signs
      rw [s.statements] at hx
      obtain ⟨st, mem, rfl⟩ := List.mem_map.mp hx
      have inS := is_bound (ctx := ctx) (red := red) (Δ := q :: (memberRowTy, z.2) :: p :: (τ, two) :: Δ) (p := (statementTy, statementView st))
      have who := holds_contains (is_get (i := 2) (v := byteStrings st.2.signers) inS rfl (by simp [statementView, fields, CborVal.field?]))
        ((is_get (i := 0) is_bound rfl (each_ z hz).id).push2) h
      exact ⟨z.1.2, weigh hz g, by rw [ite_eq_left ⟨st, mem, who⟩]; exact Nat.le_refl _⟩
    · rw [is_u256.gives g]
      exact ⟨0, by rw [asNat_u256], Nat.zero_le _⟩) some_
  have is3 := is3 b' e'
  have more := holds_lt is_bound' is_bound is2 is3 h
  rw [sum_filter (fun z : (PrincipalId × Nat) × Val => ∃ x ∈ t.statements, z.1.1 ∈ x.2.signers) (fun z => z.1.2)] at most
  refine ⟨(zs.filter (fun z => ∃ x ∈ t.statements, z.1.1 ∈ x.2.signers)).map Prod.fst, List.filter_sublist.map _, ?_, fun m hm => ?_⟩
  · simp only [List.map_map]
    have e : (zs.map ((·.2) ∘ Prod.fst)) = zs.map fun z => z.1.2 := rfl
    have e' : ((zs.filter (fun z => ∃ x ∈ t.statements, z.1.1 ∈ x.2.signers)).map ((·.2) ∘ Prod.fst)) = (zs.filter (fun z => ∃ x ∈ t.statements, z.1.1 ∈ x.2.signers)).map fun z => z.1.2 := rfl
    rw [e, e']
    omega
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
    simpa using (List.mem_filter.mp hz).2

/-- **A handover that is not refused** was signed by the committee it hands over from. Without one, the
    guard goes the other way. -/
theorem accepts_handover (s : Sees t place ref ctx) {contract trust era otherwise : Term} {next : Term → Term} {C T : Digest32} {E : Nat}
    (hc : Is ctx red Δ contract .bytes32 (.bytes C)) (ht : Is ctx red Δ trust .bytes32 (.bytes T)) (he : Is ctx red Δ era .u64 (.uint E))
    (h : CRL.Accepts ctx red Δ (handover contract trust era otherwise next)) : CRL.Accepts ctx red Δ otherwise ∨
      ∃ H y, Handover.Is H y ∧ HandsOver t.statements t.effectiveTimeMs C T E H ∧ CRL.Accepts ctx red ((handoverTy, y) :: Δ) (next (bound Δ.length)) := by
  obtain ⟨τ, ⟨_, h⟩ | ⟨y, g, h⟩⟩ := gives_matchOpt doneNe h
  · exact .inl h
  obtain ⟨ty, e⟩ := inv_said s g
  cases ty
  rcases e with e | ⟨y', e, ok, all_⟩
  · simp [someVal] at e
  obtain rfl : y = y' := by simpa [someVal] using e
  rcases gives_ite doneNe h with ⟨test, h⟩ | ⟨_, h⟩
  · obtain ⟨H, isH⟩ := Handover.read (d := 29) ok
    have inH := is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (handoverTy, y))
    obtain ⟨here, now, past, named, most⟩ := holds_all test
    obtain ⟨_, i0, e0⟩ := is_field (i := 0) inH rfl isH.1
    obtain ⟨_, i1, e1⟩ := is_field (i := 1) inH rfl isH.2.1
    obtain ⟨from_, i2, are⟩ := is_field (i := 2) inH rfl isH.2.2.1
    cases e0; cases e1
    obtain ⟨signers, some_, more, signed⟩ := holds_twoThirds s i2 are most
    refine .inr ⟨H, y, isH, ⟨holds_eq_bytes i0 hc.push here, holds_eq_uint i1 he.push now, ?_, ?_, signers, some_, more, fun m hm => ?_⟩, h⟩
    · obtain ⟨_, i3, isL⟩ := is_field (i := 3) inH rfl isH.2.2.2.1
      obtain ⟨_, i4, e4⟩ := is_field (i := 1) i3 rfl isL.2
      cases e4
      exact s.now ▸ holds_le i4 is_now rfl rfl past
    · obtain ⟨_, named⟩ := named
      obtain ⟨_, _, _, _, gx, gy, e⟩ := inv_eq named
      obtain ⟨bs, enc, rfl⟩ := gives_digestOf (is_record (fs := [(committeeTag, committeeTy)]) (ts := [_]) (vs := [_]) ⟨⟨_, i2⟩, trivial⟩) ⟨_, gx⟩
      cases (ht.push [] _ _ gy).2
      have same : sha256 bs = T := by
        have e : valEq 33 (.bytes (sha256 bs)) (.bytes T) = true := by simpa using e.symm
        exact ((CborVal.bytes.injEq _ _).mp (valEq_bytes e)).symm
      obtain ⟨zs, ms, rfl, _, each_⟩ := are
      have enc : encodeLedgerCbor (fields [(committeeTag, .array (zs.map Prod.snd))]) = .ok bs := enc
      rw [encode_rows committeeTag "weight" "id" Prod.snd (fun z => memberRow z.1.1 z.1.2) zs fun z hz => (each_ z hz).2.imp id fun e => ⟨_, _, e, rfl⟩] at enc
      have rows : H.members.map (fun m => memberRow m.1 m.2) = zs.map fun z => memberRow z.1.1 z.1.2 := by rw [ms, List.map_map]; rfl
      rw [committeeHash, rows, enc, ← same]
      rfl
    · obtain ⟨x, hx, who⟩ := signed m hm
      exact ⟨x, hx, (all_ x hx).1, who, y, (all_ x hx).2, isH⟩
  · exact (no_reject h).elim

end rules

end ChronologLedger.Bridge

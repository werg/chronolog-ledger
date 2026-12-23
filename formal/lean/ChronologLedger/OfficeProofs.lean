import ChronologLedger.TreasuryProofs
import ChronologLedger.Office

/-!
# What an office guarantees

For every accepted transition, whatever else it does: nothing is done with an office or in its name
unless enough different people who have its role on the log agreed to this very transition
(`office_agrees`). Nobody counts twice, whether they sign, approve, or do both.
-/

namespace ChronologLedger

namespace CRL
open Build
variable {ctx : TransitionContext} {red : Ty} {Δ : Scope} {a b t : Term} {τ : Ty} {v w : Val}

theorem inv_or_value {a b : Expr} {Γ : List Ty} {ρ : Env} (h : Ev ctx red Γ ρ (.or a b) τ v) :
    ((∃ σ, Ev ctx red Γ ρ a σ (.bool true)) ∧ v = .bool true) ∨
    (∃ σ, Ev ctx red Γ ρ a σ (.bool false)) ∧ ∃ σ, Ev ctx red Γ ρ b σ v := by
  obtain ⟨n, m, x, hc, _, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨p, hp, q, hq, _, _, rfl⟩ := hc
  change (branch (.or a b) p.ty [compileAt m q] ctx ρ ((compileAt m p).run ctx ρ).value).value = _ at hv
  cases e : ((compileAt m p).run ctx ρ).value with
  | ok w =>
    rw [e] at hv
    cases w with
    | bool t => cases t with
      | false => exact .inr ⟨⟨_, n, m, p, hp, rfl, e⟩, _, n, m, q, hq, rfl, hv⟩
      | true => cases hv; exact .inl ⟨⟨_, n, m, p, hp, rfl, e⟩, rfl⟩
    | _ => change EvalResult.typeErr = _ at hv; cases hv
  | _ => rw [e] at hv; change EvalResult.typeErr = _ at hv; cases hv

theorem fails_or2 (h : Fails ctx red Δ (or2 a b)) : Fails ctx red Δ a ∧ Fails ctx red Δ b := by
  obtain ⟨_, h⟩ := h
  rcases inv_or_value h with ⟨_, e⟩ | h
  · cases e
  · exact h

/-- `any` held of no element: the step is `held ∨ test`. -/
theorem folds_none {test : Val → Prop} {one : Val → Val → Val → Prop} (step : ∀ x a b, one x a b → b = .bool false → a = .bool false ∧ test x)
    {xs : List Val} {acc out : Val} (h : Folds one xs acc out) (e : out = .bool false) : acc = .bool false ∧ ∀ x ∈ xs, test x := by
  induction h with
  | nil => exact ⟨e, by simp⟩
  | @cons x xs acc next out s _ ih =>
    obtain ⟨e, rest⟩ := ih e
    obtain ⟨before, here⟩ := step _ _ _ s e
    refine ⟨before, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact here
    · exact rest y hy

theorem fails_any {n : Nat} {xs : List Val} {test : Term → Term} (is : Is ctx red Δ t (.vec τ n) (.array xs))
    (h : Fails ctx red Δ (any t test)) : ∀ x ∈ xs, ∃ p, Fails ctx red ((τ, x) :: p :: Δ) (test (bound (Δ.length + 1))) := by
  obtain ⟨σ, acc, _, folds⟩ := gives_fold is h
  exact (folds_none (test := fun x => ∃ p, Fails ctx red ((τ, x) :: p :: Δ) (test (bound (Δ.length + 1)))) (fun x a b g e => by
    subst e
    obtain ⟨before, here⟩ := fails_or2 g
    exact ⟨(is_bound'.gives before).symm, _, here⟩) folds rfl).2

theorem fails_signedBy {who : ByteArray} (is : Is ctx red Δ t τ (.bytes who)) (h : Fails ctx red Δ (signedBy t)) : who ∉ ctx.signers := fun mem => by
  obtain ⟨p, f⟩ := fails_any (test := fun y => eq y t) (xs := ctx.signers.map .bytes) is_signers h (.bytes who) (List.mem_map_of_mem mem)
  have := fails_eq is_bound is.push2 f
  simp [valEq] at this

private theorem decode_val {ρ : Env} {ty τ : Ty} {e : Expr} {raw : ByteArray} {y v : Val} (h : (evalOp ctx ρ (.decodeDatum ty e) τ [.bytes raw]).value = .ok v)
    (dec : decodeLedgerCbor raw = .ok y) (ok : conforms ty y = true) : v = someVal y := by
  simp only [evalOp] at h
  split at h
  · simpa [dec, ok, eq_comm] using h
  · cases h

/-- What decodes to a value of the type is read as that value, never as nothing. -/
theorem decode_reads {ty σ : Ty} {raw : ByteArray} {y : Val} (is : Is ctx red Δ t σ (.bytes raw)) (dec : decodeLedgerCbor raw = .ok y) (ok : conforms ty y = true) :
    Is ctx red Δ (decode ty t) (.option ty) (someVal y) := fun Δ' _ _ g => by
  change Ev ctx red _ _ (.decodeDatum ty (t _)) _ _ at g
  obtain ⟨n, m, x, hc, ht, hv⟩ := layer g okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨p, hp, _, _, rfl⟩ := hc
  obtain ⟨z, hz, e⟩ := strict1 hv okNe
  cases (is Δ' _ _ ⟨n, m, p, hp, rfl, hz⟩).2
  exact ⟨ht.symm, decode_val e dec ok⟩

end CRL

open CRL Build Bridge Kit TreasuryProgram

namespace OfficeProgram

/-- `s` is `who`'s own approval of the plan `plan`. -/
def Approves (plan : Digest32) (s : StatementCore) (who : PrincipalId) : Prop := s.typeId = treasuryApprovalType ∧ s.signers = [who] ∧
  ∃ y, decodeLedgerCbor s.payload = .ok y ∧ conforms approvalTy y = true ∧ FieldIs y "plan" (BytesIs plan)

section rules
variable {ctx : TransitionContext} {red : Ty} {Δ : Scope} {a b d : Term} {dv w : Val} {t : CheckedTx} {place : PredicateTarget} {ref : Digest32}
  {x : Digest32 × StatementCore} {who : PrincipalId}

theorem is_first (ha : Is ctx red Δ a statementTy (statementView x)) :
    Is ctx red Δ (signerOf a) (.option .bytes32) ((((x.2.signers.map CborVal.bytes))[0]?.map someVal).getD .null) :=
  is_at (is_get (i := 2) (v := byteStrings x.2.signers) ha rfl (by shows)) is_u64

theorem holds_approval (ha : Is ctx red Δ a statementTy (statementView x)) (h : CRL.Holds ctx red Δ (approval a)) : ∃ who, Approves ctx.planId x.2 who := by
  obtain ⟨kind, one, says⟩ := holds_all h
  have len := holds_len (xs := x.2.signers.map .bytes) (is_get (i := 2) (v := byteStrings x.2.signers) ha rfl (by shows)) one
  obtain ⟨who, e⟩ := List.length_eq_one_iff.mp (by simpa using len)
  obtain ⟨y, dec, ok, h⟩ := holds_decode (is_get (i := 1) (v := .bytes x.2.payload) ha rfl (by shows)) says
  obtain ⟨plan, hp⟩ := read_field (d := 32) (fs := [("plan", .bytes32)]) ok (name := "plan") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, i0, rfl⟩ := is_field (i := 0) (is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (approvalTy, y))) rfl hp
  have same := holds_eq_bytes i0 is_plan h
  exact ⟨who, holds_eq_bytes (is_get (i := 3) (v := .bytes x.2.typeId) ha rfl (by shows)) is_id kind, e, y, dec, ok, same ▸ hp⟩

/-- An approval is never taken for none. -/
theorem approval_counts (ha : Is ctx red Δ a statementTy (statementView x)) (is : Approves ctx.planId x.2 who) : ¬ Fails ctx red Δ (approval a) := fun h => by
  obtain ⟨kind, one, y, dec, ok, plan⟩ := is
  rcases fails_and2 h with f | ⟨_, h⟩
  · have := fails_eq (is_get (i := 3) (v := .bytes x.2.typeId) ha rfl (by shows)) is_id f
    simp [kind, valEq] at this
  rcases fails_and2 h with f | ⟨_, h⟩
  · obtain ⟨_, f⟩ := f
    obtain ⟨_, _, _, _, gx, gy, e⟩ := inv_eq f
    cases is_len (is_get (i := 2) (v := byteStrings x.2.signers) ha rfl (by shows)) ⟨_, gx⟩
    cases (is_u64 [] _ _ gy).2
    simp [one, valEq] at e
  · have f : CRL.Fails ctx red Δ (has (decode approvalTy (get a 1)) fun a => eq (get a 0) (const .ctxPlanId)) := h
    rcases is_matchOpt okNe (decode_reads (is_get (i := 1) (v := .bytes x.2.payload) ha rfl (by shows)) dec ok) f with ⟨e, _⟩ | ⟨z, e, h⟩
    · cases e
    · have e : y = z := by simpa [someVal] using e
      subst e
      obtain ⟨_, i0, rfl⟩ := is_field (i := 0) (is_bound (ctx := ctx) (red := red) (Δ := Δ) (p := (approvalTy, y))) rfl plan
      have := fails_eq i0 is_plan h
      simp [valEq] at this

/-- A count adds no more than one for each element the test held of. -/
theorem countFrom_le {α : Type} {n : Nat} {xs : List α} {view : α → Val} {start : Term} {test : Term → Term} {P : α → Prop} {τ : Ty}
    (is : Is ctx red Δ a (.vec τ n) (.array (xs.map view)))
    (tests : ∀ y ∈ xs, ∀ q, CRL.Holds ctx red ((τ, view y) :: q :: Δ) (test (bound (Δ.length + 1))) → P y)
    (starts : ∀ v, Gives ctx red Δ start (.ok v) → ∃ k, v = .uint k)
    (h : Gives ctx red Δ (countFrom a start test) (.ok w)) :
    ∃ k m, Gives ctx red Δ start (.ok (.uint k)) ∧ w = .uint m ∧ ∃ sub : List α, sub.Sublist xs ∧ (∀ y ∈ sub, P y) ∧ m ≤ k + sub.length := by
  obtain ⟨σ, acc, hi, folds⟩ := gives_fold is h
  obtain ⟨k, hk⟩ := starts _ ⟨_, hi⟩
  have counts : ∀ k, acc = .uint k → ∃ m, w = .uint m ∧ ∃ sub : List α, sub.Sublist xs ∧ (∀ y ∈ sub, P y) ∧ m ≤ k + sub.length := by
    clear is hi starts h hk
    generalize hvs : xs.map view = vs at folds
    induction folds generalizing xs with
    | nil acc => cases List.map_eq_nil_iff.mp hvs; intro k hk; exact ⟨k, hk, [], List.nil_sublist _, by simp, by simp⟩
    | @cons v vs acc next out step _ ih =>
      obtain ⟨x, xs, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hvs
      rintro k rfl
      have ih := ih (xs := xs) (fun y hy => tests y (List.mem_cons_of_mem _ hy)) rfl
      have skip : next = .uint k → ∃ m, out = .uint m ∧ ∃ sub : List α, sub.Sublist (x :: xs) ∧ (∀ y ∈ sub, P y) ∧ m ≤ k + sub.length := fun e => by
        obtain ⟨m, e, sub, some_, all_, le⟩ := ih k e
        exact ⟨m, e, sub, some_.cons _, all_, le⟩
      rcases gives_ite okNe step with ⟨yes_, g⟩ | ⟨_, g⟩
      · obtain ⟨_, ⟨_, g⟩ | ⟨y, sum, g⟩⟩ := gives_matchOpt okNe g
        · exact skip (is_bound'.gives g)
        · obtain ⟨_, _, _, _, gx, gy, _, e⟩ := inv_add sum
          cases is_bound'.gives ⟨_, gx⟩
          cases (is_u64 (n := 1)).gives ⟨_, gy⟩
          have one : (1 : UInt64).toNat = 1 := rfl
          have e : someVal y = if k + 1 < 2 ^ 64 then someVal (.uint (k + 1)) else .null := by simpa [arith, asNat, one, eq_comm] using e
          split at e
          · have e : y = .uint (k + 1) := by simpa [someVal] using e
            subst e
            obtain ⟨m, e, sub, some_, all_, le⟩ := ih _ (is_bound.gives g)
            refine ⟨m, e, x :: sub, some_.cons_cons _, fun y hy => ?_, by simp only [List.length_cons]; omega⟩
            rcases List.mem_cons.mp hy with rfl | hy
            · exact tests _ List.mem_cons_self _ yes_
            · exact all_ y hy
          · cases e
      · exact skip (is_bound'.gives g)
  obtain ⟨m, e, sub, rest⟩ := counts k hk
  subst hk
  exact ⟨k, m, ⟨_, hi⟩, e, sub, rest⟩

theorem holds_hasRoleOf {role : ByteArray} {σ σ' : Ty} (ha : Is ctx red Δ a σ (.bytes who)) (hb : Is ctx red Δ b σ' (.bytes role)) (h : CRL.Holds ctx red Δ (hasRoleOf a b)) :
    (who, role) ∈ ctx.caps := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, _, _, _, g, g', e⟩ := inv_hasCap h
  cases (ha [] _ _ g).2
  cases (hb [] _ _ g').2
  simpa using e.symm

/-- No two approvals of the plan name the same person. -/
theorem holds_once (h : CRL.Holds ctx red Δ (every (const .ctxStatements) fun s => or2 (not (approval s))
      (eq (countFrom (const .ctxStatements) (u64 0) fun t => and2 (approval t) (eq (signerOf t) (signerOf s))) (u64 1))))
    (sees : Sees t place ref ctx) {who : PrincipalId} (p : Digest32 × StatementCore → Bool) (all_ : ∀ x, p x = true → Approves ctx.planId x.2 who) :
    t.statements.countP p ≤ 1 := by
  by_cases some_ : ∃ x ∈ t.statements, p x = true
  · obtain ⟨x, mem, hx⟩ := some_
    have named := all_ x hx
    obtain ⟨q, h⟩ := holds_every is_statements h (statementView x) (by rw [sees.statements]; exact List.mem_map_of_mem mem)
    have inS := is_bound (ctx := ctx) (red := red) (Δ := q :: Δ) (p := (statementTy, statementView x))
    rcases holds_or2 h with none_ | h
    · exact absurd (holds_not none_) (approval_counts inS named)
    · obtain ⟨_, h⟩ := h
      obtain ⟨_, _, _, _, gx, gy, e⟩ := inv_eq h
      cases (is_u64 [] _ _ gy).2
      have inAll := is_statements (ctx := ctx) (red := red) (Δ := (statementTy, statementView x) :: q :: Δ)
      rw [sees.statements] at inAll
      obtain ⟨m, rfl, ge⟩ := count_ge (view := statementView) (test := fun t => and2 (approval t) (eq (signerOf t) (signerOf (bound (Δ.length + 1))))) p inAll (fun y _ hy r f => by
        have inT := is_bound (ctx := ctx) (red := red) (Δ := r :: (statementTy, statementView x) :: q :: Δ) (p := (statementTy, statementView y))
        have other := all_ y hy
        rcases fails_and2 f with f | ⟨_, f⟩
        · exact approval_counts inT other f
        · have := fails_eq (is_first inT) (is_first inS.push2) f
          simp [other.2.1, named.2.1, someVal, valEq] at this) ⟨_, gx⟩
      have one : (1 : UInt64).toNat = 1 := rfl
      have := valEq_uint (d := 32) (x := m) (by simpa only [CborVal.bool.injEq] using e.symm)
      simp only [CborVal.uint.injEq] at this
      omega
  · rw [List.countP_eq_zero.mpr fun x hx hp => some_ ⟨x, hx, hp⟩]
    omega

/-- So many different people who have `role` on the log agreed: each signed the transition, or approved
    its plan apart. -/
def Holders (t : CheckedTx) (role : ByteArray) (threshold : Nat) : Prop :=
  ∃ ps : List PrincipalId, ps.Nodup ∧ threshold ≤ ps.length ∧ ∀ p ∈ ps, (p, role) ∈ t.caps ∧ Agreed t p

theorem nodup_map {α β : Type} [DecidableEq β] (f : α → β) : ∀ {xs : List α}, (∀ b, xs.countP (fun x => f x = b) ≤ 1) → (xs.map f).Nodup
  | [], _ => by simp
  | x :: xs, once => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun mem => ?_, nodup_map f fun b => ?_⟩
    · obtain ⟨y, hy, e⟩ := List.mem_map.mp mem
      have := once (f x)
      have pos : 0 < xs.countP (fun z => f z = f x) := List.countP_pos_iff.mpr ⟨y, hy, by simpa using e⟩
      simp only [List.countP_cons, decide_true, ↓reduceIte] at this
      omega
    · have := once b
      rw [List.countP_cons] at this
      omega

theorem accepts_agreed (sees : Sees t place ref ctx) (ids : t.body.requiredSigners.Nodup) {role : ByteArray} {n : Nat}
    (hr : Is ctx red Δ (get d 0) (.bytes 64) (.bytes role)) (hn : Is ctx red Δ (get d 1) .u64 (.uint n))
    (h : CRL.Accepts ctx red Δ (rules [
      (every (const .ctxStatements) fun s => or2 (not (approval s))
        (eq (countFrom (const .ctxStatements) (u64 0) fun t => and2 (approval t) (eq (signerOf t) (signerOf s))) (u64 1)), 1322),
      (le (get d 1) (countFrom (const .ctxStatements) (countFrom (const .ctxSigners) (u64 0) fun who => hasRoleOf who (get d 0)) (approved d)), 1323)])) :
    Holders t role n := by
  obtain ⟨once, enough⟩ : CRL.Holds ctx red Δ _ ∧ CRL.Holds ctx red Δ _ := accepts_rules h
  obtain ⟨_, _, k, q, gx, gy, ex, ey, le⟩ := holds_le_of enough
  cases hn.gives gx
  have inAll := is_statements (ctx := ctx) (red := red) (Δ := Δ)
  rw [sees.statements] at inAll
  have signs : ∀ v, Gives ctx red Δ (countFrom (const .ctxSigners) (u64 0) fun who => hasRoleOf who (get d 0)) (.ok v) →
      ∃ m, v = .uint m ∧ ∃ sub : List PrincipalId, sub.Sublist ctx.signers ∧ (∀ y ∈ sub, (y, role) ∈ ctx.caps) ∧ m ≤ sub.length := fun v g => by
    obtain ⟨k, m, g0, e, sub, some_, all_, le⟩ := countFrom_le (xs := ctx.signers) (view := .bytes) (P := fun y => (y, role) ∈ ctx.caps) is_signers
      (fun y _ q h => holds_hasRoleOf is_bound hr.push2 h) (fun v g => ⟨_, is_u64.gives g⟩) g
    cases is_u64.gives g0
    exact ⟨m, e, sub, some_, all_, by simpa using le⟩
  obtain ⟨k', m, g0, rfl, apart, someApart, allApart, le'⟩ := countFrom_le (P := fun x : Digest32 × StatementCore => ∃ who, Approves ctx.planId x.2 who ∧ (who, role) ∈ ctx.caps ∧ who ∉ ctx.signers)
    inAll (fun x _ q h => by
      have inS := is_bound (ctx := ctx) (red := red) (Δ := q :: Δ) (p := (statementTy, statementView x))
      obtain ⟨approves, h⟩ := holds_and2 h
      obtain ⟨who, named⟩ := holds_approval inS approves
      obtain ⟨y, e, h⟩ := holds_has (is_first inS) h
      have e : y = .bytes who := by simpa [named.2.1, someVal, eq_comm] using e
      subst e
      obtain ⟨has_, notSigned⟩ := holds_and2 h
      exact ⟨who, named, holds_hasRoleOf is_bound (hr.inside [_, _, _]) has_, fails_signedBy is_bound (holds_not notSigned)⟩)
    (fun v g => let ⟨m, e, _⟩ := signs v g; ⟨m, e⟩) gy
  obtain ⟨_, e, signed, someSigned, allSigned, le''⟩ := signs _ g0
  cases e; cases ex; cases ey
  let person := fun x : Digest32 × StatementCore => x.2.signers.headD default
  have is_person : ∀ x who, Approves ctx.planId x.2 who → person x = who := fun x who h => by simp [person, h.2.1]
  refine ⟨signed ++ apart.map person, List.nodup_append.mpr ⟨someSigned.nodup (sees.signers ▸ ids), nodup_map person fun who => ?_, ?_⟩, ?_, ?_⟩
  · classical
    refine Nat.le_trans ?_ (holds_once once sees (who := who) (fun x => decide (Approves ctx.planId x.2 who)) (by simp))
    refine Nat.le_trans (List.countP_mono_left fun x hx e => ?_) someApart.countP_le
    obtain ⟨who', named, _⟩ := allApart x hx
    have : who' = who := by rw [← is_person x who' named]; simpa using e
    simpa using this ▸ named
  · rintro a ha _ hb rfl
    obtain ⟨x, hx, e⟩ := List.mem_map.mp hb
    obtain ⟨who, named, _, notSigned⟩ := allApart x hx
    rw [is_person x who named] at e
    exact notSigned (e ▸ someSigned.subset ha)
  · simp only [List.length_append, List.length_map]; omega
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ⟨sees.caps ▸ allSigned p hp, .inl (sees.signers ▸ someSigned.subset hp)⟩
    · obtain ⟨x, hx, e⟩ := List.mem_map.mp hp
      obtain ⟨who, named, has_, _⟩ := allApart x hx
      rw [is_person x who named] at e
      subst e
      obtain ⟨kind, one, y, dec, _, plan⟩ := named
      exact ⟨sees.caps ▸ has_, .inr ⟨x, someApart.subset hx, kind, by rw [one]; exact List.mem_singleton_self _, y, dec, _, sees.plan, plan⟩⟩

end rules

section accepted
variable {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} {o : VersionedObject} {ref : Digest32}

/-- **Nothing is done with an office or in its name unless enough holders of its role agreed to this
    transition.** In any accepted transition, whatever else it does, where an object guarded by the
    office program is spent, its accounts are drawn on, or an allowance over them is granted or revoked,
    at least as many different people as its datum asks for have its role on the log as the transition is
    judged, and each signed the transition or approved its plan.

    `known` says the ledger's program under the guard's reference is the office program. -/
theorem office_agrees (h : transition c s tx = .accepted a) {place : PredicateTarget} (name : InItsName (seen c s tx a) o place)
    (guard : o.ownership.program = some ref) (known : (knownTo s tx.body a.authorized.published).program ref = some office) :
    ∃ d role n, decodeLedgerCbor o.datum = .ok d ∧ FieldIs d "role" (BytesIs role) ∧ FieldIs d "threshold" (NatIs n) ∧ Holders (seen c s tx a) role n := by
  obtain ⟨judged, datum⟩ := name_judged h name guard
  obtain ⟨ctx, raw, τ, sees, hraw, dec, ok, _, _, res⟩ := ran_sees known judged
  cases datum.symm.trans hraw
  obtain ⟨role, hr⟩ := read_field (d := 32) (fs := [("role", .bytes 64), ("threshold", .u64)]) ok (name := "role") (t := .bytes 64) (P := BytesIs) (by simp) (fun {x} h => by
    cases x with
    | bytes b => exact ⟨b, rfl⟩
    | _ => simp [conformsAt] at h)
  obtain ⟨n, hn⟩ := read_field (d := 32) (fs := [("role", .bytes 64), ("threshold", .u64)]) ok (name := "threshold") (t := .u64) (by simp) read_nat
  refine ⟨_, role, n, dec, hr, hn, ?_⟩
  have ids := sortedIds_nodup (syntax_ok (accepted_stages h).syntaxOk).2.1.2.1
  have run : CRL.Accepts ctx unitTy [(unitTy, ctx.redeemerVal), (officeDatumTy, ctx.targetDatumVal)] body := ⟨_, res⟩
  have it := is_target (ctx := ctx) (red := unitTy) (Δ := [(unitTy, ctx.redeemerVal), (officeDatumTy, ctx.targetDatumVal)])
  rw [sees.target] at it
  have hd : Is ctx unitTy [(unitTy, ctx.redeemerVal), (officeDatumTy, ctx.targetDatumVal)] (bound 0) officeDatumTy ctx.targetDatumVal :=
    (is_bound (Δ := []) (p := (officeDatumTy, ctx.targetDatumVal))).push
  obtain ⟨_, i0, rfl⟩ := is_field (i := 0) hd rfl hr
  obtain ⟨_, i1, rfl⟩ := is_field (i := 1) hd rfl hn
  cases place with
  | grant i => exact accepts_agreed sees ids i0.push i1.push (gives_case doneNe it (k := 0) rfl (by decide) run rfl)
  | input i => exact accepts_agreed sees ids i0.push i1.push (gives_case doneNe it (k := 1) rfl (by decide) run rfl)
  | revocation i => exact accepts_agreed sees ids i0.push i1.push (gives_case doneNe it (k := 4) rfl (by decide) run rfl)
  | withdrawal i => exact accepts_agreed sees ids i0.push i1.push (gives_case doneNe it (k := 5) rfl (by decide) run rfl)
  | _ => exact name.elim

end accepted
end OfficeProgram
end ChronologLedger

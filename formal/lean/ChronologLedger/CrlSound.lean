import ChronologLedger.CrlEval
import ChronologLedger.Rules

/-!
# Reading an accepted program back

A checked program that ran to a result did so construct by construct. Each lemma here takes one
construct whose evaluation gave a result apart into what its parts gave, so that acceptance of a
concrete program becomes facts about the values it was run on. Only this direction is needed: what
an accepted transition implies.
-/

namespace ChronologLedger.CRL

variable {ctx : TransitionContext} {red : Ty}

/-- `e` checks at type `τ` under `Γ`, and its plan on `ρ` gives `r`. -/
def Res (ctx : TransitionContext) (red : Ty) (Γ : List Ty) (ρ : Env) (e : Expr) (τ : Ty) (r : EvalResult) : Prop :=
  ∃ n m x, checkAt red n Γ e = some x ∧ x.ty = τ ∧ ((compileAt m x).run ctx ρ).value = r

/-- `e` evaluates to the value `v`. -/
abbrev Ev (ctx : TransitionContext) (red : Ty) (Γ : List Ty) (ρ : Env) (e : Expr) (τ : Ty) (v : Val) : Prop :=
  Res ctx red Γ ρ e τ (.ok v)

theorem guard_some {c : Prop} [Decidable c] {u : Unit} : (guard c : Option Unit) = some u ↔ c := by
  by_cases h : c <;> simp [guard, h, failure, pure]

/-- One layer of a checked, evaluated expression. -/
theorem layer {Γ : List Ty} {ρ : Env} {e : Expr} {τ : Ty} {r : EvalResult} (h : Res ctx red Γ ρ e τ r) (ne : r ≠ .typeErr) :
    ∃ n m x, inferNode red (checkAt red n) Γ e = some x ∧ x.ty = τ ∧
      ((buildPlan x.expr ((x.children.head?.map (·.ty)).getD .outcome) (x.children.map (compileAt m))).run ctx ρ).value = r := by
  obtain ⟨n, m, x, hc, ht, hv⟩ := h
  cases n with
  | zero => simp [checkAt] at hc
  | succ n =>
    cases m with
    | zero => exact absurd hv.symm (by simpa [compileAt, Measured.skip] using ne)
    | succ m => exact ⟨n, m, x, hc, ht, hv⟩

/-! ## Strict operations -/

theorem strict0 {op : Expr} {ty : Ty} {ρ : Env} {r : EvalResult} (h : ((strictPlan op ty []).run ctx ρ).value = r) :
    (evalOp ctx ρ op ty []).value = r := h

theorem strict1 {op : Expr} {ty : Ty} {p : Plan} {ρ : Env} {r : EvalResult}
    (h : ((strictPlan op ty [p]).run ctx ρ).value = r) (ne : r ≠ .typeErr) :
    ∃ v, (p.run ctx ρ).value = .ok v ∧ (evalOp ctx ρ op ty [v]).value = r := by
  simp only [strictPlan, Measured.charge, Measured.thenDo, evalArgs] at h
  cases hp : (p.run ctx ρ).value with
  | ok v => rw [hp] at h; exact ⟨v, rfl, h⟩
  | done o => rw [hp] at h; exact absurd h.symm ne
  | typeErr => rw [hp] at h; exact absurd h.symm ne

theorem strict2 {op : Expr} {ty : Ty} {p q : Plan} {ρ : Env} {r : EvalResult}
    (h : ((strictPlan op ty [p, q]).run ctx ρ).value = r) (ne : r ≠ .typeErr) :
    ∃ v w, (p.run ctx ρ).value = .ok v ∧ (q.run ctx ρ).value = .ok w ∧ (evalOp ctx ρ op ty [v, w]).value = r := by
  simp only [strictPlan, Measured.charge, Measured.thenDo, evalArgs] at h
  cases hp : (p.run ctx ρ).value with
  | ok v =>
    rw [hp] at h
    simp only [Measured.map, Measured.thenDo] at h
    cases hq : (q.run ctx ρ).value with
    | ok w => rw [hq] at h; exact ⟨v, w, rfl, rfl, h⟩
    | done o => rw [hq] at h; exact absurd h.symm ne
    | typeErr => rw [hq] at h; exact absurd h.symm ne
  | done o => rw [hp] at h; exact absurd h.symm ne
  | typeErr => rw [hp] at h; exact absurd h.symm ne

private theorem okNe {v : Val} : EvalResult.ok v ≠ .typeErr := by intro h; cases h
private theorem doneNe {o : Outcome} : EvalResult.done o ≠ .typeErr := by intro h; cases h

section inversions
variable {Γ : List Ty} {ρ : Env} {τ : Ty} {v : Val}

theorem inv_var {i : Nat} (h : Ev ctx red Γ ρ (.var i) τ v) : Γ[i]? = some τ ∧ ρ[i]? = some v := by
  obtain ⟨n, m, x, hc, ht, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
  obtain ⟨t, hΓ, rfl⟩ := hc
  simp only [node] at ht
  subst ht
  refine ⟨hΓ, ?_⟩
  have := strict0 hv
  simp only [node, evalOp, simple, Measured.skip, getResult] at this
  split at this
  · simp_all
  · cases this

theorem inv_getField {e : Expr} {i : Nat} (h : Ev ctx red Γ ρ (.getField e i) τ v) :
    ∃ fs name r, Ev ctx red Γ ρ e (.record fs) r ∧ fs[i]? = some (name, τ) ∧ r.field? name = some v := by
  obtain ⟨n, m, x, hc, ht, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨a, ha, hc⟩ := hc
  split at hc
  · rename_i fs hty
    simp only [Option.bind_eq_some_iff, Option.some.injEq, pure] at hc
    obtain ⟨⟨name, t⟩, hf, rfl⟩ := hc
    simp only [node] at ht
    subst ht
    obtain ⟨r, hr, e'⟩ := strict1 hv okNe
    simp only [node, evalOp, simple, Measured.skip, List.head?_cons, Option.map_some, Option.getD_some, hty, hf, getResult,
      Option.bind_eq_bind, Option.bind_some] at e'
    refine ⟨fs, name, r, ⟨n, m, a, ha, hty, hr⟩, hf, ?_⟩
    split at e'
    · simp_all
    · cases e'
  · simp at hc

theorem inv_not {a : Expr} (h : Ev ctx red Γ ρ (.not a) τ v) : ∃ b σ, Ev ctx red Γ ρ a σ (.bool b) ∧ v = .bool (!b) := by
  obtain ⟨n, m, x, hc, _, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨c, ha, _, _, rfl⟩ := hc
  obtain ⟨w, hw, e'⟩ := strict1 hv okNe
  simp only [node, evalOp, simple, Measured.skip] at e'
  split at e' <;> try cases e'
  all_goals exact ⟨_, _, ⟨n, m, c, ha, rfl, hw⟩, by simp_all⟩

/-- The two operands of a strict comparison, and what comparing them gave. -/
theorem inv_compare {op : Expr → Expr → Expr} {a b : Expr} (kind : op = .eq ∨ op = .lt ∨ op = .le)
    (h : Ev ctx red Γ ρ (op a b) τ v) :
    ∃ σ σ' x y, Ev ctx red Γ ρ a σ x ∧ Ev ctx red Γ ρ b σ' y ∧ (evalOp ctx ρ (op a b) σ [x, y]).value = .ok v := by
  obtain ⟨n, m, x, hc, _, hv⟩ := layer h okNe
  rcases kind with rfl | rfl | rfl <;>
  · simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
    obtain ⟨p, hp, q, hq, _, _, rfl⟩ := hc
    obtain ⟨y, z, hy, hz, e'⟩ := strict2 hv okNe
    exact ⟨p.ty, q.ty, y, z, ⟨n, m, p, hp, rfl, hy⟩, ⟨n, m, q, hq, rfl, hz⟩, e'⟩

theorem inv_eq {a b : Expr} (h : Ev ctx red Γ ρ (.eq a b) τ v) :
    ∃ σ σ' x y, Ev ctx red Γ ρ a σ x ∧ Ev ctx red Γ ρ b σ' y ∧ v = .bool (valEq 33 x y) := by
  obtain ⟨σ, σ', x, y, hx, hy, e⟩ := inv_compare (.inl rfl) h
  refine ⟨σ, σ', x, y, hx, hy, ?_⟩
  simp only [evalOp] at e
  repeat' split at e
  all_goals first
    | (simp only [Measured.skip] at e; cases e; done)
    | (simp only [EvalResult.ok.injEq] at e; exact e.symm)

theorem inv_lt {a b : Expr} (h : Ev ctx red Γ ρ (.lt a b) τ v) : ∃ σ σ' x y p q, Ev ctx red Γ ρ a σ x ∧ Ev ctx red Γ ρ b σ' y ∧
    asNat x = some p ∧ asNat y = some q ∧ v = .bool (p < q) := by
  obtain ⟨σ, σ', x, y, hx, hy, e⟩ := inv_compare (.inr (.inl rfl)) h
  simp only [evalOp, simple, arith, Measured.skip] at e
  split at e
  · rename_i p q _ hp hq _
    simp only [EvalResult.ok.injEq] at e
    exact ⟨σ, σ', x, y, p, q, hx, hy, hp, hq, e.symm⟩
  · cases e

theorem inv_le {a b : Expr} (h : Ev ctx red Γ ρ (.le a b) τ v) : ∃ σ σ' x y p q, Ev ctx red Γ ρ a σ x ∧ Ev ctx red Γ ρ b σ' y ∧
    asNat x = some p ∧ asNat y = some q ∧ v = .bool (p ≤ q) := by
  obtain ⟨σ, σ', x, y, hx, hy, e⟩ := inv_compare (.inr (.inr rfl)) h
  simp only [evalOp, simple, arith, Measured.skip] at e
  split at e
  · rename_i p q _ hp hq _
    simp only [EvalResult.ok.injEq] at e
    exact ⟨σ, σ', x, y, p, q, hx, hy, hp, hq, e.symm⟩
  · cases e

/-- What a short-circuit `and` or `or` gave: its first operand's value, or its second's. -/
theorem inv_and {a b : Expr} (h : Ev ctx red Γ ρ (.and a b) τ (.bool true)) :
    (∃ σ, Ev ctx red Γ ρ a σ (.bool true)) ∧ ∃ σ, Ev ctx red Γ ρ b σ (.bool true) := by
  obtain ⟨n, m, x, hc, _, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨p, hp, q, hq, _, _, rfl⟩ := hc
  simp only [node, List.map_cons, List.map_nil, buildPlan, Measured.charge, Measured.thenDo] at hv
  unfold branch at hv
  split at hv <;> try (simp only [Measured.skip] at hv; cases hv; done)
  all_goals first
    | (rename_i e; cases e; done)
    | exact ⟨⟨_, n, m, p, hp, rfl, by assumption⟩, _, n, m, q, hq, rfl, hv⟩

theorem inv_or {a b : Expr} (h : Ev ctx red Γ ρ (.or a b) τ (.bool true)) :
    (∃ σ, Ev ctx red Γ ρ a σ (.bool true)) ∨ ∃ σ, Ev ctx red Γ ρ b σ (.bool true) := by
  obtain ⟨n, m, x, hc, _, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨p, hp, q, hq, _, _, rfl⟩ := hc
  simp only [node, List.map_cons, List.map_nil, buildPlan, Measured.charge, Measured.thenDo] at hv
  unfold branch at hv
  split at hv <;> try (simp only [Measured.skip] at hv; cases hv; done)
  all_goals first
    | exact .inl ⟨_, n, m, p, hp, rfl, by assumption⟩
    | exact .inr ⟨_, n, m, q, hq, rfl, hv⟩

/-- A conditional gave what the branch its condition chose gave. -/
theorem inv_ite {c a b : Expr} {r : EvalResult} (ne : r ≠ .typeErr) (h : Res ctx red Γ ρ (.ite c a b) τ r) :
    ((∃ σ, Ev ctx red Γ ρ c σ (.bool true)) ∧ Res ctx red Γ ρ a τ r) ∨ ∃ σ, Res ctx red Γ ρ b σ r := by
  obtain ⟨n, m, x, hc, ht, hv⟩ := layer h ne
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨p, hp, y, hy, z, hz, _, _, rfl⟩ := hc
  simp only [node, List.map_cons, List.map_nil, buildPlan, Measured.charge, Measured.thenDo] at hv ht
  unfold branch at hv
  split at hv <;> try (exact absurd hv.symm ne)
  all_goals first
    | (rename_i t _ e
       cases t with
       | true => exact .inl ⟨⟨_, n, m, p, hp, rfl, e⟩, n, m, y, hy, ht, hv⟩
       | false => exact .inr ⟨_, n, m, z, hz, rfl, hv⟩)

theorem inv_matchOption {s a b : Expr} (h : Ev ctx red Γ ρ (.matchOption s a b) τ v) :
    ∃ t, (Ev ctx red Γ ρ s (.option t) .null ∧ Ev ctx red Γ ρ a τ v) ∨
      ∃ x σ, Ev ctx red Γ ρ s (.option t) (someVal x) ∧ Ev ctx red (t :: Γ) (x :: ρ) b σ v := by
  obtain ⟨n, m, x, hc, ht, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨p, hp, hc⟩ := hc
  split at hc
  · rename_i t hty
    simp only [Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
    obtain ⟨y, hy, z, hz, _, _, rfl⟩ := hc
    simp only [node, List.map_cons, List.map_nil, buildPlan, Measured.charge, Measured.thenDo] at hv ht
    unfold branch at hv
    refine ⟨t, ?_⟩
    split at hv <;> try (simp only [Measured.skip] at hv; cases hv; done)
    all_goals first
      | exact .inl ⟨⟨n, m, p, hp, hty, by assumption⟩, n, m, y, hy, ht, hv⟩
      | exact .inr ⟨_, _, ⟨n, m, p, hp, hty, by assumption⟩, n, m, z, hz, rfl, hv⟩
  · simp at hc

theorem evalBranch_value : ∀ {ps : List Plan} {i : Nat} {r : EvalResult}, r ≠ .typeErr → (evalBranch ctx ρ ps i).value = r →
    ∃ p, ps[i]? = some p ∧ (p.run ctx ρ).value = r
  | [], _, _, ne, h => absurd h.symm ne
  | p :: _, 0, _, _, h => ⟨p, rfl, h⟩
  | _ :: ps, i+1, _, ne, h => by
    obtain ⟨p, hp, e⟩ := evalBranch_value (ps := ps) (i := i) ne h
    exact ⟨p, by simpa using hp, e⟩

/-- A match on a variant ran the branch of the case its value names. -/
theorem inv_matchVariant {s : Expr} {bs : List Expr} {r : EvalResult} (ne : r ≠ .typeErr)
    (h : Res ctx red Γ ρ (.matchVariant s bs) τ r) :
    ∃ cs name x b t σ, Ev ctx red Γ ρ s (.variant cs) (variantVal name x) ∧
      bs[cs.findIdx fun p => p.1 == name]? = some b ∧ (cs[cs.findIdx fun p => p.1 == name]?.map Prod.snd) = some t ∧
      Res ctx red (t :: Γ) (x :: ρ) b σ r := by
  obtain ⟨n, m, x, hc, _, hv⟩ := layer h ne
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨p, hp, hc⟩ := hc
  split at hc
  · rename_i cs hty
    simp only [Option.bind_eq_some_iff, guard_some] at hc
    obtain ⟨_, _, xs, hxs, hc⟩ := hc
    split at hc
    · simp only [Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
      obtain ⟨_, _, rfl⟩ := hc
      simp only [node, List.map_cons, buildPlan, Measured.charge, Measured.thenDo, List.head?_cons, Option.map_some,
        Option.getD_some, hty] at hv
      unfold branch at hv
      split at hv <;> try (exact absurd hv.symm ne)
      all_goals (rename_i name y _ e)
      all_goals (
        obtain ⟨q, hq, run⟩ := evalBranch_value ne hv
        rw [List.getElem?_map, Option.map_eq_some_iff] at hq
        obtain ⟨z, hz, rfl⟩ := hq
        obtain ⟨⟨⟨k, t⟩, br⟩, mem, chk⟩ := mapM_get hxs hz
        obtain ⟨hcs, hbs⟩ := List.getElem?_zip_eq_some.mp mem
        exact ⟨cs, name, y, br, t, z.ty, ⟨n, m, p, hp, hty, e⟩, hbs, by rw [hcs]; rfl, n, m, z, chk, rfl, run⟩)
    · simp at hc
  · simp at hc
where
  /-- Each result of `mapM` in `Option` comes from the element at its place. -/
  mapM_get {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β} {i : Nat} {y : β},
      xs.mapM f = some ys → ys[i]? = some y → ∃ x, xs[i]? = some x ∧ f x = some y
    | [], ys, i, y, h, hy => by simp at h; subst h; simp at hy
    | x :: xs, ys, i, y, h, hy => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨z, hz, zs, hzs, rfl⟩ := h
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hy; subst hy; exact ⟨x, rfl, hz⟩
      | succ i => simpa using mapM_get hzs (by simpa using hy)

theorem inv_vecLen {e : Expr} (h : Ev ctx red Γ ρ (.vecLen e) τ v) :
    ∃ σ xs, Ev ctx red Γ ρ e σ (.array xs) ∧ v = .uint xs.length := by
  obtain ⟨n, m, x, hc, _, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨p, hp, hc⟩ := hc
  split at hc
  · simp only [pure, Option.some.injEq] at hc
    subst hc
    obtain ⟨w, hw, e'⟩ := strict1 hv okNe
    simp only [node, evalOp, simple, Measured.skip] at e'
    split at e' <;> try cases e'
    all_goals exact ⟨_, _, ⟨n, m, p, hp, rfl, hw⟩, rfl⟩
  · simp at hc

theorem inv_vecGet {e i : Expr} (h : Ev ctx red Γ ρ (.vecGet e i) τ v) :
    ∃ σ σ' xs k, Ev ctx red Γ ρ e σ (.array xs) ∧ Ev ctx red Γ ρ i σ' (.uint k) ∧ v = (xs[k]?.map someVal).getD .null := by
  obtain ⟨n, m, x, hc, _, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨p, hp, hc⟩ := hc
  split at hc
  · simp only [Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
    obtain ⟨q, hq, _, _, rfl⟩ := hc
    obtain ⟨y, z, hy, hz, e'⟩ := strict2 hv okNe
    simp only [node, evalOp, simple, Measured.skip] at e'
    split at e' <;> try cases e'
    all_goals first
      | exact ⟨_, _, _, _, ⟨n, m, p, hp, rfl, hy⟩, ⟨n, m, q, hq, rfl, hz⟩, rfl⟩
      | (simp only [arith, asNat] at e'; cases e'; done)
  · simp at hc

theorem inv_bool {b : Bool} (h : Ev ctx red Γ ρ (.litBool b) τ v) : v = .bool b := by
  obtain ⟨_, _, x, hc, _, hv⟩ := layer h okNe
  simp only [inferNode, Option.some.injEq] at hc
  subst hc
  have := strict0 hv
  simp only [node, evalOp, simple, Measured.skip, EvalResult.ok.injEq] at this
  exact this.symm

theorem inv_u64 {n : UInt64} (h : Ev ctx red Γ ρ (.litU64 n) τ v) : v = .uint n.toNat := by
  obtain ⟨_, _, x, hc, _, hv⟩ := layer h okNe
  simp only [inferNode, Option.some.injEq] at hc
  subst hc
  have := strict0 hv
  simp only [node, evalOp, simple, Measured.skip, EvalResult.ok.injEq] at this
  exact this.symm

theorem inv_now (h : Ev ctx red Γ ρ .ctxEffectiveTimeMs τ v) : v = .uint ctx.effectiveTimeMs := by
  obtain ⟨_, _, x, hc, _, hv⟩ := layer h okNe
  simp only [inferNode, Option.some.injEq] at hc
  subst hc
  have := strict0 hv
  simp only [node, evalOp, simple, Measured.skip, EvalResult.ok.injEq] at this
  exact this.symm

theorem inv_signers (h : Ev ctx red Γ ρ .ctxSigners τ v) : v = byteStrings ctx.signers ∧ τ = .vec .bytes32 16 := by
  obtain ⟨_, _, x, hc, ht, hv⟩ := layer h okNe
  simp only [inferNode, Option.some.injEq] at hc
  subst hc
  have := strict0 hv
  simp only [node, evalOp, simple, Measured.skip, EvalResult.ok.injEq] at this
  exact ⟨this.symm, ht.symm⟩

theorem inv_outputs (h : Ev ctx red Γ ρ .ctxOutputs τ v) : v = .array ctx.outputs ∧ τ = .vec outputTy 32 := by
  obtain ⟨_, _, x, hc, ht, hv⟩ := layer h okNe
  simp only [inferNode, Option.some.injEq] at hc
  subst hc
  have := strict0 hv
  simp only [node, evalOp, simple, Measured.skip, EvalResult.ok.injEq] at this
  exact ⟨this.symm, ht.symm⟩

theorem inv_target (h : Ev ctx red Γ ρ .ctxTarget τ v) : v = ctx.target ∧ τ = targetTy := by
  obtain ⟨_, _, x, hc, ht, hv⟩ := layer h okNe
  simp only [inferNode, Option.some.injEq] at hc
  subst hc
  have := strict0 hv
  simp only [node, evalOp, simple, Measured.skip, EvalResult.ok.injEq] at this
  exact ⟨this.symm, ht.symm⟩

theorem no_accept_from_reject {code : UInt32} (h : Res ctx red Γ ρ (.reject code) τ (.done .accept)) : False := by
  obtain ⟨_, _, x, hc, _, hv⟩ := layer h doneNe
  simp only [inferNode, Option.some.injEq] at hc
  subst hc
  have := strict0 hv
  simp only [node, evalOp, simple, Measured.skip] at this
  cases this

/-! ## Folds -/

/-- The values a fold's accumulator takes, one step at a time. -/
inductive Folds (one : Val → Val → Val → Prop) : List Val → Val → Val → Prop
  | nil (acc : Val) : Folds one [] acc acc
  | cons {x : Val} {xs : List Val} {acc next out : Val} (step : one x acc next) (rest : Folds one xs next out) :
      Folds one (x :: xs) acc out

theorem evalFold_value {step : Plan} : ∀ {xs : List Val} {acc out : Val}, (evalFold ctx ρ step xs acc).value = .ok out →
    Folds (fun x a b => (step.run ctx (x :: a :: ρ)).value = .ok b) xs acc out
  | [], acc, out, h => by
    simp only [evalFold, Measured.skip, EvalResult.ok.injEq] at h
    exact h ▸ .nil acc
  | x :: xs, acc, out, h => by
    simp only [evalFold, Measured.widen, Measured.thenDo, Measured.charge] at h
    cases hs : (step.run ctx (x :: acc :: ρ)).value with
    | ok a => rw [hs] at h; exact .cons hs (evalFold_value h)
    | done o => rw [hs] at h; cases h
    | typeErr => rw [hs] at h; cases h

theorem folds_mono {P Q : Val → Val → Val → Prop} (imp : ∀ x a b, P x a b → Q x a b) {xs : List Val} {a b : Val}
    (h : Folds P xs a b) : Folds Q xs a b := by
  induction h with
  | nil => exact .nil _
  | cons s _ ih => exact .cons (imp _ _ _ s) ih

theorem inv_fold {e i s : Expr} (h : Ev ctx red Γ ρ (.fold e i s) τ v) :
    ∃ t k xs acc, Ev ctx red Γ ρ e (.vec t k) (.array xs) ∧ Ev ctx red Γ ρ i τ acc ∧
      Folds (fun x a b => ∃ σ, Ev ctx red (t :: τ :: Γ) (x :: a :: ρ) s σ b) xs acc v := by
  obtain ⟨n, m, x, hc, ht, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨p, hp, hc⟩ := hc
  split at hc
  · rename_i t k hty
    simp only [Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
    obtain ⟨q, hq, _, _, y, hy, _, _, rfl⟩ := hc
    simp only [node] at ht
    subst ht
    simp only [node, List.map_cons, List.map_nil, buildPlan, List.head?_cons, Option.map_some, Option.getD_some, hty, foldPlan,
      Measured.charge, Measured.thenDo] at hv
    split at hv
    · rename_i xs acc hxs hacc
      split at hv
      · simp only [Measured.widen] at hv
        exact ⟨t, k, xs, acc, ⟨n, m, p, hp, hty, hxs⟩, ⟨n, m, q, hq, rfl, hacc⟩,
          folds_mono (fun _ _ _ e => ⟨_, n, m, y, hy, rfl, e⟩) (evalFold_value hv)⟩
      · simp only [Measured.skip] at hv; cases hv
    · simp only [Measured.skip] at hv; cases hv
  · simp at hc

/-- `any` found an element: the step is `found ∨ test`. -/
theorem folds_any {test : Val → Prop} {one : Val → Val → Val → Prop}
    (step : ∀ x a, one x a (.bool true) → a = .bool true ∨ test x) {xs : List Val} {acc : Val}
    (h : Folds one xs acc (.bool true)) : acc = .bool true ∨ ∃ x ∈ xs, test x := by
  generalize e : CborVal.bool true = out at h
  induction h with
  | nil => exact .inl e.symm
  | @cons x xs acc next out s _ ih =>
    rcases ih e with rfl | ⟨y, hy, t⟩
    · rcases step x acc s with a | t
      · exact .inl a
      · exact .inr ⟨x, List.mem_cons_self, t⟩
    · exact .inr ⟨y, List.mem_cons_of_mem _ hy, t⟩

/-- `every` held of all elements: the step is `held ∧ test`. -/
theorem folds_every {test : Val → Prop} {one : Val → Val → Val → Prop}
    (step : ∀ x a, one x a (.bool true) → a = .bool true ∧ test x) {xs : List Val} {acc : Val}
    (h : Folds one xs acc (.bool true)) : ∀ x ∈ xs, test x := by
  have : acc = .bool true ∧ ∀ x ∈ xs, test x := by
    generalize e : CborVal.bool true = out at h
    induction h with
    | nil => exact ⟨e.symm, by simp⟩
    | @cons x xs acc next out s _ ih =>
      obtain ⟨rfl, all⟩ := ih e
      obtain ⟨a, t⟩ := step x acc s
      refine ⟨a, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact t
      · exact all y hy
  exact this.2
end inversions

/-! ## Equality of values -/

theorem valEq_uint {d x : Nat} {w : Val} (h : valEq (d+1) (.uint x) w = true) : w = .uint x := by
  cases w <;> simp_all [valEq]
theorem valEq_bytes {d : Nat} {x : ByteArray} {w : Val} (h : valEq (d+1) (.bytes x) w = true) : w = .bytes x := by
  cases w <;> simp_all [valEq]
theorem valEq_refl_uint {d x : Nat} : valEq (d+1) (.uint x) (.uint x) = true := by simp [valEq]

theorem valEq_byteStrings {d : Nat} {xs : List ByteArray} {w : Val} (h : valEq (d+2) (byteStrings xs) w = true) :
    w = byteStrings xs := by
  cases w with
  | array ys =>
    simp only [byteStrings, valEq, List.length_map, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨len, all⟩ := h
    simp only [byteStrings, CborVal.array.injEq]
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all
    | cons x xs ih =>
      cases ys with
      | nil => simp at len
      | cons y ys =>
        simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, List.length_cons, Nat.add_right_cancel_iff] at all len
        rw [List.map_cons, valEq_bytes all.1, ih ys len all.2]
  | _ => simp [byteStrings, valEq] at h

/-- A record equal to one with a field has an equal field. -/
theorem valEq_field {d : Nat} {kvs : List (String × Val)} {w x : Val} {name : String} (h : valEq (d+1) (fields kvs) w = true)
    (mem : (name, x) ∈ kvs) : ∃ y, w.field? name = some y ∧ valEq d x y = true := by
  cases w with
  | map ys =>
    simp only [fields, valEq, Bool.and_eq_true, List.all_eq_true, List.mem_map, forall_exists_index, and_imp] at h
    have := h.2 (.text name, x) (name, x) mem rfl
    simp only [Option.any_eq_true] at this
    exact this
  | _ => simp [fields, valEq] at h

end ChronologLedger.CRL

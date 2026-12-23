import ChronologLedger.CrlSound
import ChronologLedger.Vault

/-!
# Reading built programs

`CrlSound` takes one construct at a time out of a program that ran. This file does the same for the
builder's terms (`Build`), which know their variables by the binder that made them, so a helper of a
program gets one lemma, whatever it is used under.

`Is Δ t v` says that in scope `Δ`, and in every scope inside it, `t` can only be `v`. `Gives Δ t r`
says that `t`, placed in `Δ`, gave `r`, and `Holds` that this was `true`. A proof goes from `Gives` the
accepting outcome at the top to `Holds` of each rule, and with `Is` for what the kernel supplied to
facts about it.
-/

namespace ChronologLedger.CRL

variable {ctx : TransitionContext} {red : Ty} {Γ : List Ty} {ρ : Env} {τ : Ty} {v : Val}

/-! ## What each construct gave, whichever way it went -/

theorem inv_and_value {a b : Expr} (h : Ev ctx red Γ ρ (.and a b) τ v) :
    ((∃ σ, Ev ctx red Γ ρ a σ (.bool false)) ∧ v = .bool false) ∨
    (∃ σ, Ev ctx red Γ ρ a σ (.bool true)) ∧ ∃ σ, Ev ctx red Γ ρ b σ v := by
  obtain ⟨n, m, x, hc, _, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨p, hp, q, hq, _, _, rfl⟩ := hc
  change (branch (.and a b) p.ty [compileAt m q] ctx ρ ((compileAt m p).run ctx ρ).value).value = _ at hv
  cases e : ((compileAt m p).run ctx ρ).value with
  | ok w =>
    rw [e] at hv
    cases w with
    | bool t => cases t with
      | true => exact .inr ⟨⟨_, n, m, p, hp, rfl, e⟩, _, n, m, q, hq, rfl, hv⟩
      | false => cases hv; exact .inl ⟨⟨_, n, m, p, hp, rfl, e⟩, rfl⟩
    | _ => change EvalResult.typeErr = _ at hv; cases hv
  | _ => rw [e] at hv; change EvalResult.typeErr = _ at hv; cases hv

theorem inv_ite_value {c a b : Expr} {r : EvalResult} (ne : r ≠ .typeErr) (h : Res ctx red Γ ρ (.ite c a b) τ r) :
    (∃ σ, Ev ctx red Γ ρ c σ (.bool true)) ∧ Res ctx red Γ ρ a τ r ∨ (∃ σ, Ev ctx red Γ ρ c σ (.bool false)) ∧ ∃ σ, Res ctx red Γ ρ b σ r := by
  obtain ⟨n, m, x, hc, ht, hv⟩ := layer h ne
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨p, hp, y, hy, z, hz, _, _, rfl⟩ := hc
  change (branch (.ite c a b) p.ty [compileAt m y, compileAt m z] ctx ρ ((compileAt m p).run ctx ρ).value).value = _ at hv
  cases e : ((compileAt m p).run ctx ρ).value with
  | ok w =>
    rw [e] at hv
    cases w with
    | bool t => cases t with
      | true => exact .inl ⟨⟨_, n, m, p, hp, rfl, e⟩, n, m, y, hy, ht, hv⟩
      | false => exact .inr ⟨⟨_, n, m, p, hp, rfl, e⟩, _, n, m, z, hz, rfl, hv⟩
    | _ => change EvalResult.typeErr = _ at hv; exact absurd hv.symm ne
  | _ => rw [e] at hv; change EvalResult.typeErr = _ at hv; exact absurd hv.symm ne

theorem branch_option_any {s a b : Expr} {ty : Ty} {p q : Plan} {r out : EvalResult} (ne : out ≠ .typeErr)
    (h : (branch (.matchOption s a b) ty [p, q] ctx ρ r).value = out) :
    (r = .ok .null ∧ (p.run ctx ρ).value = out) ∨ ∃ x, r = .ok (someVal x) ∧ (q.run ctx (x :: ρ)).value = out := by
  cases r with
  | ok v =>
    cases v with
    | null => exact .inl ⟨rfl, h⟩
    | array xs =>
      match xs, h with
      | [.uint 1, x], h => exact .inr ⟨x, rfl, h⟩
      | [], h => exact absurd h.symm ne
      | [y], h => cases y with
        | uint n => rcases n with _ | _ | _ <;> exact absurd h.symm ne
        | _ => exact absurd h.symm ne
      | y :: _ :: _ :: _, h => cases y with
        | uint n => rcases n with _ | _ | _ <;> exact absurd h.symm ne
        | _ => exact absurd h.symm ne
      | [.uint 0, _], h => exact absurd h.symm ne
      | [.uint (_ + 2), _], h => exact absurd h.symm ne
      | [.bytes _, _], h | [.text _, _], h | [.bool _, _], h | [.null, _], h | [.array _, _], h | [.map _, _], h => exact absurd h.symm ne
    | _ => exact absurd h.symm ne
  | _ => exact absurd h.symm ne

theorem inv_matchOption_any {s a b : Expr} {r : EvalResult} (ne : r ≠ .typeErr) (h : Res ctx red Γ ρ (.matchOption s a b) τ r) :
    ∃ t, (Ev ctx red Γ ρ s (.option t) .null ∧ Res ctx red Γ ρ a τ r) ∨
      ∃ x σ, Ev ctx red Γ ρ s (.option t) (someVal x) ∧ Res ctx red (t :: Γ) (x :: ρ) b σ r := by
  obtain ⟨n, m, x, hc, ht, hv⟩ := layer h ne
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨p, hp, hc⟩ := hc
  split at hc
  · rename_i t hty
    simp only [Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
    obtain ⟨y, hy, z, hz, _, _, rfl⟩ := hc
    change (branch (.matchOption s a b) p.ty [compileAt m y, compileAt m z] ctx ρ ((compileAt m p).run ctx ρ).value).value = _ at hv
    refine ⟨t, ?_⟩
    rcases branch_option_any ne hv with ⟨e, hv⟩ | ⟨x, e, hv⟩
    · exact .inl ⟨⟨n, m, p, hp, hty, e⟩, n, m, y, hy, ht, hv⟩
    · exact .inr ⟨x, _, ⟨n, m, p, hp, hty, e⟩, n, m, z, hz, rfl, hv⟩
  · simp at hc

theorem inv_add {a b : Expr} (h : Ev ctx red Γ ρ (.addChecked a b) τ v) :
    ∃ σ σ' x y, Ev ctx red Γ ρ a σ x ∧ Ev ctx red Γ ρ b σ' y ∧ τ = .option σ ∧ arith (.addChecked a b) x y = .ok v := by
  obtain ⟨n, m, x, hc, ht, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨p, hp, q, hq, _, _, rfl⟩ := hc
  obtain ⟨y, z, hy, hz, e⟩ := strict2 hv okNe
  exact ⟨p.ty, q.ty, y, z, ⟨n, m, p, hp, rfl, hy⟩, ⟨n, m, q, hq, rfl, hz⟩, ht.symm, e⟩

theorem inv_wide {a : Expr} (h : Ev ctx red Γ ρ (.widenU64ToU256 a) τ v) : ∃ σ k, Ev ctx red Γ ρ a σ (.uint k) ∧ τ = .u256 ∧ v = .bytes (bigEndian 32 k) := by
  obtain ⟨n, m, x, hc, ht, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨p, hp, _, _, rfl⟩ := hc
  obtain ⟨y, hy, e⟩ := strict1 hv okNe
  cases y with
  | uint k => exact ⟨_, k, ⟨n, m, p, hp, rfl, hy⟩, ht.symm, (EvalResult.ok.inj e).symm⟩
  | _ => cases e

theorem inv_mul {a b : Expr} (h : Ev ctx red Γ ρ (.mulChecked a b) τ v) :
    ∃ σ σ' x y, Ev ctx red Γ ρ a σ x ∧ Ev ctx red Γ ρ b σ' y ∧ τ = .option σ ∧ arith (.mulChecked a b) x y = .ok v := by
  obtain ⟨n, m, x, hc, ht, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨p, hp, q, hq, _, _, rfl⟩ := hc
  obtain ⟨y, z, hy, hz, e⟩ := strict2 hv okNe
  exact ⟨p.ty, q.ty, y, z, ⟨n, m, p, hp, rfl, hy⟩, ⟨n, m, q, hq, rfl, hz⟩, ht.symm, e⟩

/-- What is none in one case is an option of that type in the other. -/
theorem inv_match_none {s b : Expr} {t : Ty} {r : EvalResult} (ne : r ≠ .typeErr) (h : Res ctx red Γ ρ (.matchOption s (.noneOf t) b) τ r) : τ = .option t := by
  obtain ⟨n, m, x, hc, ht, _⟩ := layer h ne
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨p, _, hc⟩ := hc
  split at hc
  · simp only [Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
    obtain ⟨y, hy, _, _, _, _, rfl⟩ := hc
    cases n with
    | zero => simp [checkAt] at hy
    | succ n =>
      simp only [checkAt, inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, Option.some.injEq] at hy
      first
        | (subst hy; exact ht.symm)
        | (obtain ⟨_, _, rfl⟩ := hy; exact ht.symm)
  · simp at hc

theorem inv_someOf {e : Expr} (h : Ev ctx red Γ ρ (.someOf e) τ v) : ∃ σ x, Ev ctx red Γ ρ e σ x ∧ τ = .option σ ∧ v = someVal x := by
  obtain ⟨n, m, x, hc, ht, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨p, hp, _, _, rfl⟩ := hc
  obtain ⟨y, hy, e⟩ := strict1 hv okNe
  exact ⟨_, y, ⟨n, m, p, hp, rfl, hy⟩, ht.symm, (EvalResult.ok.inj e).symm⟩

theorem args_get : ∀ {ps : List Plan} {vs : List Val}, (evalArgs ctx ρ ps).value = some vs →
    vs.length = ps.length ∧ ∀ (i : Nat) (p : Plan), ps[i]? = some p → ∃ x : Val, vs[i]? = some x ∧ (p.run ctx ρ).value = .ok x
  | [], vs, h => by rw [args_nil] at h; cases h; simp
  | p :: ps, vs, h => by
    rw [args_cons] at h
    cases hp : (p.run ctx ρ).value with
    | ok x =>
      rw [hp] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ws, hw, rfl⟩ := h
      obtain ⟨len, all⟩ := args_get hw
      refine ⟨by simp [len], fun i q hq => ?_⟩
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hq; subst hq; exact ⟨x, rfl, hp⟩
      | succ i => simpa using all i q (by simpa using hq)
    | _ => rw [hp] at h; cases h

theorem mapM_all {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
    ys.length = xs.length ∧ ∀ (i : Nat) (x : α), xs[i]? = some x → ∃ y : β, ys[i]? = some y ∧ f x = some y
  | [], ys, h => by simp at h; subst h; simp
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨z, hz, zs, hzs, rfl⟩ := h
    obtain ⟨len, all⟩ := mapM_all hzs
    refine ⟨by simp [len], fun i w hw => ?_⟩
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hw; subst hw; exact ⟨z, rfl, hz⟩
    | succ i => simpa using all i w (by simpa using hw)

theorem inv_mkRecord {fs : List (String × Ty)} {es : List Expr} (h : Ev ctx red Γ ρ (.mkRecord (.record fs) es) τ v) :
    ∃ vs : List Val, vs.length = es.length ∧ (∀ (i : Nat) (e : Expr), es[i]? = some e → ∃ (σ : Ty) (x : Val), vs[i]? = some x ∧ Ev ctx red Γ ρ e σ x) ∧
      τ = .record fs ∧ v = fields ((fs.map Prod.fst).zip vs) := by
  obtain ⟨n, m, x, hc, ht, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨_, _, cs, hcs, _, _, rfl⟩ := hc
  change ((strictPlan _ _ _).run ctx ρ).value = _ at hv
  rw [strict_value] at hv
  simp only [node] at hv
  cases hargs : (evalArgs ctx ρ (cs.map (compileAt m))).value with
  | none => rw [hargs] at hv; cases hv
  | some vs =>
    rw [hargs] at hv
    obtain ⟨len, all⟩ := args_get hargs
    obtain ⟨len', each_⟩ := mapM_all hcs
    refine ⟨vs, by rw [len, List.length_map, len'], fun i e he => ?_, ht.symm, ?_⟩
    · obtain ⟨c, hc, chk⟩ := each_ i e he
      obtain ⟨y, hy, run⟩ := all i (compileAt m c) (by rw [List.getElem?_map, hc]; rfl)
      exact ⟨c.ty, y, hy, n, m, c, chk, rfl, run⟩
    · exact (EvalResult.ok.inj hv).symm

theorem inv_mkVariant {cs : List (String × Ty)} {i : Nat} {e : Expr} (h : Ev ctx red Γ ρ (.mkVariant (.variant cs) i e) τ v) :
    ∃ σ x name t, Ev ctx red Γ ρ e σ x ∧ cs[i]? = some (name, t) ∧ τ = .variant cs ∧ v = variantVal name x := by
  obtain ⟨n, m, x, hc, ht, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨_, _, ⟨name, t⟩, hcs, p, hp, _, _, rfl⟩ := hc
  obtain ⟨y, hy, e'⟩ := strict1 hv okNe
  simp only [node, evalOp, simple, Measured.skip, hcs, Option.map_some, getResult, EvalResult.ok.injEq] at e'
  exact ⟨_, y, name, t, ⟨n, m, p, hp, rfl, hy⟩, hcs, ht.symm, e'.symm⟩

theorem inv_encode {e : Expr} (h : Ev ctx red Γ ρ (.encodeCanonical e) τ v) :
    ∃ σ x bs, Ev ctx red Γ ρ e σ x ∧ encodeLedgerCbor x = .ok bs ∧ v = .bytes bs := by
  obtain ⟨n, m, x, hc, _, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨p, hp, _, _, rfl⟩ := hc
  obtain ⟨y, hy, e'⟩ := strict1 hv okNe
  simp only [node, evalOp] at e'
  split at e'
  · rename_i bs hbs
    unfold onBytes at e'
    split at e'
    · exact ⟨_, y, bs, ⟨n, m, p, hp, rfl, hy⟩, hbs, (EvalResult.ok.inj e').symm⟩
    · cases e'
  · cases e'

private theorem sha_ok {e : Expr} {ty : Ty} {x : Val} (h : (evalOp ctx ρ (.sha256 e) ty [x]).value = .ok v) :
    ∃ bs, x = .bytes bs ∧ v = .bytes (sha256 bs) := by
  cases x with
  | bytes bs =>
    refine ⟨bs, rfl, ?_⟩
    simp only [evalOp] at h
    split at h
    · exact (EvalResult.ok.inj h).symm
    · split at h
      · exact (EvalResult.ok.inj h).symm
      · cases h
  | _ => simp [evalOp, simple, Measured.skip] at h

theorem inv_sha256 {e : Expr} (h : Ev ctx red Γ ρ (.sha256 e) τ v) : ∃ σ bs, Ev ctx red Γ ρ e σ (.bytes bs) ∧ v = .bytes (sha256 bs) := by
  obtain ⟨n, m, x, hc, _, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨p, hp, _, _, rfl⟩ := hc
  obtain ⟨y, hy, e'⟩ := strict1 hv okNe
  obtain ⟨bs, rfl, rfl⟩ := sha_ok e'
  exact ⟨_, bs, ⟨n, m, p, hp, rfl, hy⟩, rfl⟩

private theorem decode_ok {t ty : Ty} {e : Expr} {x : Val} (h : (evalOp ctx ρ (.decodeDatum t e) ty [x]).value = .ok v) :
    ∃ bs, x = .bytes bs ∧ (v = .null ∨ ∃ y, v = someVal y ∧ decodeLedgerCbor bs = .ok y ∧ conforms t y = true) := by
  cases x with
  | bytes bs =>
    refine ⟨bs, rfl, ?_⟩
    simp only [evalOp] at h
    split at h
    · simp only [EvalResult.ok.injEq] at h
      split at h
      · rename_i y hy
        split at h
        · rename_i ok
          exact .inr ⟨y, h.symm, hy, ok⟩
        · exact .inl h.symm
      · exact .inl h.symm
    · cases h
  | _ => simp [evalOp, simple, Measured.skip] at h

/-- Decoding gives a value of the type, or nothing. -/
theorem inv_decode {t : Ty} {e : Expr} (h : Ev ctx red Γ ρ (.decodeDatum t e) τ v) :
    ∃ σ bs, Ev ctx red Γ ρ e σ (.bytes bs) ∧ τ = .option t ∧
      (v = .null ∨ ∃ x, v = someVal x ∧ decodeLedgerCbor bs = .ok x ∧ conforms t x = true) := by
  obtain ⟨n, m, x, hc, ht, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨p, hp, _, _, rfl⟩ := hc
  obtain ⟨y, hy, e'⟩ := strict1 hv okNe
  obtain ⟨bs, rfl, is⟩ := decode_ok e'
  exact ⟨_, bs, ⟨n, m, p, hp, rfl, hy⟩, ht.symm, is⟩

private theorem decode_null {t ty : Ty} {e : Expr} {bs : ByteArray} (h : (evalOp ctx ρ (.decodeDatum t e) ty [.bytes bs]).value = .ok .null) :
    ∀ y, decodeLedgerCbor bs = .ok y → conforms t y ≠ true := by
  intro y dec ok
  simp only [evalOp] at h
  split at h
  · simp [dec, ok, someVal] at h
  · cases h
/-- Decoding gives nothing only if there is no value of the type. -/
theorem inv_decode_null {t : Ty} {e : Expr} (h : Ev ctx red Γ ρ (.decodeDatum t e) τ .null) :
    ∃ σ bs, Ev ctx red Γ ρ e σ (.bytes bs) ∧ ∀ y, decodeLedgerCbor bs = .ok y → conforms t y ≠ true := by
  obtain ⟨n, m, x, hc, ht, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨p, hp, _, _, rfl⟩ := hc
  obtain ⟨y, hy, e'⟩ := strict1 hv okNe
  obtain ⟨bs, rfl, _⟩ := decode_ok e'
  exact ⟨_, bs, ⟨n, m, p, hp, rfl, hy⟩, decode_null e'⟩

private theorem cap_ok {p t : Expr} {ty : Ty} {x y : Val} (h : (evalOp ctx ρ (.ctxHasCap p t) ty [x, y]).value = .ok v) :
    ∃ who tag, x = .bytes who ∧ y = .bytes tag ∧ v = .bool (ctx.caps.contains (who, tag)) := by
  cases x <;> cases y
  all_goals first
    | (simp [evalOp, simple, Measured.skip] at h; done)
    | (simp only [evalOp] at h; repeat' split at h
       all_goals first | (exact ⟨_, _, rfl, rfl, (EvalResult.ok.inj h).symm⟩) | cases h)

theorem inv_hasCap {p t : Expr} (h : Ev ctx red Γ ρ (.ctxHasCap p t) τ v) :
    ∃ σ σ' who tag, Ev ctx red Γ ρ p σ (.bytes who) ∧ Ev ctx red Γ ρ t σ' (.bytes tag) ∧ v = .bool (ctx.caps.contains (who, tag)) := by
  obtain ⟨n, m, x, hc, _, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
  obtain ⟨a, ha, b, hb, _, _, rfl⟩ := hc
  obtain ⟨y, z, hy, hz, e'⟩ := strict2 hv okNe
  obtain ⟨who, tag, rfl, rfl, rfl⟩ := cap_ok e'
  exact ⟨_, _, who, tag, ⟨n, m, a, ha, rfl, hy⟩, ⟨n, m, b, hb, rfl, hz⟩, rfl⟩

/-- The value of a construct that takes nothing. -/
local macro "leaf_value" h:ident : tactic => `(tactic| (
  obtain ⟨_, _, x, hc, ht, hv⟩ := layer $h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some, Option.some.injEq] at hc
  first
    | subst hc
    | (obtain ⟨_, _, hc⟩ := hc; subst hc)
  have := strict0 hv
  simp only [node, evalOp, simple, Measured.skip, EvalResult.ok.injEq] at this
  exact ⟨this.symm, ht.symm⟩))

theorem inv_u64' {n : UInt64} (h : Ev ctx red Γ ρ (.litU64 n) τ v) : v = .uint n.toNat ∧ τ = .u64 := by leaf_value h
theorem inv_u256 {n : Nat} (h : Ev ctx red Γ ρ (.litU256 n) τ v) : v = .bytes (bigEndian 32 n) ∧ τ = .u256 := by leaf_value h
theorem inv_litBytes {b : ByteArray} {n : Nat} (h : Ev ctx red Γ ρ (.litBytes b n) τ v) : v = .bytes b ∧ τ = .bytes n := by leaf_value h
theorem inv_noneOf {t : Ty} (h : Ev ctx red Γ ρ (.noneOf t) τ v) : v = .null ∧ τ = .option t := by leaf_value h
theorem inv_bool' {b : Bool} (h : Ev ctx red Γ ρ (.litBool b) τ v) : v = .bool b ∧ τ = .bool := by leaf_value h
theorem inv_now' (h : Ev ctx red Γ ρ .ctxEffectiveTimeMs τ v) : v = .uint ctx.effectiveTimeMs ∧ τ = .u64 := by leaf_value h
theorem inv_inputs (h : Ev ctx red Γ ρ .ctxInputs τ v) : v = .array ctx.inputs ∧ τ = .vec objectTy 32 := by leaf_value h
theorem inv_refs (h : Ev ctx red Γ ρ .ctxRefInputs τ v) : v = .array ctx.refInputs ∧ τ = .vec objectTy 32 := by leaf_value h
theorem inv_deltas (h : Ev ctx red Γ ρ .ctxResourceDeltas τ v) : v = .array ctx.resourceDeltas ∧ τ = .vec deltaTy 16 := by leaf_value h
theorem inv_imports (h : Ev ctx red Γ ρ .ctxImports τ v) : v = .array ctx.imports ∧ τ = .vec importTy 8 := by leaf_value h
theorem inv_accounts (h : Ev ctx red Γ ρ .ctxAccounts τ v) : v = .array ctx.accounts ∧ τ = .vec accountTy 64 := by leaf_value h
theorem inv_logId (h : Ev ctx red Γ ρ .ctxLogId τ v) : v = .bytes ctx.logId ∧ τ = .bytes32 := by leaf_value h
theorem inv_domain (h : Ev ctx red Γ ρ .ctxDomainIdHash τ v) : v = .bytes ctx.domainIdHash ∧ τ = .bytes32 := by leaf_value h
theorem inv_statements (h : Ev ctx red Γ ρ .ctxStatements τ v) : v = .array ctx.statements ∧ τ = .vec statementTy 16 := by leaf_value h
theorem inv_digest {b : ByteArray} (h : Ev ctx red Γ ρ (.litBytes32 b) τ v) : v = .bytes b ∧ τ = .bytes32 := by leaf_value h
theorem inv_self (h : Ev ctx red Γ ρ .ctxProgramRef τ v) : v = .bytes ctx.programRef ∧ τ = .bytes32 := by leaf_value h

theorem inv_plan (h : Ev ctx red Γ ρ .ctxPlanId τ v) : v = .bytes ctx.planId ∧ τ = .bytes32 := by leaf_value h
theorem inv_litBytes32 {b : ByteArray} (h : Ev ctx red Γ ρ (.litBytes32 b) τ v) : v = .bytes b ∧ τ = .bytes32 := by leaf_value h

theorem inv_vecGet_typed {e i : Expr} (h : Ev ctx red Γ ρ (.vecGet e i) τ v) :
    ∃ t n σ xs k, Ev ctx red Γ ρ e (.vec t n) (.array xs) ∧ Ev ctx red Γ ρ i σ (.uint k) ∧ τ = .option t ∧
      v = (xs[k]?.map someVal).getD .null := by
  obtain ⟨n, m, x, hc, ht, hv⟩ := layer h okNe
  simp only [inferNode, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨p, hp, hc⟩ := hc
  split at hc
  · rename_i hty
    simp only [Option.bind_eq_some_iff, guard_some, pure, Option.some.injEq] at hc
    obtain ⟨q, hq, _, _, rfl⟩ := hc
    obtain ⟨y, z, hy, hz, e'⟩ := strict2 hv okNe
    cases y <;> cases z
    all_goals first
      | (cases e'; exact ⟨_, _, _, _, _, ⟨n, m, p, hp, hty, hy⟩, ⟨n, m, q, hq, rfl, hz⟩, ht.symm, rfl⟩)
      | (change EvalResult.typeErr = _ at e'; cases e')
  · simp at hc

/-! ## Terms in a scope -/

open Build

/-- What the binders around a term introduced, innermost first. -/
abbrev Scope := List (Ty × Val)

/-- `t`, placed in the scope `Δ`, checks at `τ` and gives `r`. -/
def At (ctx : TransitionContext) (red : Ty) (Δ : Scope) (t : Term) (τ : Ty) (r : EvalResult) : Prop :=
  Res ctx red (Δ.map Prod.fst) (Δ.map Prod.snd) (t Δ.length) τ r
def Gives (ctx : TransitionContext) (red : Ty) (Δ : Scope) (t : Term) (r : EvalResult) : Prop := ∃ τ, At ctx red Δ t τ r
abbrev Holds (ctx : TransitionContext) (red : Ty) (Δ : Scope) (t : Term) : Prop := Gives ctx red Δ t (.ok (.bool true))
abbrev Fails (ctx : TransitionContext) (red : Ty) (Δ : Scope) (t : Term) : Prop := Gives ctx red Δ t (.ok (.bool false))
abbrev Accepts (ctx : TransitionContext) (red : Ty) (Δ : Scope) (t : Term) : Prop := Gives ctx red Δ t (.done .accept)
/-- In `Δ` and whatever is bound inside it, `t` can only be the value `v` of type `τ`. -/
def Is (ctx : TransitionContext) (red : Ty) (Δ : Scope) (t : Term) (τ : Ty) (v : Val) : Prop :=
  ∀ (Δ' : Scope) (σ : Ty) (w : Val), At ctx red (Δ' ++ Δ) t σ (.ok w) → σ = τ ∧ w = v

section terms
variable {Δ : Scope} {t a b : Term} {σ : Ty} {x y w : Val} {r : EvalResult}

theorem Is.inside (h : Is ctx red Δ t τ v) (Δ' : Scope) : Is ctx red (Δ' ++ Δ) t τ v := fun Δ'' σ w g => by
  rw [← List.append_assoc] at g; exact h _ σ w g
theorem Is.push {p : Ty × Val} (h : Is ctx red Δ t τ v) : Is ctx red (p :: Δ) t τ v := h.inside [p]
theorem Is.push2 {p q : Ty × Val} (h : Is ctx red Δ t τ v) : Is ctx red (p :: q :: Δ) t τ v := h.inside [p, q]
theorem Is.gives (h : Is ctx red Δ t τ v) (g : Gives ctx red Δ t (.ok w)) : w = v := let ⟨_, g⟩ := g; (h [] _ _ g).2

theorem is_bound {p : Ty × Val} : Is ctx red (p :: Δ) (bound Δ.length) p.1 p.2 := fun Δ' σ w g => by
  obtain ⟨ty, val⟩ := inv_var g
  have at_ : (Δ' ++ p :: Δ)[(Δ' ++ p :: Δ).length - 1 - Δ.length]? = some p := by
    rw [show (Δ' ++ p :: Δ).length - 1 - Δ.length = Δ'.length by simp only [List.length_append, List.length_cons]; omega]
    simp
  rw [List.getElem?_map, at_] at ty val
  exact ⟨(Option.some.inj ty).symm, (Option.some.inj val).symm⟩
/-- The binder under one other. -/
theorem is_bound' {p q : Ty × Val} : Is ctx red (q :: p :: Δ) (bound Δ.length) p.1 p.2 := is_bound.push

theorem is_get {fs : List (String × Ty)} {i : Nat} {name : String} (h : Is ctx red Δ t (.record fs) x)
    (field : fs[i]? = some (name, τ)) (val : x.field? name = some v) : Is ctx red Δ (get t i) τ v := fun Δ' σ w g => by
  obtain ⟨fs', name', r, hr, hf, hv⟩ := inv_getField g
  obtain ⟨ty, rfl⟩ := h Δ' _ _ hr
  cases ty
  rw [field] at hf
  cases hf
  rw [val] at hv
  exact ⟨rfl, (Option.some.inj hv).symm⟩

theorem is_u64 {n : UInt64} : Is ctx red Δ (u64 n) .u64 (.uint n.toNat) := fun _ _ _ g => (inv_u64' g).symm
theorem is_u256 {n : Nat} : Is ctx red Δ (u256 n) .u256 (.bytes (bigEndian 32 n)) := fun _ _ _ g => (inv_u256 g).symm
theorem is_yes : Is ctx red Δ yes .bool (.bool true) := fun _ _ _ g => (inv_bool' g).symm
theorem is_no : Is ctx red Δ no .bool (.bool false) := fun _ _ _ g => (inv_bool' g).symm
theorem is_none {ty : Ty} : Is ctx red Δ (noneOf ty) (.option ty) .null := fun _ _ _ g => (inv_noneOf g).symm
theorem is_now : Is ctx red Δ now .u64 (.uint ctx.effectiveTimeMs) := fun _ _ _ g => (inv_now' g).symm
theorem is_target : Is ctx red Δ (const .ctxTarget) targetTy ctx.target := fun _ _ _ g => (inv_target g).symm
theorem is_inputs : Is ctx red Δ inputs (.vec objectTy 32) (.array ctx.inputs) := fun _ _ _ g => (inv_inputs g).symm
theorem is_refs : Is ctx red Δ refs (.vec objectTy 32) (.array ctx.refInputs) := fun _ _ _ g => (inv_refs g).symm
theorem is_outputs : Is ctx red Δ outputs (.vec outputTy 32) (.array ctx.outputs) := fun _ _ _ g => (inv_outputs g).symm
theorem is_deltas : Is ctx red Δ deltas (.vec deltaTy 16) (.array ctx.resourceDeltas) := fun _ _ _ g => (inv_deltas g).symm
theorem is_imports : Is ctx red Δ imports (.vec importTy 8) (.array ctx.imports) := fun _ _ _ g => (inv_imports g).symm
theorem is_accounts : Is ctx red Δ accounts (.vec accountTy 64) (.array ctx.accounts) := fun _ _ _ g => (inv_accounts g).symm
theorem is_statements : Is ctx red Δ (const .ctxStatements) (.vec statementTy 16) (.array ctx.statements) := fun _ _ _ g => (inv_statements g).symm
theorem is_digest {b : ByteArray} : Is ctx red Δ (const (.litBytes32 b)) .bytes32 (.bytes b) := fun _ _ _ g => (inv_digest g).symm
theorem is_signers : Is ctx red Δ (const .ctxSigners) (.vec .bytes32 16) (byteStrings ctx.signers) := fun _ _ _ g => (inv_signers g).symm
theorem is_logId : Is ctx red Δ (const .ctxLogId) .bytes32 (.bytes ctx.logId) := fun _ _ _ g => (inv_logId g).symm
theorem is_domain : Is ctx red Δ (const .ctxDomainIdHash) .bytes32 (.bytes ctx.domainIdHash) := fun _ _ _ g => (inv_domain g).symm
theorem is_self : Is ctx red Δ self .bytes32 (.bytes ctx.programRef) := fun _ _ _ g => (inv_self g).symm

theorem is_plan : Is ctx red Δ (const .ctxPlanId) .bytes32 (.bytes ctx.planId) := fun _ _ _ g => (inv_plan g).symm
theorem is_id {b : ByteArray} : Is ctx red Δ (const (.litBytes32 b)) .bytes32 (.bytes b) := fun _ _ _ g => (inv_litBytes32 g).symm

theorem is_someOf (h : Is ctx red Δ t τ v) : Is ctx red Δ (someOf t) (.option τ) (someVal v) := fun Δ' _ _ g => by
  obtain ⟨_, _, inner, rfl, rfl⟩ := inv_someOf g
  obtain ⟨rfl, rfl⟩ := h Δ' _ _ inner
  exact ⟨rfl, rfl⟩

/-- Each term of a list is the value at its place. -/
def AllAre (ctx : TransitionContext) (red : Ty) (Δ : Scope) : List Term → List Val → Prop
  | [], [] => True
  | t :: ts, v :: vs => (∃ τ, Is ctx red Δ t τ v) ∧ AllAre ctx red Δ ts vs
  | _, _ => False

theorem allAre_get : ∀ {ts : List Term} {vs : List Val}, AllAre ctx red Δ ts vs →
    ts.length = vs.length ∧ ∀ (i : Nat) (t : Term) (v : Val), ts[i]? = some t → vs[i]? = some v → ∃ τ, Is ctx red Δ t τ v
  | [], [], _ => by simp
  | t :: ts, v :: vs, h => by
    obtain ⟨len, all⟩ := allAre_get h.2
    refine ⟨by simp [len], fun i t' v' ht hv => ?_⟩
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ht hv; subst ht hv; exact h.1
    | succ i => exact all i t' v' (by simpa using ht) (by simpa using hv)
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem is_record {fs : List (String × Ty)} {ts : List Term} {vs : List Val} (h : AllAre ctx red Δ ts vs) :
    Is ctx red Δ (record (.record fs) ts) (.record fs) (fields ((fs.map Prod.fst).zip vs)) := fun Δ' _ _ g => by
  obtain ⟨ws, len, all, rfl, rfl⟩ := inv_mkRecord g
  obtain ⟨same, each_⟩ := allAre_get h
  refine ⟨rfl, ?_⟩
  rw [show ws = vs from List.ext_getElem? fun i => ?_]
  rw [List.length_map] at len
  by_cases lt : i < ts.length
  · obtain ⟨σ, w, hw, ev⟩ := all i _ (by rw [List.getElem?_map, List.getElem?_eq_getElem lt]; rfl)
    obtain ⟨τ, is⟩ := each_ i _ _ (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem (same ▸ lt))
    rw [hw, List.getElem?_eq_getElem (same ▸ lt), (is Δ' _ _ ev).2]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem is_variant {cs : List (String × Ty)} {i : Nat} {name : String} (at_ : cs[i]? = some (name, τ)) (h : Is ctx red Δ t σ v) :
    Is ctx red Δ (variant (.variant cs) i t) (.variant cs) (variantVal name v) := fun Δ' _ _ g => by
  obtain ⟨_, _, _, _, inner, hcs, rfl, rfl⟩ := inv_mkVariant g
  rw [at_] at hcs
  cases hcs
  exact ⟨rfl, by rw [(h Δ' _ _ inner).2]⟩

theorem is_at {n k : Nat} {xs : List Val} (hv : Is ctx red Δ a (.vec τ n) (.array xs)) (hi : Is ctx red Δ b σ (.uint k)) :
    Is ctx red Δ (at_ a b) (.option τ) ((xs[k]?.map someVal).getD .null) := fun Δ' _ _ g => by
  obtain ⟨_, _, _, _, _, hx, hk, rfl, rfl⟩ := inv_vecGet_typed g
  obtain ⟨ty, val⟩ := hv Δ' _ _ hx
  cases ty
  cases val
  cases (hi Δ' _ _ hk).2
  exact ⟨rfl, rfl⟩

theorem is_len {xs : List Val} (hv : Is ctx red Δ a τ (.array xs)) (g : Gives ctx red Δ (len a) (.ok w)) : w = .uint xs.length := by
  obtain ⟨_, g⟩ := g
  obtain ⟨_, _, hx, rfl⟩ := inv_vecLen g
  cases (hv [] _ _ hx).2
  rfl

/-! ### Tests -/

theorem holds_and2 (h : Holds ctx red Δ (and2 a b)) : Holds ctx red Δ a ∧ Holds ctx red Δ b := let ⟨_, h⟩ := h; inv_and h
theorem fails_and2 (h : Fails ctx red Δ (and2 a b)) : Fails ctx red Δ a ∨ Holds ctx red Δ a ∧ Fails ctx red Δ b := by
  obtain ⟨_, h⟩ := h
  rcases inv_and_value h with ⟨h, _⟩ | h
  · exact .inl h
  · exact .inr h
theorem holds_or2 (h : Holds ctx red Δ (or2 a b)) : Holds ctx red Δ a ∨ Holds ctx red Δ b := let ⟨_, h⟩ := h; inv_or h
theorem holds_not (h : Holds ctx red Δ (Build.not a)) : Fails ctx red Δ a := by
  obtain ⟨_, h⟩ := h
  obtain ⟨b, σ, h, e⟩ := inv_not h
  cases b with
  | false => exact ⟨σ, h⟩
  | true => cases e
theorem fails_not (h : Fails ctx red Δ (Build.not a)) : Holds ctx red Δ a := by
  obtain ⟨_, h⟩ := h
  obtain ⟨b, σ, h, e⟩ := inv_not h
  cases b with
  | false => cases e
  | true => exact ⟨σ, h⟩
theorem no_holds : ¬ Holds ctx red Δ no := fun h => by simpa using is_no.gives h

def AllHold (ctx : TransitionContext) (red : Ty) (Δ : Scope) : List Term → Prop
  | [] => True
  | [t] => Holds ctx red Δ t
  | t :: ts => Holds ctx red Δ t ∧ AllHold ctx red Δ ts
theorem holds_all : ∀ {ts : List Term}, Holds ctx red Δ (all ts) → AllHold ctx red Δ ts
  | [], _ => trivial
  | [_], h => h
  | _ :: _ :: _, h => ⟨(holds_and2 h).1, holds_all (holds_and2 h).2⟩

theorem holds_eq (ha : Is ctx red Δ a τ x) (hb : Is ctx red Δ b σ y) (h : Holds ctx red Δ (eq a b)) : valEq 33 x y = true := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, _, _, _, gx, gy, e⟩ := inv_eq h
  cases (ha [] _ _ gx).2
  cases (hb [] _ _ gy).2
  simpa using e.symm
theorem fails_eq (ha : Is ctx red Δ a τ x) (hb : Is ctx red Δ b σ y) (h : Fails ctx red Δ (eq a b)) : valEq 33 x y = false := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, _, _, _, gx, gy, e⟩ := inv_eq h
  cases (ha [] _ _ gx).2
  cases (hb [] _ _ gy).2
  simpa using e.symm
theorem holds_eq_bytes {p q : ByteArray} (ha : Is ctx red Δ a τ (.bytes p)) (hb : Is ctx red Δ b σ (.bytes q))
    (h : Holds ctx red Δ (eq a b)) : p = q := by simpa using (valEq_bytes (d := 32) (holds_eq ha hb h)).symm
theorem holds_eq_uint {p q : Nat} (ha : Is ctx red Δ a τ (.uint p)) (hb : Is ctx red Δ b σ (.uint q))
    (h : Holds ctx red Δ (eq a b)) : p = q := by simpa using (valEq_uint (d := 32) (holds_eq ha hb h)).symm

theorem holds_len {xs : List Val} {n : UInt64} (hv : Is ctx red Δ a τ (.array xs)) (h : Holds ctx red Δ (eq (len a) (u64 n))) :
    xs.length = n.toNat := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, _, _, _, gx, gy, e⟩ := inv_eq h
  cases is_len hv ⟨_, gx⟩
  cases (is_u64 [] _ _ gy).2
  have := valEq_uint (d := 32) (x := xs.length) (by simpa only [CborVal.bool.injEq] using e.symm)
  simp only [CborVal.uint.injEq] at this
  exact this.symm

theorem holds_eq_gives (ha : Is ctx red Δ a τ x) (h : Holds ctx red Δ (eq a b)) : ∃ y, Gives ctx red Δ b (.ok y) ∧ valEq 33 x y = true := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, _, _, y, gx, gy, e⟩ := inv_eq h
  cases (ha [] _ _ gx).2
  exact ⟨y, ⟨_, gy⟩, by simpa using e.symm⟩

theorem gives_lt {p q : Nat} {c : Bool} (ha : Is ctx red Δ a τ x) (hb : Is ctx red Δ b σ y) (hp : asNat x = some p) (hq : asNat y = some q)
    (h : Gives ctx red Δ (lt a b) (.ok (.bool c))) : c = decide (p < q) := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, _, _, _, _, _, gx, gy, ex, ey, e⟩ := inv_lt h
  cases (ha [] _ _ gx).2
  cases (hb [] _ _ gy).2
  rw [hp] at ex; rw [hq] at ey
  cases ex; cases ey
  simpa using e
theorem holds_lt {p q : Nat} (ha : Is ctx red Δ a τ x) (hb : Is ctx red Δ b σ y) (hp : asNat x = some p) (hq : asNat y = some q)
    (h : Holds ctx red Δ (lt a b)) : p < q := by simpa using gives_lt ha hb hp hq h
theorem holds_le_of (h : Holds ctx red Δ (le a b)) : ∃ x y p q, Gives ctx red Δ a (.ok x) ∧ Gives ctx red Δ b (.ok y) ∧
    asNat x = some p ∧ asNat y = some q ∧ p ≤ q := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, _, x, y, p, q, gx, gy, ex, ey, e⟩ := inv_le h
  exact ⟨x, y, p, q, ⟨_, gx⟩, ⟨_, gy⟩, ex, ey, by simpa using e⟩
theorem holds_le {p q : Nat} (ha : Is ctx red Δ a τ x) (hb : Is ctx red Δ b σ y) (hp : asNat x = some p) (hq : asNat y = some q)
    (h : Holds ctx red Δ (le a b)) : p ≤ q := by
  obtain ⟨_, _, _, _, gx, gy, ex, ey, le⟩ := holds_le_of h
  cases ha.gives gx
  cases hb.gives gy
  rw [hp] at ex; rw [hq] at ey
  cases ex; cases ey
  exact le

/-! ### Choices -/

theorem gives_ite {c : Term} (ne : r ≠ .typeErr) (h : Gives ctx red Δ (ite c a b) r) :
    Holds ctx red Δ c ∧ Gives ctx red Δ a r ∨ Fails ctx red Δ c ∧ Gives ctx red Δ b r := by
  obtain ⟨τ, h⟩ := h
  rcases inv_ite_value ne h with ⟨c, h⟩ | ⟨c, h⟩
  · exact .inl ⟨c, τ, h⟩
  · exact .inr ⟨c, h⟩

theorem no_reject {code : UInt32} : ¬ Accepts ctx red Δ (reject code) := fun ⟨_, h⟩ => no_accept_from_reject h

def RulesHold (ctx : TransitionContext) (red : Ty) (Δ : Scope) : List (Term × UInt32) → Prop
  | [] => True
  | [t] => Holds ctx red Δ t.1
  | t :: ts => Holds ctx red Δ t.1 ∧ RulesHold ctx red Δ ts
theorem accepts_rules : ∀ {ts : List (Term × UInt32)}, Accepts ctx red Δ (rules ts) → RulesHold ctx red Δ ts
  | [], _ => trivial
  | [_], ⟨_, h⟩ => (inv_rule h).1
  | _ :: _ :: _, ⟨_, h⟩ => ⟨(inv_rule h).1, accepts_rules ⟨_, (inv_rule h).2⟩⟩

theorem gives_matchOpt {n : Term} {s : Term → Term} (ne : r ≠ .typeErr) (h : Gives ctx red Δ (matchOpt t n s) r) :
    ∃ τ, (At ctx red Δ t (.option τ) (.ok .null) ∧ Gives ctx red Δ n r) ∨
      ∃ x, At ctx red Δ t (.option τ) (.ok (someVal x)) ∧ Gives ctx red ((τ, x) :: Δ) (s (bound Δ.length)) r := by
  obtain ⟨_, h⟩ := h
  obtain ⟨τ, ⟨g, h⟩ | ⟨x, σ, g, h⟩⟩ := inv_matchOption_any ne h
  · exact ⟨τ, .inl ⟨g, _, h⟩⟩
  · exact ⟨τ, .inr ⟨x, g, σ, h⟩⟩

theorem is_matchOpt {n : Term} {s : Term → Term} (ne : r ≠ .typeErr) (is : Is ctx red Δ t (.option τ) v)
    (h : Gives ctx red Δ (matchOpt t n s) r) :
    (v = .null ∧ Gives ctx red Δ n r) ∨ ∃ x, v = someVal x ∧ Gives ctx red ((τ, x) :: Δ) (s (bound Δ.length)) r := by
  obtain ⟨σ, ⟨g, h⟩ | ⟨x, g, h⟩⟩ := gives_matchOpt ne h
  · exact .inl ⟨(is [] _ _ g).2.symm, h⟩
  · obtain ⟨ty, val⟩ := is [] _ _ g
    cases ty
    exact .inr ⟨x, val.symm, h⟩

theorem holds_has {s : Term → Term} (is : Is ctx red Δ t (.option τ) v) (h : Holds ctx red Δ (has t s)) :
    ∃ x, v = someVal x ∧ Holds ctx red ((τ, x) :: Δ) (s (bound Δ.length)) := by
  rcases is_matchOpt okNe is h with ⟨_, h⟩ | h
  · exact (no_holds h).elim
  · exact h

theorem holds_is (ha : Is ctx red Δ a (.option τ) x) (hb : Is ctx red Δ b σ y) (h : Holds ctx red Δ (is a b)) :
    ∃ z, x = someVal z ∧ valEq 33 z y = true := by
  obtain ⟨z, e, h⟩ := holds_has ha h
  exact ⟨z, e, holds_eq is_bound hb.push h⟩

theorem holds_isNone (ha : Is ctx red Δ a (.option τ) x) (h : Holds ctx red Δ (isNone a)) : x = .null := by
  rcases is_matchOpt okNe ha h with ⟨e, _⟩ | ⟨_, _, h⟩
  · exact e
  · exact (no_holds h).elim

theorem gives_cases {cs : List (String × Ty)} {arms : List (Term → Term)} (ne : r ≠ .typeErr) (is : Is ctx red Δ t (.variant cs) v)
    (h : Gives ctx red Δ (cases t arms) r) : ∃ (k : Nat) (name : String) (σ : Ty) (x : Val) (arm : Term → Term), v = variantVal name x ∧ cs[k]? = some (name, σ) ∧ arms[k]? = some arm ∧
      Gives ctx red ((σ, x) :: Δ) (arm (bound Δ.length)) r := by
  obtain ⟨_, h⟩ := h
  obtain ⟨cs', k, name, σ, e, x, υ, hs, hk, hb, run⟩ := inv_matchVariant ne h
  obtain ⟨ty, val⟩ := is [] _ _ hs
  cases ty
  rw [List.getElem?_map, Option.map_eq_some_iff] at hb
  obtain ⟨arm, ha, rfl⟩ := hb
  exact ⟨k, name, σ, x, arm, val.symm, hk, ha, υ, run⟩

/-- A variant whose case is known ran the arm of that case, wherever it stands and whatever others there are. -/
theorem gives_case {cs : List (String × Ty)} {arms : List (Term → Term)} {k : Nat} {name : String} {arm : Term → Term} (ne : r ≠ .typeErr)
    (is : Is ctx red Δ t (.variant cs) (variantVal name x)) (case : cs[k]? = some (name, σ)) (names : (cs.map Prod.fst).Nodup)
    (h : Gives ctx red Δ (cases t arms) r) (at_ : arms[k]? = some arm) : Gives ctx red ((σ, x) :: Δ) (arm (bound Δ.length)) r := by
  obtain ⟨j, name', σ', x', arm', e, hj, harm, run⟩ := gives_cases ne is h
  simp only [variantVal, CborVal.array.injEq, List.cons.injEq, CborVal.text.injEq, and_true] at e
  obtain ⟨rfl, rfl⟩ := e
  have lt : j < (cs.map Prod.fst).length := by simpa using (List.getElem?_eq_some_iff.mp hj).1
  obtain rfl : j = k := (List.Nodup.getElem?_inj lt names).mp (by simp [hj, case])
  rw [case] at hj
  rw [at_] at harm
  cases hj
  cases harm
  exact run

/-- Only one case of a variant can pass. -/
theorem holds_only {cs : List (String × Ty)} {n k : Nat} {name : String} {test : Term → Term} (is : Is ctx red Δ t (.variant cs) v)
    (case : cs[k]? = some (name, σ)) (h : Holds ctx red Δ (cases t (VaultProgram.only n k test))) :
    ∃ x, v = variantVal name x ∧ Holds ctx red ((σ, x) :: Δ) (test (bound Δ.length)) := by
  obtain ⟨j, name', σ', x, arm, e, hcs, harm, run⟩ := gives_cases okNe is h
  simp only [VaultProgram.only, List.getElem?_map, Option.map_eq_some_iff] at harm
  obtain ⟨i, hi, rfl⟩ := harm
  obtain ⟨_, rfl⟩ : j < n ∧ j = i := by simpa [List.getElem?_range'] using List.getElem?_eq_some_iff.mp hi
  by_cases same : j = k
  · subst same
    rw [case] at hcs
    cases hcs
    exact ⟨x, e, by simpa using run⟩
  · rw [ite_eq_right same] at run
    exact (no_holds run).elim

theorem holds_decode {ty : Ty} {raw : ByteArray} {s : Term → Term} (is : Is ctx red Δ t σ (.bytes raw))
    (h : Holds ctx red Δ (has (decode ty t) s)) :
    ∃ x, decodeLedgerCbor raw = .ok x ∧ conforms ty x = true ∧ Holds ctx red ((ty, x) :: Δ) (s (bound Δ.length)) := by
  obtain ⟨τ, ⟨_, h⟩ | ⟨x, g, h⟩⟩ := gives_matchOpt okNe h
  · exact (no_holds h).elim
  · obtain ⟨_, bs, hb, ty', e⟩ := inv_decode g
    cases ty'
    cases (is [] _ _ hb).2
    rcases e with e | ⟨y, e, dec, ok⟩
    · cases e
    · cases e
      exact ⟨x, dec, ok, h⟩

/-! ### Lists -/

theorem gives_fold {n : Nat} {xs : List Val} {i : Term} {s : Term → Term → Term} (is : Is ctx red Δ t (.vec τ n) (.array xs))
    (h : Gives ctx red Δ (fold t i s) (.ok w)) : ∃ σ acc, At ctx red Δ i σ (.ok acc) ∧
      Folds (fun x a b => Gives ctx red ((τ, x) :: (σ, a) :: Δ) (s (bound (Δ.length + 1)) (bound Δ.length)) (.ok b)) xs acc w := by
  obtain ⟨σ, h⟩ := h
  obtain ⟨ty, k, ys, acc, hv, hi, folds⟩ := inv_fold h
  obtain ⟨e, val⟩ := is [] _ _ hv
  cases e
  cases val
  exact ⟨σ, acc, hi, folds⟩

theorem holds_any {n : Nat} {xs : List Val} {test : Term → Term} (is : Is ctx red Δ t (.vec τ n) (.array xs))
    (h : Holds ctx red Δ (any t test)) : ∃ x ∈ xs, ∃ p, Holds ctx red ((τ, x) :: p :: Δ) (test (bound (Δ.length + 1))) := by
  obtain ⟨σ, acc, hi, folds⟩ := gives_fold is h
  rcases folds_any (test := fun x => ∃ p, Holds ctx red ((τ, x) :: p :: Δ) (test (bound (Δ.length + 1)))) (fun x a g => by
    rcases holds_or2 g with g | g
    · exact .inl (by simpa using (is_bound'.gives g).symm)
    · exact .inr ⟨_, g⟩) folds with e | ⟨x, hx, p, g⟩
  · cases e
    exact (no_holds ⟨_, hi⟩).elim
  · exact ⟨x, hx, p, g⟩

theorem holds_every {n : Nat} {xs : List Val} {test : Term → Term} (is : Is ctx red Δ t (.vec τ n) (.array xs))
    (h : Holds ctx red Δ (every t test)) : ∀ x ∈ xs, ∃ p, Holds ctx red ((τ, x) :: p :: Δ) (test (bound (Δ.length + 1))) := by
  obtain ⟨σ, acc, hi, folds⟩ := gives_fold is h
  exact folds_every (test := fun x => ∃ p, Holds ctx red ((τ, x) :: p :: Δ) (test (bound (Δ.length + 1)))) (fun x a g => by
    obtain ⟨g, g'⟩ := holds_and2 g
    exact ⟨by simpa using (is_bound'.gives g).symm, _, g'⟩) folds

theorem holds_contains {who : ByteArray} {ids : List ByteArray} {n : Nat} (hv : Is ctx red Δ t (.vec τ n) (byteStrings ids)) (is : Is ctx red Δ a σ (.bytes who))
    (h : Holds ctx red Δ (contains t a)) : who ∈ ids := by
  obtain ⟨x, hx, p, g⟩ := holds_any (test := fun y => eq y a) (xs := ids.map .bytes) hv h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  exact holds_eq_bytes is_bound is.push2 g ▸ hq

theorem holds_signedBy {who : ByteArray} (is : Is ctx red Δ t τ (.bytes who)) (h : Holds ctx red Δ (signedBy t)) : who ∈ ctx.signers :=
  holds_contains is_signers is h

/-! ### Sums -/

theorem fromBigEndian_bigEndian (width n : Nat) : fromBigEndian (bigEndian width n) = n % 256 ^ width := by
  have folds : ∀ (w acc : Nat), ((List.range w).map fun i => (n >>> (8 * (w - 1 - i))).toUInt8).foldl
      (fun acc x => acc * 256 + x.toNat) acc = acc * 256 ^ w + n % 256 ^ w := by
    intro w
    induction w with
    | zero => intro acc; simp [Nat.mod_one]
    | succ w ih =>
      intro acc
      have tail : ((fun i => (n >>> (8 * (w + 1 - 1 - i))).toUInt8) ∘ Nat.succ) = fun i => (n >>> (8 * (w - 1 - i))).toUInt8 := by
        funext i
        simp only [Function.comp_apply]
        congr 3
        omega
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, tail, List.foldl_cons, ih]
      have digit : ((n >>> (8 * (w + 1 - 1 - 0))).toUInt8).toNat = n / 256 ^ w % 256 := by
        rw [show w + 1 - 1 - 0 = w by omega, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
        simp
      rw [digit, Nat.pow_succ, Nat.mod_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256, Nat.mul_comm (n / 256 ^ w % 256)]
      omega
  unfold fromBigEndian bigEndian
  rw [← Array.foldl_toList]
  simpa using folds width 0

theorem asNat_u256 (n : Nat) : asNat (.bytes (bigEndian 32 n)) = some (n % 2 ^ 256) := by
  simp only [asNat, fromBigEndian_bigEndian]

theorem is_add {p q : Nat} (ha : Is ctx red Δ a .u64 (.uint p)) (hb : Is ctx red Δ b .u64 (.uint q)) :
    Is ctx red Δ (add a b) (.option .u64) (if p + q < 2 ^ 64 then someVal (.uint (p + q)) else .null) := fun Δ' _ _ g => by
  obtain ⟨_, _, _, _, gx, gy, rfl, e⟩ := inv_add g
  obtain ⟨rfl, rfl⟩ := ha Δ' _ _ gx
  obtain ⟨_, rfl⟩ := hb Δ' _ _ gy
  exact ⟨rfl, by simpa [arith, asNat] using e.symm⟩

/-- A sum of amounts that is there is the sum. -/
theorem is_add_amounts {x y : ByteArray} (ha : Is ctx red Δ a .u256 (.bytes x)) (hb : Is ctx red Δ b σ (.bytes y)) :
    Is ctx red Δ (add a b) (.option .u256) (if fromBigEndian x + fromBigEndian y < 2 ^ 256
      then someVal (.bytes (bigEndian 32 (fromBigEndian x + fromBigEndian y))) else .null) := fun Δ' _ _ g => by
  obtain ⟨_, _, _, _, gx, gy, rfl, e⟩ := inv_add g
  obtain ⟨rfl, rfl⟩ := ha Δ' _ _ gx
  obtain ⟨_, rfl⟩ := hb Δ' _ _ gy
  exact ⟨rfl, by simpa [arith, asNat] using e.symm⟩

theorem gives_digestOf (is : Is ctx red Δ t τ x) (h : Gives ctx red Δ (digestOf t) (.ok w)) :
    ∃ bs, encodeLedgerCbor x = .ok bs ∧ w = .bytes (sha256 bs) := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, bs, inner, rfl⟩ := inv_sha256 h
  obtain ⟨_, y, _, h, enc, e⟩ := inv_encode inner
  cases e
  cases (is [] _ _ h).2
  exact ⟨bs, enc, rfl⟩

theorem is_wide {k : Nat} (ha : Is ctx red Δ a .u64 (.uint k)) : Is ctx red Δ (wide a) .u256 (.bytes (bigEndian 32 k)) := fun Δ' _ _ g => by
  obtain ⟨_, _, gx, rfl, rfl⟩ := inv_wide g
  cases (ha Δ' _ _ gx).2
  exact ⟨rfl, rfl⟩

theorem gives_mul {k : Nat} (small : k < 2 ^ 256) (h : Gives ctx red Δ (mul a (u256 k)) (.ok (someVal w))) :
    ∃ x, Gives ctx red Δ a (.ok x) ∧ ∀ b, x = .bytes b → asNat w = some (fromBigEndian b * k) := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, _, x, y, gx, gy, _, e⟩ := inv_mul h
  refine ⟨x, ⟨_, gx⟩, ?_⟩
  rintro b rfl
  cases (is_u256 [] _ _ gy).2
  rw [arith, asNat_u256, Nat.mod_eq_of_lt small] at e
  simp only [asNat, ↓reduceIte, EvalResult.ok.injEq] at e
  split at e
  · rename_i fits
    have e : w = .bytes (bigEndian 32 (fromBigEndian b * k)) := by simpa [someVal] using e.symm
    rw [e, asNat_u256, Nat.mod_eq_of_lt fits]
  · cases e

/-- A total is at most the sum of what each element is at most: a sum that would overflow leaves an element out. -/
theorem total_le {α : Type} {n : Nat} {xs : List α} {view : α → Val} {of : Term → Term} (f : α → Nat)
    (is : Is ctx red Δ t (.vec τ n) (.array (xs.map view)))
    (each_ : ∀ x ∈ xs, ∀ p y, Gives ctx red ((τ, view x) :: p :: Δ) (of (bound (Δ.length + 1))) (.ok y) → ∃ m, asNat y = some m ∧ m ≤ f x)
    (h : Gives ctx red Δ (VaultProgram.total t of) (.ok w)) : ∃ b, w = .bytes b ∧ fromBigEndian b ≤ (xs.map f).sum := by
  obtain ⟨σ, acc, hi, folds⟩ := gives_fold is h
  have start := (is_u256 [] _ _ hi).2
  have sums : ∀ b, acc = .bytes b → ∃ b', w = .bytes b' ∧ fromBigEndian b' ≤ fromBigEndian b + (xs.map f).sum := by
    clear is hi start h
    generalize hvs : xs.map view = vs at folds
    induction folds generalizing xs with
    | nil acc => cases List.map_eq_nil_iff.mp hvs; rintro b rfl; exact ⟨b, rfl, by simp⟩
    | @cons v vs acc next out step _ ih =>
      obtain ⟨x, xs, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hvs
      rintro b rfl
      have ih := ih (xs := xs) (fun y hy => each_ y (List.mem_cons_of_mem _ hy)) rfl
      simp only [List.map_cons, List.sum_cons]
      obtain ⟨_, ⟨_, g⟩ | ⟨y, g, g'⟩⟩ := gives_matchOpt okNe step
      · cases is_bound'.gives g
        obtain ⟨b', e, le⟩ := ih _ rfl
        exact ⟨b', e, by omega⟩
      · cases is_bound.gives g'
        obtain ⟨_, _, u, v, gu, gv, _, e⟩ := inv_add g
        cases (is_bound' [] _ _ gu).2
        obtain ⟨m, hm, le⟩ := each_ x List.mem_cons_self _ _ ⟨_, gv⟩
        rw [arith, hm] at e
        simp only [asNat, ↓reduceIte, EvalResult.ok.injEq] at e
        split at e
        · rename_i fits
          cases e
          obtain ⟨b', e, le'⟩ := ih _ rfl
          rw [fromBigEndian_bigEndian, Nat.mod_eq_of_lt (by simpa using fits)] at le'
          exact ⟨b', e, by omega⟩
        · cases e
  obtain ⟨b, e, le⟩ := sums _ start
  rw [fromBigEndian_bigEndian] at le
  exact ⟨b, e, by simpa using le⟩

/-- A total that fits is the sum. -/
theorem total_eq {α : Type} {n : Nat} {xs : List α} {view : α → Val} {of : Term → Term} (f : α → Nat)
    (is : Is ctx red Δ t (.vec τ n) (.array (xs.map view)))
    (each_ : ∀ x ∈ xs, ∀ p y, Gives ctx red ((τ, view x) :: p :: Δ) (of (bound (Δ.length + 1))) (.ok y) → asNat y = some (f x))
    (fits : (xs.map f).sum < 2 ^ 256) (h : Gives ctx red Δ (VaultProgram.total t of) (.ok w)) : ∃ b, w = .bytes b ∧ fromBigEndian b = (xs.map f).sum := by
  obtain ⟨σ, acc, hi, folds⟩ := gives_fold is h
  have start := (is_u256 [] _ _ hi).2
  have sums : ∀ b, acc = .bytes b → fromBigEndian b + (xs.map f).sum < 2 ^ 256 → ∃ b', w = .bytes b' ∧ fromBigEndian b' = fromBigEndian b + (xs.map f).sum := by
    clear is hi start h fits
    generalize hvs : xs.map view = vs at folds
    induction folds generalizing xs with
    | nil acc => cases List.map_eq_nil_iff.mp hvs; rintro b rfl _; exact ⟨b, rfl, by simp⟩
    | @cons v vs acc next out step _ ih =>
      obtain ⟨x, xs, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hvs
      rintro b rfl fits
      have ih := ih (xs := xs) (fun y hy => each_ y (List.mem_cons_of_mem _ hy)) rfl
      simp only [List.map_cons, List.sum_cons] at fits ⊢
      have sum : ∀ {τ' : Ty} {u : Val}, At ctx red ((τ, view x) :: (σ, .bytes b) :: Δ) (add (bound Δ.length) (of (bound (Δ.length + 1)))) τ' (.ok u) →
          u = someVal (.bytes (bigEndian 32 (fromBigEndian b + f x))) := fun g => by
        obtain ⟨_, _, u, v, gu, gv, _, e⟩ := inv_add g
        cases (is_bound' [] _ _ gu).2
        rw [arith, each_ x List.mem_cons_self _ _ ⟨_, gv⟩] at e
        simp only [asNat, ↓reduceIte, EvalResult.ok.injEq] at e
        rw [ite_eq_left (by omega)] at e
        exact e.symm
      obtain ⟨_, ⟨g, _⟩ | ⟨y, g, g'⟩⟩ := gives_matchOpt okNe step
      · exact absurd (sum g) (by simp [someVal])
      · cases is_bound.gives g'
        have e : y = .bytes (bigEndian 32 (fromBigEndian b + f x)) := by simpa [someVal] using sum g
        obtain ⟨b', out, eq⟩ := ih _ e (by rw [fromBigEndian_bigEndian, Nat.mod_eq_of_lt (by omega)]; omega)
        rw [fromBigEndian_bigEndian, Nat.mod_eq_of_lt (by omega)] at eq
        exact ⟨b', out, by omega⟩
  obtain ⟨b, hb, eq⟩ := sums _ start (by simpa [fromBigEndian_bigEndian] using fits)
  exact ⟨b, hb, by simpa [fromBigEndian_bigEndian] using eq⟩

/-- A count is at least how many elements cannot fail the test, unless it is as large as a count gets. -/
theorem count_ge {α : Type} {n : Nat} {xs : List α} {view : α → Val} {test : Term → Term} (p : α → Bool)
    (is : Is ctx red Δ t (.vec τ n) (.array (xs.map view)))
    (passes : ∀ x ∈ xs, p x = true → ∀ q, ¬ Fails ctx red ((τ, view x) :: q :: Δ) (test (bound (Δ.length + 1))))
    (h : Gives ctx red Δ (VaultProgram.count t test) (.ok w)) : ∃ m, w = .uint m ∧ (xs.countP p ≤ m ∨ 2 ^ 64 ≤ m + 1) := by
  obtain ⟨σ, acc, hi, folds⟩ := gives_fold is h
  obtain ⟨rfl, start⟩ := is_u64 [] _ _ hi
  have counts : ∀ k, acc = .uint k → ∃ m, w = .uint m ∧ (k + xs.countP p ≤ m ∨ 2 ^ 64 ≤ m + 1) ∧ k ≤ m := by
    clear is hi start h
    generalize hvs : xs.map view = vs at folds
    induction folds generalizing xs with
    | nil acc => cases List.map_eq_nil_iff.mp hvs; rintro k rfl; exact ⟨k, rfl, .inl (by simp), Nat.le_refl _⟩
    | @cons v vs acc next out step _ ih =>
      obtain ⟨x, xs, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hvs
      rintro k rfl
      have ih := ih (xs := xs) (fun y hy => passes y (List.mem_cons_of_mem _ hy)) rfl
      rcases gives_ite okNe step with ⟨_, g⟩ | ⟨f, g⟩
      · have one : (1 : UInt64).toNat = 1 := rfl
        have fits := is_add (is_bound' (ctx := ctx) (red := red) (Δ := Δ) (q := (τ, view x)) (p := (.u64, .uint k))) (is_u64 (n := 1))
        split at fits
        · rcases is_matchOpt okNe fits g with ⟨e, _⟩ | ⟨y, e, g⟩
          · cases e
          · cases e
            cases is_bound.gives g
            obtain ⟨m, e, ge, le⟩ := ih _ rfl
            refine ⟨m, e, ?_, by omega⟩
            rw [List.countP_cons]
            split <;> omega
        · rcases is_matchOpt okNe fits g with ⟨_, g⟩ | ⟨_, e, _⟩
          · cases is_bound'.gives g
            obtain ⟨m, e, _, ge⟩ := ih _ rfl
            exact ⟨m, e, .inr (by omega), ge⟩
          · cases e
      · cases is_bound'.gives g
        obtain ⟨m, e, ge, le⟩ := ih _ rfl
        refine ⟨m, e, ?_, le⟩
        have : p x ≠ true := fun hx => passes x List.mem_cons_self hx _ f
        simpa [List.countP_cons, this] using ge
  obtain ⟨m, e, ge, _⟩ := counts _ start
  exact ⟨m, e, ge.imp_left fun ge => by simpa using ge⟩

theorem holds_hasRole {who : ByteArray} {role : String} (is : Is ctx red Δ t τ (.bytes who)) (h : Holds ctx red Δ (hasRole t role)) :
    (who, role.toUTF8) ∈ ctx.caps := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, _, _, _, g, g', e⟩ := inv_hasCap h
  cases (is [] _ _ g).2
  cases (inv_litBytes g').1
  simpa using e.symm

end terms

end ChronologLedger.CRL

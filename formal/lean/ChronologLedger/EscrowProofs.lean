import ChronologLedger.CrlSound
import ChronologLedger.Escrow
import ChronologLedger.Settlement

/-!
# What the escrow program guarantees

For every accepted transition that consumes an input the escrow program guards, whatever else it
does: the redeemer is `Release` or `Refund`; a release happens before the deadline and pays the
seller; a refund happens from the deadline on, or with the seller's signature, and pays the buyer.
Paying means at least one output is allocated to that input, and every one that is belongs to the
party alone, carries no capability and holds exactly the escrowed asset.
-/

namespace ChronologLedger

open CRL

/-- An entry is the asset a datum names. -/
def IsAsset (asset : Val) (e : ResourceEntry) : Prop :=
  asset.field? "resourceId" = some (.bytes e.resourceId) ∧ asset.field? "amount" = some (amountBytes e.quantity) ∧
  asset.field? "units" = some (byteStrings e.unitIds)

/-- `o` belongs to the party the datum `d` names as `role`, carries no capability, and holds exactly
    the asset of `d`. -/
def PaidTo (d : Val) (role : String) (o : VersionedObject) : Prop :=
  ∃ p asset e, d.field? role = some (.bytes p) ∧ d.field? "asset" = some asset ∧
    o.ownership = .ownedByPrincipal p ∧ o.capability = none ∧ o.resources = [e] ∧ IsAsset asset e

/-- The outputs allocated to input `i`, of which there is one, each pay `role`. -/
def SettledTo (b : IntentBody) (outputs : List VersionedObject) (i : Nat) (d : Val) (role : String) : Prop :=
  (∃ o, o ∈ allocatedOutputs b outputs i) ∧ ∀ o ∈ allocatedOutputs b outputs i, PaidTo d role o

section view
variable (o : VersionedObject) (q : ProposedObject)

theorem outputView_allocated : (outputView o q).field? "allocatedTo" = some (optVal .uint q.allocatedTo) := by
  simp [outputView, fields, CborVal.field?]
theorem outputView_capability : (outputView o q).field? "hasCapability" = some (.bool o.capability.isSome) := by
  simp [outputView, fields, CborVal.field?]
theorem outputView_ownership : (outputView o q).field? "ownership" = some (ownershipView o.ownership) := by
  simp [outputView, fields, CborVal.field?]
theorem outputView_resources : (outputView o q).field? "resources" = some (.array (o.resources.map entryView)) := by
  simp [outputView, fields, CborVal.field?]
end view

section program
variable {ctx : TransitionContext} {red : Ty} {Γ : List Ty} {ρ : Env} {τ α : Ty} {o : VersionedObject} {q : ProposedObject}
  {a w : Val} {i : Nat}

/-- Whether an output is allocated to input `i`, as the program tests it. -/
theorem allocation_test
    (h : Ev ctx red (outputTy :: α :: .u64 :: Γ) (outputView o q :: a :: .uint i :: ρ)
      (.matchOption (.getField (.var 0) 0) (.litBool false) (.eq (.var 0) (.var 3))) τ w) :
    w = .bool (decide (q.allocatedTo = some i)) := by
  obtain ⟨t, ⟨hs, hn⟩ | ⟨y, σ, hs, he⟩⟩ := inv_matchOption h
  · have f := (var_field hs rfl rfl rfl).2
    rw [outputView_allocated] at f
    rw [inv_bool hn]
    cases e : q.allocatedTo with
    | none => simp
    | some j => simp [e, optVal, someVal] at f
  · have f := (var_field hs rfl rfl rfl).2
    rw [outputView_allocated] at f
    cases e : q.allocatedTo with
    | none => simp [e, optVal, someVal] at f
    | some j =>
      simp only [e, optVal, someVal, Option.map_some, Option.getD_some, Option.some.injEq, CborVal.array.injEq,
        List.cons.injEq, true_and, and_true] at f
      obtain ⟨_, _, x, z, hx, hz, rfl⟩ := inv_eq he
      have ex := (inv_var hx).2
      have ez := (inv_var hz).2
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ex ez
      rw [← ex, ← ez, ← f]
      simp only [valEq, Option.some.injEq]
      rfl

/-- An output owned by the principal in field `who` of the datum, with no capability. -/
theorem owner_test {t r β : Ty} {x rv d : Val} {who : Nat} {name : String}
    (field : [("agreement", Ty.bytes32), ("arbiter", .option .bytes32), ("asset", resourceTy), ("buyer", .bytes32),
      ("deadlineMs", .u64), ("seller", .bytes32)][who]? = some (name, β))
    (h : Ev ctx red [outputTy, α, .u64, t, r, escrowDatumTy] [outputView o q, a, .uint i, x, rv, d]
      (.and (.not (.getField (.var 0) 3)) (.matchVariant (.getField (.var 0) 6)
        [.litBool false, .litBool false, .eq (.var 0) (.getField (.var 6) who), .litBool false])) τ (.bool true)) :
    ∃ p, d.field? name = some (.bytes p) ∧ o.ownership = .ownedByPrincipal p ∧ o.capability = none := by
  obtain ⟨⟨_, hc⟩, _, hm⟩ := inv_and h
  obtain ⟨b, _, hb, eb⟩ := inv_not hc
  have cap := (var_field hb rfl rfl rfl).2
  rw [outputView_capability] at cap
  have none_ : o.capability = none := by
    cases e : o.capability with
    | none => rfl
    | some _ => simp [e] at cap; simp [← cap] at eb
  obtain ⟨cs, k, tag, u, br, y, σ, hs, hk, hbr, run⟩ := inv_matchVariant okNe hm
  obtain ⟨ty, f⟩ := var_field hs rfl rfl rfl
  rw [outputView_ownership] at f
  cases ty
  match k, hk, hbr with
  | 0, _, hbr => cases hbr; exact (no_true run).elim
  | 1, _, hbr => cases hbr; exact (no_true run).elim
  | 3, _, hbr => cases hbr; exact (no_true run).elim
  | 2, hk, hbr =>
    cases hk
    cases hbr
    obtain ⟨_, _, v, z, hv, hz, e⟩ := inv_eq run
    have ev := (inv_var hv).2
    have ez := (var_field hz rfl rfl field).2
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ev
    subst ev
    cases own : o.ownership with
    | ownedByPrincipal p =>
      simp only [own, ownershipView, variantVal, Option.some.injEq, CborVal.array.injEq, List.cons.injEq, true_and, and_true] at f
      subst f
      have same : valEq 33 (.bytes p) z = true := by simpa using e.symm
      rw [valEq_bytes (d := 32) same] at ez
      exact ⟨p, ez, rfl, none_⟩
    | _ => simp [own, ownershipView, variantVal] at f
  | k+4, hk, _ => simp at hk

/-- An output holding exactly the asset of the datum. -/
theorem asset_test {t r : Ty} {x rv d : Val}
    (h : Ev ctx red [outputTy, α, .u64, t, r, escrowDatumTy] [outputView o q, a, .uint i, x, rv, d]
      (.and (.eq (.vecLen (.getField (.var 0) 7)) (.litU64 1))
        (.matchOption (.vecGet (.getField (.var 0) 7) (.litU64 0)) (.litBool false) (.eq (.var 0) (.getField (.var 6) 2))))
      τ (.bool true)) :
    ∃ asset e, d.field? "asset" = some asset ∧ o.resources = [e] ∧ IsAsset asset e := by
  obtain ⟨⟨_, hl⟩, _, hm⟩ := inv_and h
  obtain ⟨_, _, n, one, hn, h1, e⟩ := inv_eq hl
  obtain ⟨_, xs, hxs, rfl⟩ := inv_vecLen hn
  have res := (var_field hxs rfl rfl rfl).2
  rw [outputView_resources] at res
  simp only [Option.some.injEq, CborVal.array.injEq] at res
  subst res
  have len : valEq 33 (.uint (o.resources.map entryView).length) one = true := by simpa using e.symm
  rw [inv_u64 h1] at len
  have len := valEq_uint (d := 32) len
  have : o.resources.length = 1 := by
    simp only [List.length_map, CborVal.uint.injEq] at len
    rw [← len]; rfl
  obtain ⟨entry, single⟩ := List.length_eq_one_iff.mp this
  obtain ⟨_, ⟨_, hn⟩ | ⟨y, _, hs, he⟩⟩ := inv_matchOption hm
  · exact (no_true hn).elim
  · obtain ⟨_, _, ys, k, hys, hk, ey⟩ := inv_vecGet hs
    have res := (var_field hys rfl rfl rfl).2
    rw [outputView_resources] at res
    simp only [Option.some.injEq, CborVal.array.injEq] at res
    subst res
    have zero := inv_u64 hk
    simp only [CborVal.uint.injEq] at zero
    have zero : k = 0 := zero
    subst zero
    simp only [single, List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.map_some, Option.getD_some, someVal,
      CborVal.array.injEq, List.cons.injEq, true_and, and_true] at ey
    subst ey
    obtain ⟨_, _, v, z, hv, hz, e⟩ := inv_eq he
    have ev := (inv_var hv).2
    have ez := (var_field hz rfl rfl rfl).2
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ev
    subst ev
    have same : valEq (32+1) (entryView entry) z = true := by simpa using e.symm
    refine ⟨z, entry, ez, single, ?_, ?_, ?_⟩
    · obtain ⟨y, hy, e⟩ := valEq_field same (name := "resourceId") (x := .bytes entry.resourceId) (by simp)
      rw [hy, valEq_bytes (d := 31) e]
    · obtain ⟨y, hy, e⟩ := valEq_field same (name := "amount") (x := amountBytes entry.quantity) (by simp)
      rw [hy, valEq_bytes (d := 31) e]; rfl
    · obtain ⟨y, hy, e⟩ := valEq_field same (name := "units") (x := byteStrings entry.unitIds) (by simp)
      rw [hy, valEq_byteStrings (d := 30) e]

/-- `pays`: what the payout rule of `release` and `refund` says of the outputs. -/
theorem pays_test {t r β : Ty} {x rv d : Val} {who : Nat} {name : String} {pairs : List (VersionedObject × ProposedObject)}
    (outs : ctx.outputs = pairs.map fun (o, q) => outputView o q)
    (field : [("agreement", Ty.bytes32), ("arbiter", .option .bytes32), ("asset", resourceTy), ("buyer", .bytes32),
      ("deadlineMs", .u64), ("seller", .bytes32)][who]? = some (name, β))
    (h : Ev ctx red [.u64, t, r, escrowDatumTy] [.uint i, x, rv, d]
      (EscrowProgram.pays (Build.bound 0) (Build.bound 3) who 4) τ (.bool true)) :
    (∃ x ∈ pairs, x.2.allocatedTo = some i) ∧ ∀ x ∈ pairs, x.2.allocatedTo = some i → PaidTo d name x.1 := by
  have h : Ev ctx red [.u64, t, r, escrowDatumTy] [.uint i, x, rv, d]
      (.and
        (.fold .ctxOutputs (.litBool false)
          (.or (.var 1) (.matchOption (.getField (.var 0) 0) (.litBool false) (.eq (.var 0) (.var 3)))))
        (.fold .ctxOutputs (.litBool true)
          (.and (.var 1) (.or (.not (.matchOption (.getField (.var 0) 0) (.litBool false) (.eq (.var 0) (.var 3))))
            (.and
              (.and (.not (.getField (.var 0) 3)) (.matchVariant (.getField (.var 0) 6)
                [.litBool false, .litBool false, .eq (.var 0) (.getField (.var 6) who), .litBool false]))
              (.and (.eq (.vecLen (.getField (.var 0) 7)) (.litU64 1))
                (.matchOption (.vecGet (.getField (.var 0) 7) (.litU64 0)) (.litBool false)
                  (.eq (.var 0) (.getField (.var 6) 2))))))))) τ (.bool true) := h
  obtain ⟨⟨_, some_⟩, _, all⟩ := inv_and h
  constructor
  · obtain ⟨et, k, xs, acc, hv, hi, folds⟩ := inv_fold some_
    obtain ⟨ev, ety⟩ := inv_outputs hv
    simp only [CborVal.array.injEq] at ev
    cases ety
    have start := inv_bool hi
    rcases folds_any (test := fun y => ∀ o q, y = outputView o q → q.allocatedTo = some i) (fun y b s => by
        obtain ⟨_, s⟩ := s
        rcases inv_or s with ⟨_, s⟩ | ⟨_, s⟩
        · have := (inv_var s).2
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at this
          exact .inl this
        · refine .inr fun o q e => ?_
          subst e
          simpa using allocation_test s) folds with e | ⟨y, hy, e⟩
    · rw [start] at e
      simp at e
    · rw [ev, outs] at hy
      obtain ⟨⟨o, q⟩, mem, rfl⟩ := List.mem_map.mp hy
      exact ⟨(o, q), mem, e o q rfl⟩
  · obtain ⟨et, k, xs, acc, hv, hi, folds⟩ := inv_fold all
    obtain ⟨ev, ety⟩ := inv_outputs hv
    simp only [CborVal.array.injEq] at ev
    cases ety
    have every := folds_every (test := fun y => ∀ o q, y = outputView o q → q.allocatedTo = some i → PaidTo d name o)
      (fun y b s => by
        obtain ⟨_, s⟩ := s
        obtain ⟨⟨_, held⟩, _, s⟩ := inv_and s
        have := (inv_var held).2
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at this
        refine ⟨this, fun o q e mine => ?_⟩
        subst e
        rcases inv_or s with ⟨_, s⟩ | ⟨_, s⟩
        · obtain ⟨b, _, hb, eb⟩ := inv_not s
          have found := allocation_test hb
          simp only [mine, decide_true, CborVal.bool.injEq] at found
          subst found
          cases eb
        · obtain ⟨⟨_, own⟩, _, holds⟩ := inv_and s
          obtain ⟨p, hp, owner, nocap⟩ := owner_test field own
          obtain ⟨asset, entry, ha, single, isAsset⟩ := asset_test holds
          exact ⟨p, asset, entry, hp, ha, owner, nocap, single, isAsset⟩) folds
    rintro ⟨o, q⟩ mem mine
    exact every (outputView o q) (by rw [ev, outs]; exact List.mem_map.mpr ⟨(o, q), mem, rfl⟩) o q rfl mine
end program

/-- The deadline a datum names. -/
def deadlineOf (d : Val) : Option Nat := (d.field? "deadlineMs").bind asNat

/-- What an accepted settlement of an escrow did, by its redeemer. -/
def EscrowSettled (now : Nat) (signers : List PrincipalId) (d redeemer : Val) (settled : String → Prop) : Prop :=
  (∃ x, redeemer = variantVal "Release" x ∧ (∃ t, deadlineOf d = some t ∧ now < t) ∧ settled "seller") ∨
  ∃ x, redeemer = variantVal "Refund" x ∧
    ((∃ t, deadlineOf d = some t ∧ t ≤ now) ∨ ∃ p ∈ signers, d.field? "seller" = some (.bytes p)) ∧ settled "buyer"

/-- A signer test found the principal it was asked for among the signers. -/
theorem signed_test {ctx : TransitionContext} {red : Ty} {Γ : List Ty} {ρ : Env} {τ : Ty} {k who : Nat}
    {fs : List (String × Ty)} {w : Val} {name : String} {β : Ty} (ty : Γ[k]? = some (.record fs)) (val : ρ[k]? = some w)
    (field : fs[who]? = some (name, β))
    (h : Ev ctx red Γ ρ (.fold .ctxSigners (.litBool false) (.or (.var 1) (.eq (.var 0) (.getField (.var (k+2)) who)))) τ
      (.bool true)) : ∃ p ∈ ctx.signers, w.field? name = some (.bytes p) := by
  obtain ⟨et, n, xs, acc, hv, hi, folds⟩ := inv_fold h
  obtain ⟨ev, _⟩ := inv_signers hv
  simp only [byteStrings, CborVal.array.injEq] at ev
  rcases folds_any (test := fun y => ∀ p, y = .bytes p → w.field? name = some (.bytes p)) (fun y b s => by
      obtain ⟨_, s⟩ := s
      rcases inv_or s with ⟨_, s⟩ | ⟨_, s⟩
      · have := (inv_var s).2
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at this
        exact .inl this
      · refine .inr fun p e => ?_
        subst e
        obtain ⟨_, _, v, z, hv, hz, e⟩ := inv_eq s
        have ev := (inv_var hv).2
        have ez := (var_field hz (by simpa using ty) (by simpa using val) field).2
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ev
        subst ev
        have same : valEq 33 (.bytes p) z = true := by simpa using e.symm
        rw [ez, valEq_bytes (d := 32) same]) folds with e | ⟨y, hy, e⟩
  · rw [inv_bool hi] at e
    simp at e
  · rw [ev] at hy
    obtain ⟨p, mem, rfl⟩ := List.mem_map.mp hy
    exact ⟨p, mem, e p rfl⟩

/-- The escrow program, accepting on a consumed input. -/
theorem escrow_accepts {ctx : TransitionContext} {i : Nat} {pairs : List (VersionedObject × ProposedObject)} {τ : Ty}
    (target : ctx.target = targetView (.input i)) (outs : ctx.outputs = pairs.map fun (o, q) => outputView o q)
    (h : Res ctx escrowRedeemerTy [escrowRedeemerTy, escrowDatumTy] [ctx.redeemerVal, ctx.targetDatumVal]
      (EscrowProgram.body 2) τ (.done .accept)) :
    EscrowSettled ctx.effectiveTimeMs ctx.signers ctx.targetDatumVal ctx.redeemerVal fun role =>
      (∃ x ∈ pairs, x.2.allocatedTo = some i) ∧ ∀ x ∈ pairs, x.2.allocatedTo = some i → PaidTo ctx.targetDatumVal role x.1 := by
  open Build EscrowProgram in
  have h : Res ctx escrowRedeemerTy [escrowRedeemerTy, escrowDatumTy] [ctx.redeemerVal, ctx.targetDatumVal]
      (.matchVariant (.var 0) [
        .matchVariant .ctxTarget [.reject 1001, lock (bound 0) (bound 3) 4, .reject 1001],
        .matchVariant .ctxTarget [refund (bound 0) (bound 3) 4, .reject 1001, .reject 1001],
        .matchVariant .ctxTarget [release (bound 0) (bound 3) 4, .reject 1001, .reject 1001]]) τ (.done .accept) := h
  -- the arm that ran, and in it the arm for a consumed input
  have onInput : ∀ {t σ y} {arms : List Expr}, Res ctx escrowRedeemerTy [t, escrowRedeemerTy, escrowDatumTy]
      [y, ctx.redeemerVal, ctx.targetDatumVal] (.matchVariant .ctxTarget arms) σ (.done .accept) →
      ∃ b υ, arms[0]? = some b ∧ Res ctx escrowRedeemerTy [.u64, t, escrowRedeemerTy, escrowDatumTy]
        [.uint i, y, ctx.redeemerVal, ctx.targetDatumVal] b υ (.done .accept) := by
    intro t σ y arms h
    obtain ⟨cs, k, tag, u, b, z, υ, hs, hk, hb, run⟩ := inv_matchVariant doneNe h
    obtain ⟨v, ty⟩ := inv_target hs
    rw [target] at v
    simp only [targetView, variantVal, CborVal.array.injEq, List.cons.injEq, CborVal.text.injEq, and_true] at v
    obtain ⟨rfl, rfl⟩ := v
    cases ty
    match k, hk with
    | 0, hk => cases hk; exact ⟨b, υ, hb, run⟩
    | 1, hk => simp at hk
    | 2, hk => simp at hk
    | k+3, hk => simp at hk
  obtain ⟨cs, k, tag, u, b, y, σ, hs, hk, hb, run⟩ := inv_matchVariant doneNe h
  obtain ⟨ty, v⟩ := inv_var hs
  simp only [List.getElem?_cons_zero, Option.some.injEq] at ty v
  cases ty
  match k, hk, hb with
  | 0, _, hb =>
    cases hb
    obtain ⟨b, _, hb, run⟩ := onInput run
    cases hb
    exact (no_accept_from_reject run).elim
  | 1, hk, hb =>
    cases hk
    cases hb
    obtain ⟨b, _, hb, run⟩ := onInput run
    cases hb
    open Build EscrowProgram in
    have run : Res ctx escrowRedeemerTy _ _ (.ite
        (.or (.le (.getField (.var 3) 4) .ctxEffectiveTimeMs)
          (.fold .ctxSigners (.litBool false) (.or (.var 1) (.eq (.var 0) (.getField (.var (3+2)) 5)))))
        (.ite (pays (bound 0) (bound 3) 3 4) .accept (.reject 1008)) (.reject 1007)) _ (.done .accept) := run
    obtain ⟨⟨_, due⟩, rest⟩ := inv_rule run
    obtain ⟨⟨_, pays⟩, _⟩ := inv_rule rest
    have paid := pays_test outs (name := "buyer") rfl pays
    refine .inr ⟨y, v, ?_, paid⟩
    rcases inv_or due with ⟨_, late⟩ | ⟨_, signed⟩
    · obtain ⟨_, _, x, z, t, now, hx, hz, ex, ez, e⟩ := inv_le late
      have deadline := (var_field hx rfl rfl rfl).2
      rw [inv_now hz] at ez
      simp only [asNat, Option.some.injEq] at ez
      subst ez
      exact .inl ⟨t, by rw [deadlineOf, deadline]; exact ex, by simpa using e.symm⟩
    · exact .inr (signed_test rfl rfl rfl signed)
  | 2, hk, hb =>
    cases hk
    cases hb
    obtain ⟨b, _, hb, run⟩ := onInput run
    cases hb
    open Build EscrowProgram in
    have run : Res ctx escrowRedeemerTy _ _ (.ite (.lt .ctxEffectiveTimeMs (.getField (.var 3) 4))
        (.ite (or2 (signedBy (get (bound 0) 3)) (has (get (bound 0) 1) fun a =>
            actsFor a escrowReleaseScope (get (get (bound 0) 2) 0) (get (bound 0) 0)) 4)
          (.ite (pays (bound 0) (bound 3) 5 4) .accept (.reject 1008)) (.reject 1006)) (.reject 1005)) _ (.done .accept) := run
    obtain ⟨⟨_, early⟩, rest⟩ := inv_rule run
    obtain ⟨_, rest⟩ := inv_rule rest
    obtain ⟨⟨_, pays⟩, _⟩ := inv_rule rest
    refine .inl ⟨y, v, ?_, pays_test outs (name := "seller") rfl pays⟩
    obtain ⟨_, _, x, z, now, t, hx, hz, ex, ez, e⟩ := inv_lt early
    have deadline := (var_field hz rfl rfl rfl).2
    rw [inv_now hx] at ex
    simp only [asNat, Option.some.injEq] at ex
    subst ex
    exact ⟨t, by rw [deadlineOf, deadline]; exact ez, by simpa using e.symm⟩
  | k+3, hk, _ => simp at hk

/-! ## In a transition -/

theorem typedDatum_ok {t : Ty} {raw : ByteArray} {code : String} {v : Val} (h : typedDatum t raw code = .ok v) :
    decodeLedgerCbor raw = .ok v := by
  simp only [typedDatum, bind_ok, recode_ok, require_ok, pure_ok, Except.ok.injEq] at h
  obtain ⟨_, h, _, _, rfl⟩ := h
  exact h

structure Contextual (t : CheckedTx) (place : PredicateTarget) (arg : ByteArray) (ctx : TransitionContext) : Prop where
  target : ctx.target = targetView place
  datum : ∃ raw, targetDatum t place = .ok raw ∧ decodeLedgerCbor raw = .ok ctx.targetDatumVal
  redeemer : decodeLedgerCbor arg = .ok ctx.redeemerVal
  now : ctx.effectiveTimeMs = t.effectiveTimeMs
  signers : ctx.signers = t.body.requiredSigners
  outputs : ctx.outputs = (t.loaded.outputs.zip t.body.proposedOutputs).map fun (o, q) => outputView o q

theorem predicateContext_ok {t : CheckedTx} {target : PredicateTarget} {p : Program} {ref : Digest32} {redeemer : ByteArray}
    {ctx : TransitionContext} (h : predicateContext t target p ref redeemer = .ok ctx) : Contextual t target redeemer ctx := by
  simp only [predicateContext, bind_ok, require_ok, pure_ok, Except.ok.injEq] at h
  obtain ⟨raw, hraw, d, hd, r, hr, _, _, _, _, rfl⟩ := h
  exact ⟨rfl, ⟨raw, hraw, typedDatum_ok hd⟩, typedDatum_ok hr, rfl, rfl, rfl⟩

/-- An accepted predicate ran to `accept` on the context of its target. -/
theorem runPredicate_ok {t : CheckedTx} {k : Known} {target : PredicateTarget} {ref : Digest32} {r : TargetedRedeemer} {p : Program}
    (known : k.program ref = some p) (h : (runPredicate t k ((target, ref), r)).2 = .ok ()) :
    ∃ ctx e, predicateContext t target p ref r.redeemer = .ok ctx ∧ checkProgram p = some e ∧
      ((plan e).run ctx [ctx.redeemerVal, ctx.targetDatumVal]).value = .done .accept := by
  simp only [runPredicate, known] at h
  split at h
  · simp at h
  · simp at h
  · rename_i ctx e hctx he
    split at h
    · simp at h
    · split at h
      · exact ⟨ctx, e, hctx, he, by assumption⟩
      · simp at h
      · simp at h

/-- **A settled escrow pays the right party exactly.** In any accepted transition, with whatever other
    inputs, outputs and programs, an input guarded by the escrow program was settled by a `Release`
    before its deadline, whose allocated outputs each pay the seller, or by a `Refund` from the
    deadline on or signed by the seller, whose allocated outputs each pay the buyer. There is at least
    one such output, and each holds exactly the escrowed asset.

    `known` says the ledger's program under the guard's reference is the escrow program: references
    are hashes of programs, so this is where collision resistance enters. -/
theorem escrow_settles {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) {i : Nat} {o : VersionedObject} (ho : a.authorized.loaded.inputs[i]? = some o)
    {ref : Digest32} (guard : o.ownership.program = some ref)
    (known : (knownTo s tx.body a.authorized.published).program ref = some escrow) :
    ∃ d redeemer, decodeLedgerCbor o.datum = .ok d ∧
      (∃ r ∈ tx.body.redeemersByTarget, r.target = .input i ∧ decodeLedgerCbor r.redeemer = .ok redeemer) ∧
      EscrowSettled c.effectiveTimeMs tx.body.requiredSigners d redeemer
        (SettledTo tx.body a.authorized.loaded.outputs i d) := by
  have st := accepted_stages h
  have targets := st.redeemersOk
  simp only [checkRedeemers, bind_ok, require_ok] at targets
  obtain ⟨_, _, targets⟩ := targets
  -- the predicate of input i, and the redeemer at its place
  have required : (PredicateTarget.input i, ref) ∈ requiredPredicates tx.body a.authorized.loaded.inputs
      (knownTo s tx.body a.authorized.published) := by
    simp only [requiredPredicates, List.mem_append, List.mem_filterMap]
    exact .inl (.inl ⟨(o, i), List.mk_mem_zipIdx_iff_getElem?.mpr ho, by simp [guard]⟩)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp required
  have at_ : (tx.body.redeemersByTarget.map (·.target))[j]? = some (.input i) := by
    rw [targets, List.getElem?_map, hj]; rfl
  rw [List.getElem?_map, Option.map_eq_some_iff] at at_
  obtain ⟨r, hr, target⟩ := at_
  have ran := (runPredicates_ok st.runOk).2 ((.input i, ref), r)
    (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hj, hr⟩))
  obtain ⟨ctx, e, hctx, he, run⟩ := runPredicate_ok known ran
  have view := predicateContext_ok hctx
  obtain ⟨raw, hraw, hd⟩ := view.datum
  have raw_ : raw = o.datum := by
    simp only [targetDatum, checkedView, ho, Except.ok.injEq] at hraw
    exact hraw.symm
  subst raw_
  obtain ⟨τ, res⟩ := program_res he run
  have settled := escrow_accepts view.target view.outputs res
  rw [view.now, view.signers] at settled
  refine ⟨ctx.targetDatumVal, ctx.redeemerVal, hd, ⟨r, List.mem_of_getElem? hr, target, view.redeemer⟩, ?_⟩
  have outs : ∀ role, ((∃ x ∈ a.authorized.loaded.outputs.zip tx.body.proposedOutputs, x.2.allocatedTo = some i) ∧
      ∀ x ∈ a.authorized.loaded.outputs.zip tx.body.proposedOutputs, x.2.allocatedTo = some i →
        PaidTo ctx.targetDatumVal role x.1) → SettledTo tx.body a.authorized.loaded.outputs i ctx.targetDatumVal role := by
    rintro role ⟨⟨x, hx, mine⟩, all⟩
    refine ⟨⟨x.1, List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simpa using mine⟩, rfl⟩⟩, fun o ho => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ho
    obtain ⟨hy, mine⟩ := List.mem_filter.mp hy
    exact all y hy (by simpa using mine)
  rcases settled with ⟨x, action, before, pays⟩ | ⟨x, action, due, pays⟩
  · exact .inl ⟨x, action, before, outs _ pays⟩
  · exact .inr ⟨x, action, due, outs _ pays⟩

end ChronologLedger

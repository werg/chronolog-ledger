import ChronologLedger.WeightedQuorum
import ChronologLedger.CrlEval

/-! # Evaluation cost and certified exports -/

namespace ChronologLedger

/-- Each combinator supplies its local inequality, including the sum of all iterations
    and the maximum over alternatives. The cost index is independent of runtime data. -/
theorem step_cost_sound (checked : CRL.Checked) (ctx : CRL.TransitionContext) (env : CRL.Env) :
    CRL.stepCostExpr ctx env checked ≤ CRL.staticMaxSteps checked :=
  ((CRL.plan checked).run ctx env).bounded

/-! ## Fork non-redemption -/

theorem bind_split {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases hm : m with
  | error e => rw [hm] at h; cases h
  | ok a => rw [hm] at h; exact ⟨a, rfl, h⟩

theorem ite_error_bind_ok {α β : Type} {c : Prop} [Decidable c] {e : String} {k : α → Result β}
    {r : Result β} {b : β} (h : (if c then (Except.error e >>= k) else r) = .ok b) : ¬c ∧ r = .ok b := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

theorem unless_ok {α β : Type} {c : Prop} [Decidable c] {e : String} {k : α → Result β}
    {r : Result β} {b : β} (h : (if c then r else (Except.error e >>= k)) = .ok b) : c ∧ r = .ok b := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact ⟨hc, h⟩
  · rw [ite_eq_right hc] at h; cases h

private theorem qc_log_of_beq {a b : QcContext} (h : (a == b) = true) : a.logId = b.logId := by
  cases a; cases b
  simp only [BEq.beq] at h
  unfold instBEqQcContext.beq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem verifySettlementQC_context (verify : VerifySignature) (s : Signable) (q : SettlementQC)
    (members : CommitteeConfig) (actual expected : QcContext)
    (h : verifySettlementQC verify s q members actual expected = .ok ()) :
    actual.logId = expected.logId := by
  unfold verifySettlementQC at h
  simp only [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
  obtain ⟨ok, _⟩ := unless_ok h
  simp only [Bool.and_eq_true] at ok
  exact qc_log_of_beq ok.1.1.1.1

set_option hygiene false in
local macro "export_tail" : tactic => `(tactic| (
  obtain ⟨_, h⟩ := ite_error_bind_ok h
  obtain ⟨_, h⟩ := ite_error_bind_ok h
  cases he : x.claimBundle.execution with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    dsimp only at h
    cases hk : x.claimBundle.coverage.kind with
    | finalCut contract ref through prev =>
      rw [hk] at h
      dsimp only at h
      cases hc : contract with
      | none => rw [hc] at h; cases h
      | some ch =>
        rw [hc] at h
        dsimp only at h
        obtain ⟨_, _, h⟩ := bind_split h
        obtain ⟨_, _, h⟩ := bind_split h
        obtain ⟨cond, h⟩ := unless_ok h
        obtain ⟨_, hqc, _⟩ := bind_split h
        have ctxLog := verifySettlementQC_context _ _ _ _ _ _ hqc
        simp only [Bool.and_eq_true, beq_iff_eq] at cond
        have source := cond.1.1.1.1.1.1.1.1.1.1.1.1
        have subject := cond.1.1.1.1.1.1.1.1.1.1.2
        exact ⟨source.symm.trans ctxLog, subject.trans ctxLog⟩
    | _ => rw [hk] at h; cases h))

set_option hygiene false in
local macro "export_audience" : tactic => `(tactic| (
  cases ha : x.core.targetAudience with
  | none => rw [ha] at h; dsimp only at h; export_tail
  | some au =>
    rw [ha] at h
    dsimp only at h
    obtain ⟨_, h⟩ := ite_error_bind_ok h
    export_tail))

/-- A redeemed certified export comes from the source log pinned by the policy, and its claim
    is about that log. The commit QC binds the coverage log to `p.source`, and the claim bundle
    check binds the export core and the claim subject to the coverage. -/
theorem export_source_pinned (p : ExportPolicy) (x : CertifiedExport) (a : Assurance)
    (h : verifyCertifiedExport p x = .ok a) :
    x.core.sourceLogId = p.source.logId ∧ x.claimBundle.subject.logId = p.source.logId := by
  unfold verifyCertifiedExport at h
  simp only [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
  obtain ⟨_, _, h⟩ := bind_split h
  obtain ⟨_, h⟩ := ite_error_bind_ok h
  cases hp : x.payload with
  | none => rw [hp] at h; dsimp only at h; export_audience
  | some pl =>
    rw [hp] at h
    dsimp only at h
    obtain ⟨_, _, h⟩ := bind_split h
    obtain ⟨_, h⟩ := ite_error_bind_ok h
    export_audience

/-- **Fork non-redemption.** A certified export whose source log is not the log pinned by the
    redemption policy (for example a fork, which has its own log id) is never redeemed,
    whatever admission policy the destination configured. -/
theorem fork_non_redemption (p : ExportPolicy) (x : CertifiedExport) (forkLogId : Digest32)
    (fork : x.core.sourceLogId = forkLogId) (different : forkLogId ≠ p.source.logId)
    (a : Assurance) : verifyCertifiedExport p x ≠ .ok a := fun h =>
  different (fork ▸ (export_source_pinned p x a h).1)

end ChronologLedger

import ChronologLedger.EscrowLedger
import ChronologLedger.WeightedQuorum

namespace ChronologLedger

/-- The accounting witness in an accepted result is built from the resolved live inputs,
    materialized outputs and authorized deltas, independently of the interpreter. -/
theorem conservation_holds (run : PredicateInterpreter) (c : BatchContext)
    (s next : LedgerState) (tx : TransitionIntent) (f : Flows) (fuel : Nat)
    (accepted : transition run c s tx = .accepted next f fuel) (r : ResourceId) :
    sumFor r f.consumed + sumFor r f.mints = sumFor r f.created + sumFor r f.burns ∧
    sumFor r f.consumed + sumFor r f.mints < 2^256 := by
  unfold transition at accepted
  split at accepted
  · contradiction
  · split at accepted
    · contradiction
    · split at accepted
      · contradiction
      · split at accepted
        · rename_i valid
          split at accepted
          · contradiction
          · split at accepted
            · contradiction
            · cases accepted
              exact conservedResource _ valid r
        · contradiction

/-- Stage 1 errors (including command deduplication) have precedence over tombstones. -/
theorem unique_consumption (run : PredicateInterpreter) (c : BatchContext) (s : LedgerState)
    (tx : TransitionIntent) (p : Prepared) (r : ObjectRef)
    (wellFormed : precheck c s tx = .ok p)
    (input : r ∈ tx.body.consumedInputs) (spent : r ∈ s.consumed.map Prod.fst) :
    transition run c s tx = .rejected s "object:already_consumed" 0 := by
  have found : alreadyConsumed s tx.body = true :=
    List.any_eq_true.mpr ⟨r, input, List.contains_iff_mem.mpr spent⟩
  simp [transition, wellFormed, found]

/-- Even a malformed retry cannot change the state. The earlier stage determines
    the error code when the retry also violates a structural constraint. -/
theorem consumed_retry_rollback (run : PredicateInterpreter) (c : BatchContext)
    (s : LedgerState) (tx : TransitionIntent) (r : ObjectRef)
    (input : r ∈ tx.body.consumedInputs) (spent : r ∈ s.consumed.map Prod.fst) :
    transition run c s tx = .rejected s
      (match precheck c s tx with
       | .error msg => msg
       | .ok _ => "object:already_consumed") 0 := by
  cases h : precheck c s tx with
  | error msg => simp [transition, h]
  | ok p => exact unique_consumption run c s tx p r h input spent

def Rejected {α : Type} : Result α → Prop
  | .error _ => True
  | .ok _ => False

private theorem escrow_rejects (b : IntentBody) (d : EscrowDatum) (now : Nat)
    (id : ObjectId) (a : EscrowRedeemer) (out : CRL.EvalResult)
    (h : Rejected (escrowAllocation b d now id a)) :
    Rejected (escrowDecision b d now id a out) := by
  cases out with
  | ok _ => exact True.intro
  | typeErr => exact True.intro
  | done o =>
    cases o with
    | accept => exact h
    | reject _ => exact True.intro

theorem escrow_no_double_satisfaction (b : IntentBody) (d : EscrowDatum) (now : Nat)
    (id : ObjectId) (both : Bool) (out : CRL.EvalResult) (many : 2 ≤ b.consumedInputs.length) :
    Rejected (escrowDecision b d now id (.release both) out) := by
  apply escrow_rejects
  have count : b.consumedInputs.length ≠ 1 := by omega
  simp only [escrowAllocation]
  split
  · exact True.intro
  · simp only [restrictedPayout, Or.inl count, ↓reduceIte]
    exact True.intro

theorem escrow_no_locked_payout (b : IntentBody) (d : EscrowDatum) (now : Nat)
    (id : ObjectId) (both : Bool) (out : CRL.EvalResult) (o : ProposedObject)
    (member : o ∈ b.proposedOutputs) (locked : o.ownership ≠ .ownedByPrincipal d.seller) :
    Rejected (escrowDecision b d now id (.release both) out) := by
  have wrong : b.proposedOutputs.map ProposedObject.ownership ≠ [.ownedByPrincipal d.seller] := by
    intro eq
    have mem := List.mem_map_of_mem (f := ProposedObject.ownership) member
    rw [eq, List.mem_singleton] at mem
    exact locked mem
  apply escrow_rejects
  simp only [escrowAllocation]
  split
  · exact True.intro
  · unfold restrictedPayout
    split
    · exact True.intro
    · exact True.intro

theorem escrow_deadline_boundary (b : IntentBody) (d : EscrowDatum) (now : Nat)
    (id : ObjectId) (both : Bool) (out : CRL.EvalResult) :
    (d.deadlineMs ≤ now → Rejected (escrowDecision b d now id (.release both) out)) ∧
    (now < d.deadlineMs → d.seller ∉ b.requiredSigners →
      Rejected (escrowDecision b d now id .refund out)) := by
  constructor
  · intro late
    apply escrow_rejects
    simp only [escrowAllocation, late, ↓reduceIte]
    exact True.intro
  · intro early unsigned
    apply escrow_rejects
    simp only [escrowAllocation]
    rw [ite_eq_left (And.intro early unsigned)]
    exact True.intro

/-- Each combinator supplies its local inequality, including the sum of all iterations
    and the maximum over alternatives. The cost index is independent of runtime data. -/
theorem step_cost_sound (checked : CRL.Checked) (ctx : CRL.TransitionContext) (env : CRL.Env) :
    CRL.stepCostExpr ctx env checked ≤ CRL.staticMaxSteps checked :=
  ((CRL.plan checked).run ctx env).bounded

/-! ## Domain non-interference -/

theorem transition_rejected_state (run : PredicateInterpreter) (c : BatchContext) (s st : LedgerState)
    (tx : TransitionIntent) (code : String) (n : Nat)
    (h : transition run c s tx = .rejected st code n) : st = s := by
  unfold transition at h
  repeat' (first | (cases h; rfl) | contradiction | split at h)

/-- **Domain non-interference.** Any transition for the batch's domain, accepted or
    rejected, leaves the live objects of every other domain unchanged and in order. The
    only assumption is the state invariant that each reference names at most one live
    object. -/
theorem transition_preserves_other_domains (run : PredicateInterpreter) (c : BatchContext)
    (s : LedgerState) (tx : TransitionIntent) (unique : UniqueRefs s.objects)
    (other : String) (distinct : other ≠ c.domainId) :
    (transition run c s tx).state.objects.filter (·.domainId == other) =
      s.objects.filter (·.domainId == other) := by
  cases h : transition run c s tx with
  | rejected st code n =>
    rw [transition_rejected_state run c s st tx code n h]
    rfl
  | accepted next fl fuel =>
    obtain ⟨p, t, hp, ht, _, _, effects, _, hcommit⟩ := accepted_parts run c s next tx fl fuel h
    obtain ⟨hbatch, hbody, hprep, look, sound, hmap⟩ :=
      load_frozen c s tx.body p t.frozen (prepare_loads c s tx p t ht)
    obtain ⟨mat, domain⟩ := precheck_outputs c s tx p hp
    obtain ⟨_, _, _, outDomain⟩ := materialize_outputs _ _ _ mat
    show next.objects.filter _ = _
    rw [commit_objects s t effects next hcommit, hprep, hbody, List.filter_append]
    have fresh : p.outputs.filter (·.domainId == other) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro o mem
      rw [outDomain o mem, domain]
      simpa using Ne.symm distinct
    rw [fresh, List.nil_append, List.filter_filter]
    apply List.filter_congr
    intro x mem
    by_cases hx : x.domainId = other
    · have kept : x.ref ∉ tx.body.consumedInputs := by
        intro spent
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp spent
        obtain ⟨o', _, hlook⟩ := mapM_ok_getElem? _ _ hmap i x.ref hi
        obtain ⟨mem', ref', dom'⟩ := sound _ _ hlook
        rw [unique_ref unique mem' mem ref', domain, hx] at dom'
        exact distinct dom'
      simp [hx, kept]
    · simp [hx]

/-! ## Fork non-redemption -/

theorem bind_ok {α β : Type} {m : Result α} {f : α → Result β} {b : β}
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
        obtain ⟨_, _, h⟩ := bind_ok h
        obtain ⟨_, _, h⟩ := bind_ok h
        obtain ⟨cond, h⟩ := unless_ok h
        obtain ⟨_, hqc, _⟩ := bind_ok h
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
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, h⟩ := ite_error_bind_ok h
  cases hp : x.payload with
  | none => rw [hp] at h; dsimp only at h; export_audience
  | some pl =>
    rw [hp] at h
    dsimp only at h
    obtain ⟨_, _, h⟩ := bind_ok h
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

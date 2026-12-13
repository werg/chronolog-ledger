import ChronologLedger.EscrowV1
import ChronologLedger.SettlementQc

namespace ChronologLedger

private theorem sumFor_absent (r : ResourceId) (es : List ResourceEntry)
    (h : r ∉ es.map ResourceEntry.resourceId) : sumFor r es = 0 := by
  induction es with
  | nil => exact rfl
  | cons e es ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [sumFor, Ne.symm h.1, ↓reduceIte, ih h.2, Nat.zero_add]

theorem conservedResource (f : Flows) (ok : universalConservation f = true) (r : ResourceId) :
    f.left r = f.right r ∧ f.left r < 2^256 := by
  by_cases hr : r ∈ f.ids
  · exact of_decide_eq_true (List.all_eq_true.mp ok r hr)
  · simp only [Flows.ids, List.map_append, List.mem_append, not_or] at hr
    rw [Flows.left, Flows.right, sumFor_absent r _ hr.1.1.1, sumFor_absent r _ hr.1.1.2,
        sumFor_absent r _ hr.1.2, sumFor_absent r _ hr.2]
    decide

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

theorem collab_edit_noninterference (ds : Domains) (collab escrow : String)
    (distinct : escrow ≠ collab) (edit : DomainHeader → DomainHeader) :
    domainStateRoot (editDomain ds collab edit escrow) = domainStateRoot (ds escrow) := by
  simp only [editDomain, distinct, ↓reduceIte]

theorem fork_non_redemption (p : AcceptancePolicy) (claim : ClosedVerifiedClaim)
    (ctx : ClosedPolicyContext) (forkLogId originLogId : Digest32)
    (fork : claim.bundle.subject.logId = forkLogId) (pinned : ctx.expectedLogId = originLogId)
    (different : forkLogId ≠ originLogId) :
    evaluateClosedAdmissionPolicy p claim ctx = .rejected "UNRECOGNIZED_LOG_ID" := by
  have mismatch : claim.bundle.subject.logId ≠ ctx.expectedLogId := by
    rw [fork, pinned]
    exact different
  unfold evaluateClosedAdmissionPolicy
  simp [mismatch]

theorem weighted_quorum_4111 :
    weightedQuorum [4,1,1,1] [0x0e] = false ∧
    weightedQuorum [4,1,1,1] [0x01] = false ∧
    weightedQuorum [4,1,1,1] [0x03] = true ∧
    weightedQuorum [4,1,1,1] [0x13] = false := by
  decide

end ChronologLedger

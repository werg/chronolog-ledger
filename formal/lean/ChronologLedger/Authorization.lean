import ChronologLedger.GrantHistory
import ChronologLedger.Settlement

/-!
# Who authorizes an accepted transition

Every required signer signed it, and everything it takes from a principal, an input they own or a
withdrawal from an account of theirs, was given up by that principal: by signing, or through a
`SpendCap` they granted, charged once for exactly what was taken. An object has
accounts too; its predicate gives them up. So a balance falls only by its owner's leave, and a capability's limits bound what is withdrawn under it.
-/

namespace ChronologLedger

/-- A signature the transition's context accepts, by a key whose hash is the principal. -/
def Signed (c : BatchContext) (message : Digest32) (p : PrincipalId) (sig : ByteArray) : Prop :=
  ∃ key, c.keys.lookup p = some key ∧ principalId key = p ∧ p ∉ c.revokedPrincipals ∧ c.verify key message sig = true

/-- **Every required signer signed this transition**, for this ledger, under a key not revoked. -/
theorem signers_signed {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) :
    ∀ p ∈ tx.body.requiredSigners, ∃ sig ∈ tx.signatures, Signed c (sigPayload s.logId s.domainId a.prepared.id) p sig := by
  have st := accepted_stages h
  obtain ⟨home, formed, _, _⟩ := syntax_ok st.syntaxOk
  have auth := st.authenticOk
  simp only [authenticate, bind_ok, each_ok] at auth
  obtain ⟨_, _, _, all, _⟩ := auth
  intro p hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have lt : i < tx.signatures.length := formed.2.2.2.1 ▸ (List.getElem?_eq_some_iff.mp hi).1
  have one := all (p, tx.signatures[i]) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hi, List.getElem?_eq_getElem lt⟩))
  refine ⟨tx.signatures[i], List.getElem_mem lt, ?_⟩
  simp only [checkSignature] at one
  split at one
  · simp at one
  · rename_i key found
    simp only [bind_ok, require_ok] at one
    obtain ⟨_, ⟨_, own⟩, _, live, _, verified⟩ := one
    exact ⟨key, found, own, live, by rw [← home.1, ← home.2]; exact verified⟩

/-- **Every statement a transition relies on was signed by all its signers**, for this ledger. -/
theorem statements_signed {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : transition c s tx = .accepted a) :
    ∀ x ∈ a.statements, statementDigest x.2 = .ok x.1 ∧ x.2.logId = tx.body.logId ∧ x.2.domainId = tx.body.domainId ∧
      ∀ p ∈ x.2.signers, ∃ sig, Signed c x.1 p sig := by
  have auth := (accepted_stages h).authenticOk
  simp only [authenticate, bind_ok, each_ok] at auth
  obtain ⟨_, _, _, _, _, _, all⟩ := auth
  intro x hx
  obtain ⟨⟨digest, st⟩, _, one⟩ := collect_mem all hx
  simp only [checkStatement, bind_ok, recode_ok, require_ok, each_ok, Except.ok.injEq] at one
  obtain ⟨d, hd, _, named, _, home, _, _, _, shape, _, signed, rfl⟩ := one
  refine ⟨named ▸ hd, home.1, home.2, fun p hp => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have lt : i < st.signatures.length := shape.2.2.2.1 ▸ (List.getElem?_eq_some_iff.mp hi).1
  have one := signed (p, st.signatures[i]) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hi, List.getElem?_eq_getElem lt⟩))
  refine ⟨st.signatures[i], ?_⟩
  simp only [checkSignature] at one
  split at one
  · simp at one
  · rename_i key found
    simp only [bind_ok, require_ok] at one
    obtain ⟨_, ⟨_, own⟩, _, live, _, verified⟩ := one
    exact ⟨key, found, own, live, verified⟩

def NamedUse.source : NamedUse → Option Source
  | .spend i r => some (.input i r)
  | .withdraw i => some (.account i)
  | .act .. => none

/-- A `SpendCap` that lets go of `amount` of resource `r` at `source`, used in this transition: granted
    by its owner, over that resource, held and usable, paying only where it may, and charged for all of
    it, once. -/
def Spent (b : IntentBody) (timeMs : Nat) (live : Grants) (l : Loaded) (uses : List Use) (source : Source) (owner : PrincipalId)
    (r : ResourceId) (amount : Nat) : Prop :=
  ∃ u ∈ b.capabilityUses, u.use.source = some source ∧ ∃ h ids to, findCap l u.capRef = .ok h ∧ h.cap.spec = .spend owner ids to ∧
    r ∈ ids ∧ requireUsable b timeMs live h = .ok () ∧
    (∀ rs ∈ to, (∀ d ∈ b.resourceDeltas, d.entry.resourceId ≠ r) ∧
      ∀ o ∈ b.proposedOutputs, (∀ e ∈ o.resources, e.resourceId ≠ r) ∨ ownedWithin owner rs o) ∧
    uses.filter (·.purpose = .spend source) = [⟨.spend source, h.object.ref.objectId, h.cap.lineage, amount⟩]

private theorem exercise_adds {b : IntentBody} {timeMs : Nat} {g : Grants} {uses next : List Use} {h : Held} {p : Purpose} {n : Nat}
    (e : exercise b timeMs g uses h p n = .ok next) :
    requireUsable b timeMs g h = .ok () ∧ next = uses ++ [⟨p, h.object.ref.objectId, h.cap.lineage, n⟩] := by
  simp only [exercise, bind_ok, Except.ok.injEq] at e
  obtain ⟨_, usable, _, _, _, _, rfl⟩ := e
  exact ⟨usable, rfl⟩

private theorem other_purpose {uses next : List Use} {u : Use} {p : Purpose} (e : next = uses ++ [u]) (ne : u.purpose ≠ p) :
    next.filter (·.purpose = p) = uses.filter (·.purpose = p) := by
  rw [e, List.filter_append, List.filter_cons_of_neg (by simpa using ne)]
  simp

private theorem useSpend_ok {b : IntentBody} {timeMs : Nat} {g : Grants} {l : Loaded} {s t : AuthState} {h : Held} {source : Source}
    (e : useSpend b timeMs g l s h source = .ok t) :
    t.needed = s.needed.filter (·.source ≠ source) ∧
    ∃ need grantor r ids to, need ∈ s.needed ∧ need.source = source ∧ source.owned b l = some (.ownedByPrincipal grantor, r) ∧
      h.cap.spec = .spend grantor ids to ∧ r ∈ ids ∧ requireUsable b timeMs g h = .ok () ∧
      (∀ rs ∈ to, (∀ d ∈ b.resourceDeltas, d.entry.resourceId ≠ r) ∧
        ∀ o ∈ b.proposedOutputs, (∀ e ∈ o.resources, e.resourceId ≠ r) ∨ ownedWithin grantor rs o) ∧
      t.uses = s.uses ++ [⟨.spend source, h.object.ref.objectId, h.cap.lineage, need.amount⟩] := by
  unfold useSpend at e
  split at e
  · rename_i need owner r grantor ids to found owned spec
    simp only [bind_ok, require_ok, Except.ok.injEq] at e
    obtain ⟨_, ⟨rfl, covered⟩, _, pays, uses, used, rfl⟩ := e
    obtain ⟨usable, added⟩ := exercise_adds used
    exact ⟨rfl, need, grantor, r, ids, to, List.mem_of_find?_eq_some found, by simpa using List.find?_some found, owned, spec, covered,
      usable, pays, added⟩
  · simp at e
  · simp at e

private theorem useAct_ok {b : IntentBody} {timeMs : Nat} {g : Grants} {l : Loaded} {s t : AuthState} {h : Held} {target : PredicateTarget}
    {amount : U256} (e : useAct b timeMs g l s h target amount = .ok t) :
    t.needed = s.needed ∧ t.uses = s.uses ++ [⟨.act target, h.object.ref.objectId, h.cap.lineage, amount.val⟩] := by
  simp only [useAct, bind_ok] at e
  obtain ⟨_, _, e⟩ := e
  split at e
  · simp only [bind_ok, Except.ok.injEq] at e
    obtain ⟨_, _, _, used, rfl⟩ := e
    exact ⟨rfl, (exercise_adds used).2⟩
  · simp at e

private theorem delta_ok {b : IntentBody} {timeMs : Nat} {defs : ResourceId → Option ResourceDescriptor} {g : Grants} {l : Loaded}
    {uses next : List Use} {d : ResourceDelta} {source : Source} (e : authorizeDelta b timeMs defs g l uses d = .ok next) :
    next.filter (·.purpose = .spend source) = uses.filter (·.purpose = .spend source) := by
  unfold authorizeDelta at e
  split at e
  · simp only [bind_ok, Except.ok.injEq] at e
    obtain ⟨_, _, rfl⟩ := e
    rfl
  · simp only [bind_ok] at e
    obtain ⟨h, _, _, _, e⟩ := e
    exact other_purpose (exercise_adds e).2 (by simp)

/-- A need for `amount` at `source` is open and nothing was used for it, or it is closed by one use. -/
private def Settling (b : IntentBody) (timeMs : Nat) (live : Grants) (l : Loaded) (source : Source) (owner : PrincipalId)
    (r : ResourceId) (amount : Nat) (s : AuthState) : Prop :=
  ((∃ n ∈ s.needed, n.source = source) ∧ (∀ n ∈ s.needed, n.source = source → n.amount = amount) ∧
    s.uses.filter (·.purpose = .spend source) = []) ∨
  ((∀ n ∈ s.needed, n.source ≠ source) ∧ Spent b timeMs live l s.uses source owner r amount)

private theorem settling_spend {b : IntentBody} {timeMs : Nat} {live : Grants} {l : Loaded} {source at_ : Source} {owner : PrincipalId}
    {r : ResourceId} {amount : Nat} {s t : AuthState} {u : CapabilityUse} {h : Held} (hu : u ∈ b.capabilityUses)
    (found : findCap l u.capRef = .ok h) (use : u.use.source = some at_) (owned : source.owned b l = some (.ownedByPrincipal owner, r))
    (step : useSpend b timeMs live l s h at_ = .ok t) (now : Settling b timeMs live l source owner r amount s) :
    Settling b timeMs live l source owner r amount t := by
  obtain ⟨left, need, grantor, r', ids, to, mem, named, owned', spec, covered, usable, pays, added⟩ := useSpend_ok step
  by_cases same : at_ = source
  · subst same
    rw [owned] at owned'
    cases owned'
    rcases now with ⟨_, amounts, unused⟩ | ⟨closed, _⟩
    · refine .inr ⟨fun n hn => ?_, u, hu, use, h, ids, to, found, spec, covered, usable, pays, ?_⟩
      · rw [left, List.mem_filter] at hn
        simpa using hn.2
      · rw [added, List.filter_append, unused, amounts need mem named]
        simp
    · exact absurd named (closed need mem)
  · have uses := other_purpose (p := .spend source) added (by simpa using same)
    rcases now with ⟨⟨n, hn, e⟩, amounts, unused⟩ | ⟨closed, spent⟩
    · refine .inl ⟨⟨n, ?_, e⟩, fun n hn => amounts n ?_, uses.trans unused⟩
      · rw [left, List.mem_filter]
        exact ⟨hn, by simpa [e] using Ne.symm same⟩
      · rw [left, List.mem_filter] at hn; exact hn.1
    · refine .inr ⟨fun n hn => closed n ?_, ?_⟩
      · rw [left, List.mem_filter] at hn; exact hn.1
      · simpa only [Spent, uses] using spent

/-- What an accepted stage 3 says of one need: a single use of a `SpendCap` closes it. -/
private theorem need_closed {b : IntentBody} {timeMs : Nat} {g live : Grants} {l : Loaded} {a : Authority} {source : Source}
    {owner : PrincipalId} {r : ResourceId} {amount : Nat} {defs : ResourceId → Option ResourceDescriptor} (ok : authorize b timeMs defs g l = .ok a)
    (revoked : steps (revoke (speaks b.requiredSigners l)) g b.revocations = .ok live)
    (owned : source.owned b l = some (.ownedByPrincipal owner, r))
    (need : ∀ needed, collect (needsOf b) l.inputs.zipIdx = .ok needed →
      (∃ n ∈ needed.flatten ++ withdrawalNeeds b l, n.source = source) ∧
      ∀ n ∈ needed.flatten ++ withdrawalNeeds b l, n.source = source → n.amount = amount) :
    Spent b timeMs live l a.uses source owner r amount := by
  simp only [authorize, bind_ok, require_ok, Except.ok.injEq] at ok
  obtain ⟨live', hl, needed, hn, z, hz, _, done, uses, hu, _, _, rfl⟩ := ok
  rw [revoked] at hl
  cases hl
  have start : Settling b timeMs live l source owner r amount ⟨needed.flatten ++ withdrawalNeeds b l, [], []⟩ :=
    .inl ⟨(need needed hn).1, (need needed hn).2, rfl⟩
  have last := steps_invariant (Settling b timeMs live l source owner r amount) (fun s u t hu now step => by
    simp only [useCapability, bind_ok] at step
    obtain ⟨h, found, step⟩ := step
    split at step
    · rename_i use; exact settling_spend hu found (by rw [use]; rfl) owned step now
    · rename_i use; exact settling_spend hu found (by rw [use]; rfl) owned step now
    · obtain ⟨left, added⟩ := useAct_ok step
      have uses := other_purpose (p := .spend source) added (by simp)
      simpa only [Settling, Spent, left, uses] using now) start hz
  rcases last with ⟨⟨n, hn, _⟩, _⟩ | ⟨_, spent⟩
  · rw [List.isEmpty_iff.mp done] at hn; cases hn
  · have rest := steps_rel (fun x y : List Use => y.filter (·.purpose = .spend source) = x.filter (·.purpose = .spend source))
      (fun _ => rfl) (fun h k => k.trans h) (fun _ _ _ _ e => delta_ok e) hu
    simpa only [Spent, rest] using spent

/-- What nothing needs is not used: a use of a `SpendCap` for it is refused. -/
private theorem unneeded_unused {b : IntentBody} {timeMs : Nat} {defs : ResourceId → Option ResourceDescriptor} {g : Grants} {l : Loaded} {a : Authority} {source : Source}
    (ok : authorize b timeMs defs g l = .ok a)
    (free : ∀ needed, collect (needsOf b) l.inputs.zipIdx = .ok needed →
      ∀ n ∈ needed.flatten ++ withdrawalNeeds b l, n.source ≠ source) :
    a.uses.filter (·.purpose = .spend source) = [] := by
  simp only [authorize, bind_ok, require_ok, Except.ok.injEq] at ok
  obtain ⟨live, _, needed, hn, z, hz, _, _, uses, hu, _, _, rfl⟩ := ok
  have last := steps_invariant (fun s : AuthState => (∀ n ∈ s.needed, n.source ≠ source) ∧ s.uses.filter (·.purpose = .spend source) = [])
    (fun s u t _ now step => by
      have spend : ∀ {h : Held} {at_ : Source}, useSpend b timeMs live l s h at_ = .ok t →
          (∀ n ∈ t.needed, n.source ≠ source) ∧ t.uses.filter (·.purpose = .spend source) = [] := by
        intro h at_ step
        obtain ⟨left, need, _, _, _, _, mem, named, _, _, _, _, _, added⟩ := useSpend_ok step
        have other : at_ ≠ source := named ▸ now.1 need mem
        refine ⟨fun n hn => ?_, (other_purpose (p := .spend source) added (by simpa using other)).trans now.2⟩
        rw [left, List.mem_filter] at hn
        exact now.1 n hn.1
      simp only [useCapability, bind_ok] at step
      obtain ⟨h, _, step⟩ := step
      split at step
      · exact spend step
      · exact spend step
      · obtain ⟨left, added⟩ := useAct_ok step
        exact ⟨left ▸ now.1, (other_purpose (p := .spend source) added (by simp)).trans now.2⟩) ⟨free needed hn, rfl⟩ hz
  exact (steps_rel (fun x y : List Use => y.filter (·.purpose = .spend source) = x.filter (·.purpose = .spend source))
    (fun _ => rfl) (fun h k => k.trans h) (fun _ _ _ _ e => delta_ok e) hu).trans last.2

private theorem withdrawal_need {b : IntentBody} {l : Loaded} {n : Need} (h : n ∈ withdrawalNeeds b l) :
    ∃ i w, b.withdrawals[i]? = some w ∧ n = ⟨.account i, w.amount.val⟩ := by
  simp only [withdrawalNeeds, List.mem_flatMap] at h
  obtain ⟨⟨w, i⟩, mem, h⟩ := h
  dsimp only at h
  split at h
  · cases h
  · exact ⟨i, w, List.mk_mem_zipIdx_iff_getElem?.mp mem, by simpa using h⟩

private theorem input_need {b : IntentBody} {l : Loaded} {needed : List (List Need)} (hn : collect (needsOf b) l.inputs.zipIdx = .ok needed)
    {n : Need} (h : n ∈ needed.flatten) :
    ∃ i o e, l.inputs[i]? = some o ∧ e ∈ o.resources ∧ n = ⟨.input i e.resourceId, e.quantity⟩ := by
  obtain ⟨ns, hns, h⟩ := List.mem_flatten.mp h
  obtain ⟨⟨o, i⟩, mem, own⟩ := collect_mem hn hns
  unfold needsOf at own
  split at own
  · split at own
    · simp only [Except.ok.injEq] at own; subst own; cases h
    · simp only [bind_ok, Except.ok.injEq] at own
      obtain ⟨_, _, rfl⟩ := own
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact ⟨i, o, e, List.mk_mem_zipIdx_iff_getElem?.mp mem, he, rfl⟩
  · simp only [Except.ok.injEq] at own; subst own; cases h

/-- **An owned input is spent only by its owner's leave.** In any accepted transition, the owner of
    each input a principal owns is a required signer, or the input carries no capability and every
    resource it holds was let go through a `SpendCap` of that owner, charged once for all of it, change
    included. `live` is the grant table with this transition's revocations made. -/
theorem owners_authorize {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (good : Good s)
    (h : transition c s tx = .accepted a) :
    ∃ live, steps (revoke (speaks tx.body.requiredSigners a.authorized.loaded)) s.grants tx.body.revocations = .ok live ∧
      ∀ i o p, a.authorized.loaded.inputs[i]? = some o → o.ownership = .ownedByPrincipal p →
        p ∈ tx.body.requiredSigners ∨ (o.capability = none ∧ o.resources ≠ [] ∧ ∀ e ∈ o.resources,
          Spent tx.body c.effectiveTimeMs live a.authorized.loaded a.authorized.authority.uses (.input i e.resourceId) p
            e.resourceId e.quantity) := by
  have st := accepted_stages h
  have ok := read_authority st.readOk
  obtain ⟨live, hl, _, _⟩ := authorize_ok ok
  refine ⟨live, hl, fun i o p ho owner => ?_⟩
  by_cases signs : p ∈ tx.body.requiredSigners
  · exact .inl signs
  have one : ∀ needed, collect (needsOf tx.body) a.authorized.loaded.inputs.zipIdx = .ok needed → (o.resources ≠ [] ∧ o.capability = none) ∧
      ∀ e ∈ o.resources, (⟨.input i e.resourceId, e.quantity⟩ : Need) ∈ needed.flatten := by
    intro needed hn
    obtain ⟨mine, hm, own⟩ := collect_get hn (List.getElem?_eq_some_iff.mpr ⟨by simpa using (List.getElem?_eq_some_iff.mp ho).1,
      by simp [(List.getElem?_eq_some_iff.mp ho).2]⟩ : a.authorized.loaded.inputs.zipIdx[i]? = some (o, i))
    simp only [needsOf, owner, signs, ↓reduceIte, bind_ok, require_ok, Except.ok.injEq] at own
    obtain ⟨_, shape, rfl⟩ := own
    exact ⟨shape, fun e he => List.mem_flatten.mpr ⟨_, List.mem_of_getElem? hm, List.mem_map.mpr ⟨e, he, rfl⟩⟩⟩
  have shape : o.resources ≠ [] ∧ o.capability = none := by
    have ok := ok
    simp only [authorize, bind_ok] at ok
    obtain ⟨_, _, needed, hn, _⟩ := ok
    exact (one needed hn).1
  refine .inr ⟨shape.2, shape.1, fun e he => need_closed ok hl (by simp [Source.owned, ho, owner]) fun needed hn =>
    ⟨⟨_, List.mem_append_left _ ((one needed hn).2 e he), rfl⟩, fun n mem same => ?_⟩⟩
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨j, o', e', ho', he', rfl⟩ := input_need hn mem
    simp only [Source.input.injEq] at same
    obtain ⟨rfl, same⟩ := same
    rw [ho] at ho'
    cases ho'
    -- the object names a resource once
    obtain ⟨_, _, read⟩ := collect_mem (read_ok st.readOk).inputs (List.mem_of_getElem? ho)
    have nodup := good.entries o (input_mem read).1
    obtain ⟨x, hx⟩ := List.mem_iff_getElem?.mp he
    obtain ⟨y, hy⟩ := List.mem_iff_getElem?.mp he'
    have : x = y := (List.Nodup.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.mp hx).1) nodup).mp (by simp [hx, hy, same])
    subst this
    rw [hx] at hy
    cases hy
    rfl
  · obtain ⟨_, _, _, rfl⟩ := withdrawal_need mem
    cases same

/-- `p` names the accounts of a guarded object this transition reads or consumes, and that object's
    predicate accepted what is done at `target` in its name. -/
def ObjectJudges (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) (a : Accepted) (target : PredicateTarget) (p : PrincipalId) : Prop :=
  ∃ o ∈ a.authorized.loaded.inputs ++ a.authorized.loaded.refs, objectPrincipal o.ref.objectId = p ∧
    ∃ ref, o.ownership.program = some ref ∧ Judged c s tx a target ref

/-- The account withdrawal `i` takes from belongs to a guarded object this transition reads or consumes,
    and that object's predicate accepted this very withdrawal. -/
def ObjectAccepts (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) (a : Accepted) (i : Nat) (p : PrincipalId) : Prop :=
  ObjectJudges c s tx a (.withdrawal i) p

private theorem owning_accepts {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) {i : Nat} {w : Withdrawal} (hw : tx.body.withdrawals[i]? = some w)
    (owns : (owningObject a.authorized.loaded w.principalId).isSome = true) : ObjectAccepts c s tx a i w.principalId := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp owns
  have this := List.find?_some ho
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨ref, guard⟩ := Option.isSome_iff_exists.mp this.1
  refine ⟨o, List.mem_of_find?_eq_some ho, this.2, ref, guard, required_judged h ?_⟩
  simp only [requiredPredicates, otherPredicates, List.mem_append, List.mem_filterMap]
  exact .inr (.inr (.inr (.inl ⟨(w, i), List.mk_mem_zipIdx_iff_getElem?.mpr hw, by simp [ho, guard]⟩)))

private theorem accepts_owning {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} {i : Nat} {p : PrincipalId}
    (h : ObjectAccepts c s tx a i p) : (owningObject a.authorized.loaded p).isSome = true := by
  obtain ⟨o, mem, own, ref, guard, _⟩ := h
  exact List.find?_isSome.mpr ⟨o, mem, by simp [guard, own]⟩

/-- **An account is drawn on only by its owner's leave.** In any accepted transition, the owner of each
    account withdrawn from is a required signer, or is a guarded object the transition reads or consumes,
    whose predicate accepted that withdrawal, or a `SpendCap` of that owner, over that resource, was used for the withdrawal
    and charged once, for exactly the amount withdrawn. -/
theorem withdrawals_authorize {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) :
    ∃ live, steps (revoke (speaks tx.body.requiredSigners a.authorized.loaded)) s.grants tx.body.revocations = .ok live ∧
      ∀ i w, tx.body.withdrawals[i]? = some w → w.principalId ∈ tx.body.requiredSigners ∨ ObjectAccepts c s tx a i w.principalId ∨
        Spent tx.body c.effectiveTimeMs live a.authorized.loaded a.authorized.authority.uses (.account i) w.principalId
          w.resourceId w.amount.val := by
  have ok := read_authority (accepted_stages h).readOk
  obtain ⟨live, hl, _, _⟩ := authorize_ok ok
  refine ⟨live, hl, fun i w hw => ?_⟩
  by_cases signs : w.principalId ∈ tx.body.requiredSigners
  · exact .inl signs
  by_cases owns : (owningObject a.authorized.loaded w.principalId).isSome = true
  · exact .inr (.inl (owning_accepts h hw owns))
  refine .inr (.inr <| need_closed ok hl (by simp [Source.owned, hw]) fun needed hn => ⟨⟨⟨.account i, w.amount.val⟩, ?_, rfl⟩, fun n mem same => ?_⟩)
  · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(w, i), List.mk_mem_zipIdx_iff_getElem?.mpr hw, ?_⟩)
    simp [signs, owns]
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨_, _, _, _, _, rfl⟩ := input_need hn mem
      cases same
    · obtain ⟨j, w', hw', rfl⟩ := withdrawal_need mem
      simp only [Source.account.injEq] at same
      subst same
      rw [hw] at hw'
      cases hw'
      rfl

/-- **Nobody's capability pays for what an object gives up**: a withdrawal from the account of a guarded
    object the transition reads or consumes is charged to no `SpendCap`. -/
theorem object_draw_uncharged {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) {i : Nat} {w : Withdrawal} (hw : tx.body.withdrawals[i]? = some w)
    (owns : (owningObject a.authorized.loaded w.principalId).isSome = true) :
    a.authorized.authority.uses.filter (·.purpose = .spend (.account i)) = [] := by
  refine unneeded_unused (read_authority (accepted_stages h).readOk) fun needed hn n mem same => ?_
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨_, _, _, _, _, rfl⟩ := input_need hn mem
    cases same
  · simp only [withdrawalNeeds, List.mem_flatMap] at mem
    obtain ⟨⟨w', j⟩, at_, mem⟩ := mem
    dsimp only at mem
    split at mem
    · cases mem
    · rename_i needs
      simp only [List.mem_singleton] at mem
      subst mem
      simp only [Source.account.injEq] at same
      subst same
      rw [List.mk_mem_zipIdx_iff_getElem?, hw] at at_
      cases at_
      exact needs (.inr owns)

/-! ## Grants and revocations -/

private theorem owning_ok {l : Loaded} {p : PrincipalId} {o : VersionedObject} (h : owningObject l p = some o) :
    o ∈ l.inputs ++ l.refs ∧ objectPrincipal o.ref.objectId = p ∧ ∃ ref, o.ownership.program = some ref := by
  have this := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨List.mem_of_find?_eq_some h, this.2, Option.isSome_iff_exists.mp this.1⟩

/-- `p` gave leave for what is done at `target`: by signing, or, being a guarded object, by its predicate. -/
def Leave (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) (a : Accepted) (target : PredicateTarget) (p : PrincipalId) : Prop :=
  (∃ sig ∈ tx.signatures, Signed c (sigPayload s.logId s.domainId a.prepared.id) p sig) ∨ ObjectJudges c s tx a target p

/-- **Nobody grants in another's name.** A new root allowance or power to act, on output `i` of an
    accepted transition, was signed for by its grantor or, when the grantor is a guarded object, accepted
    by that object's predicate, asked about this very output. Reading or consuming the object is not enough. -/
theorem grants_by_leave {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (rooted : Rooted s)
    (h : transition c s tx = .accepted a) {i : Nat} {o : ProposedObject} (ho : tx.body.proposedOutputs[i]? = some o)
    (fresh : o.identity = .fresh) {cap : Capability} (hc : o.capability = some cap) (root : cap.lineage = [])
    {p : PrincipalId} (grantor : cap.spec.grantor = some p) : Leave c s tx a (.grant i) p := by
  rcases delegation_narrows rooted h (List.mem_of_getElem? ho) fresh hc with ⟨_, q, who, leave⟩ | ⟨_, parent, _, d⟩
  · have same : q = p := by
      cases spec : cap.spec <;> simp_all [CapabilitySpec.grantor, rootRevoker]
    subst same
    rcases leave with signed | granted
    · exact .inl (signers_signed h _ signed)
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp granted
      have own : owningObject a.authorized.loaded q = some x := by
        simpa [grantingObject, hc, fresh, root, grantor] using hx
      obtain ⟨mem, is, ref, guard⟩ := owning_ok own
      refine .inr ⟨x, mem, is, ref, guard, required_judged h ?_⟩
      simp only [requiredPredicates, otherPredicates, List.mem_append, List.mem_filterMap]
      exact .inr (.inr (.inr (.inr (.inl ⟨(o, i), List.mk_mem_zipIdx_iff_getElem?.mpr ho, by simp [hx, guard]⟩))))
  · rw [d.lineage] at root
    simp at root

private theorem refs_live {c : BatchContext} {s : LedgerState} {b : IntentBody} {made : List VersionedObject} {a : Authorized}
    (h : readStage c s b made = .ok a) : ∀ o ∈ a.loaded.refs, o ∈ s.objects := by
  simp only [readStage, bind_ok] at h
  obtain ⟨_, _, refs, hr, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
  simp only [Except.ok.injEq] at h
  subst h
  refine steps_invariant (fun x : References => ∀ o ∈ x.objects, o ∈ s.objects) (fun x r y _ now e => ?_) (by simp) hr
  unfold readReference at e
  split at e
  · simp only [Except.ok.injEq] at e; subst e; exact now
  · simp only [bind_ok, Except.ok.injEq] at e
    obtain ⟨_, _, o, ho, rfl⟩ := e
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact now z hz
    · rw [List.mem_singleton.mp hz]; exact (live_mem ho).1
  · split at e
    · cases e
    · simp only [bind_ok, Except.ok.injEq] at e
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := e
      exact now

theorem CapabilitySpec.Narrows.refl (c : CapabilitySpec) : c.Narrows c := by
  cases c <;> simp only [CapabilitySpec.Narrows, true_and]
  · exact fun _ h => h
  · exact fun _ h => h
  · exact ⟨fun _ h => h, fun x h => ⟨x, h, fun _ h => h⟩⟩
  · exact ⟨fun _ h => h, fun _ h => h⟩
theorem CapabilitySpec.Narrows.trans {a b c : CapabilitySpec} (h : a.Narrows b) (k : b.Narrows c) : a.Narrows c := by
  cases a <;> cases b <;> simp only [CapabilitySpec.Narrows] at h <;> cases c <;> simp only [CapabilitySpec.Narrows] at k ⊢
  · exact fun r m => k r (h r m)
  · exact fun r m => k r (h r m)
  · refine ⟨fun r m => k.1 r (h.1 r m), h.2.1.trans k.2.1, fun x hx => ?_⟩
    obtain ⟨y, hy, le⟩ := k.2.2 x hx
    obtain ⟨z, hz, le'⟩ := h.2.2 y hy
    exact ⟨z, hz, fun r m => le r (le' r m)⟩
  · exact ⟨h.1.trans k.1, h.2.1.trans k.2.1, fun x hx => h.2.2.1 x (k.2.2.1 x hx), fun x hx => h.2.2.2 x (k.2.2.2 x hx)⟩
theorem CapabilitySpec.Narrows.grantor {a b : CapabilitySpec} (h : a.Narrows b) : a.grantor = b.grantor := by
  cases a <;> cases b <;> simp_all [CapabilitySpec.Narrows, CapabilitySpec.grantor]

/-- A step of the run granted `top` as a new root, with `p`'s leave. -/
def GrantedIn (txs : List Step) (top : Capability) (p : PrincipalId) : Prop :=
  ∃ x ∈ txs, ∃ before, transition x.context before x.tx = .accepted x.did ∧ ∃ i o, x.tx.body.proposedOutputs[i]? = some o ∧
    o.capability = some top ∧ top.lineage = [] ∧ Leave x.context before x.tx x.did (.grant i) p

private theorem capability_from {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (rooted : Rooted s)
    (h : transition c s tx = .accepted a) {o : VersionedObject} (ho : o ∈ a.next.objects) {cap : Capability}
    (hc : o.capability = some cap) {p : PrincipalId} (grantor : cap.spec.grantor = some p) :
    ∃ top, cap.spec.Narrows top.spec ∧ ((∃ x ∈ s.objects, x.capability = some top) ∨ GrantedIn [⟨c, tx, a⟩] top p) := by
  have st := accepted_stages h
  rw [st.nextIs] at ho
  rcases List.mem_append.mp ho with new | old
  · obtain ⟨_, _, made, _⟩ := syntax_ok st.syntaxOk
    have reads := read_ok st.readOk
    have live : ∀ x, x ∈ a.authorized.loaded.inputs ∨ x ∈ a.authorized.loaded.refs → x ∈ s.objects := by
      rintro x (hx | hx)
      · obtain ⟨_, _, e⟩ := collect_mem reads.inputs hx
        exact (input_mem e).1
      · exact refs_live st.readOk x hx
    have mem := (kept_sublist _ _).subset new
    simp only [materialize, bind_ok] at made
    obtain ⟨refs, _, made⟩ := made
    obtain ⟨⟨r, q⟩, hq, one⟩ := collect_mem made mem
    simp only [materializeOne, bind_ok, Except.ok.injEq] at one
    obtain ⟨_, _, rfl⟩ := one
    have hq := (List.of_mem_zip hq).2
    cases fresh : q.identity with
    | account =>
      obtain ⟨_, _, _, _, e⟩ := output_judged rooted h hq
      dsimp only at hc
      simp [checkCapabilityOutput, hc, fresh] at e
    | successor i =>
      obtain ⟨x, hx, e⟩ := successor_unchanged rooted h hq fresh hc
      exact ⟨cap, .refl _, .inl ⟨x, live x (.inl (List.mem_of_getElem? hx)), e⟩⟩
    | fresh =>
      rcases delegation_narrows rooted h hq fresh hc with ⟨root, _⟩ | ⟨_, parent, _, d⟩
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
        exact ⟨cap, .refl _, .inr ⟨_, List.mem_singleton.mpr rfl, s, h, i, q, hi, hc, root, grants_by_leave rooted h hi fresh hc root grantor⟩⟩
      · exact ⟨parent.cap, d.narrower, .inl ⟨parent.object, live _ d.among, d.carries⟩⟩
  · exact ⟨cap, .refl _, .inl ⟨o, (List.mem_filter.mp old).1, hc⟩⟩

/-- **Every allowance goes back to its grantor's leave.** After any run, a live allowance or power to act
    over `p`'s belongings permits no more than one that the run started with, or one that a transition of
    the run granted as a root and `p` signed for or, `p` being the principal of a guarded object, that
    object's predicate accepted. So taking part in a contract never yields an allowance over what it holds. -/
theorem allowances_by_leave {s t : LedgerState} {txs : List Step} (run : Run s txs t) (rooted : Rooted s) {o : VersionedObject}
    (ho : o ∈ t.objects) {cap : Capability} (hc : o.capability = some cap) {p : PrincipalId} (grantor : cap.spec.grantor = some p) :
    ∃ top, cap.spec.Narrows top.spec ∧ ((∃ x ∈ s.objects, x.capability = some top) ∨ GrantedIn txs top p) := by
  induction run with
  | nil => exact ⟨cap, .refl _, .inl ⟨o, ho, hc⟩⟩
  | step accepted _ _ ih =>
    obtain ⟨top, le, ⟨x, hx, e⟩ | ⟨x, hx, rest⟩⟩ := ih (rooted_next rooted accepted) ho
    · obtain ⟨first, le', from_⟩ := capability_from rooted accepted hx e (le.grantor ▸ grantor)
      refine ⟨first, le.trans le', from_.imp id ?_⟩
      rintro ⟨y, hy, rest⟩
      exact ⟨y, List.mem_singleton.mp hy ▸ List.mem_cons_self, rest⟩
    · exact ⟨top, le, .inr ⟨x, List.mem_cons_of_mem _ hx, rest⟩⟩

private theorem revocable_ok {g : Grants} {may : PrincipalId → Bool} : ∀ {ids : List ObjectId}, revocable g may ids = .ok true →
    ∃ id ∈ ids, ∃ x, look g id = some x ∧ may x.revoker = true
  | [], h => by simp [revocable] at h
  | id :: ids, h => by
    simp only [revocable, bind_ok, row_ok] at h
    obtain ⟨x, hx, h⟩ := h
    split at h
    · rename_i yes
      exact ⟨id, List.mem_cons_self, x, hx, yes⟩
    · obtain ⟨j, hj, rest⟩ := revocable_ok h
      exact ⟨j, List.mem_cons_of_mem _ hj, rest⟩

private theorem revokes_spoken {may : PrincipalId → Bool} : ∀ {ids : List ObjectId} {g h : Grants}, steps (revoke may) g ids = .ok h →
    ∀ id ∈ ids, ∃ p ∈ revokersOf g id, may p = true
  | [], _, _, _, _, m => by cases m
  | i :: ids, g, h, e, id, m => by
    simp only [steps, bind_ok] at e
    obtain ⟨k, hk, rest⟩ := e
    rcases List.mem_cons.mp m with rfl | m
    · simp only [revoke, bind_ok, require_ok, row_ok] at hk
      obtain ⟨x, hx, _, _, b, hb, _, yes, _⟩ := hk
      subst yes
      obtain ⟨j, hj, y, hy, may⟩ := revocable_ok hb
      exact ⟨y.revoker, List.mem_filterMap.mpr ⟨j, by simpa [hx] using hj, by simp [hy]⟩, may⟩
    · obtain ⟨p, hp, may⟩ := revokes_spoken rest id m
      have kept := (revoke_kept hk).1
      have back : ∀ j y, look k j = some y → ∃ x, look g j = some x ∧ x.lineage = y.lineage ∧ x.revoker = y.revoker := by
        intro j y hy
        cases old : look g j with
        | none => rw [(kept j).1 old] at hy; cases hy
        | some x =>
          obtain ⟨r, hr, _⟩ := (kept j).2 x old
          rw [hr] at hy
          cases hy
          exact ⟨x, rfl, rfl, rfl⟩
      refine ⟨p, ?_, may⟩
      simp only [revokersOf, List.mem_filterMap] at hp ⊢
      obtain ⟨j, hj, hp⟩ := hp
      obtain ⟨y, hy, hp⟩ := Option.map_eq_some_iff.mp hp
      obtain ⟨x, hx, _, rv⟩ := back j y hy
      refine ⟨j, ?_, by rw [hx]; exact congrArg some (rv.trans hp)⟩
      cases row : look k id with
      | none =>
        rw [row] at hj
        simp only [Option.map_none, Option.getD_none, List.mem_cons, List.not_mem_nil, or_false] at hj
        exact List.mem_cons.mpr (.inl hj)
      | some z =>
        obtain ⟨w, hw, lin, _⟩ := back id z row
        rw [row] at hj
        rw [hw]
        simpa [lin] using hj

/-- **Nobody revokes in another's name.** Revocation `i` of an accepted transition was signed for by one of
    those who granted or passed on that capability or an ancestor of it, or accepted by the predicate of a
    guarded object that did. -/
theorem revocations_by_leave {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) {i : Nat} {id : ObjectId} (hi : tx.body.revocations[i]? = some id) :
    ∃ p ∈ revokersOf s.grants id, Leave c s tx a (.revocation i) p := by
  obtain ⟨live, revoked, _, _⟩ := authorize_ok (read_authority (accepted_stages h).readOk)
  obtain ⟨p, hp, may⟩ := revokes_spoken revoked id (List.mem_of_getElem? hi)
  by_cases signs : ∃ q ∈ revokersOf s.grants id, q ∈ tx.body.requiredSigners
  · obtain ⟨q, hq, signs⟩ := signs
    exact ⟨q, hq, .inl (signers_signed h _ signs)⟩
  · have owns : (owningObject a.authorized.loaded p).isSome = true := by
      simp only [speaks, Bool.or_eq_true, decide_eq_true_eq] at may
      exact may.resolve_left fun m => signs ⟨p, hp, m⟩
    have some_ : ((revokersOf s.grants id).findSome? (owningObject a.authorized.loaded)).isSome = true :=
      List.findSome?_isSome_iff.mpr ⟨p, hp, owns⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨q, hq, own⟩ := List.exists_of_findSome?_eq_some hx
    obtain ⟨mem, is, ref, guard⟩ := owning_ok own
    refine ⟨q, hq, .inr ⟨x, mem, is, ref, guard, required_judged h ?_⟩⟩
    have object : revokingObject s.grants tx.body.requiredSigners a.authorized.loaded id = some x := by
      rw [revokingObject, ite_eq_right signs]; exact hx
    simp only [requiredPredicates, otherPredicates, List.mem_append, List.mem_filterMap]
    exact .inr (.inr (.inr (.inr (.inr ⟨(id, i), List.mk_mem_zipIdx_iff_getElem?.mpr hi, by simp [object, guard]⟩))))

/-! ## Balances -/

/-- What an accepted transition pays into an account. -/
def paidTo (b : IntentBody) (k : AccountKey) : Nat := paidInto (b.proposedOutputs.flatMap (·.credits)) k

/-- **Accounts move by what the transition says, and no other account moves.** An account holds what it
    held, less what is withdrawn from it, plus what is paid into it. -/
theorem accounts_exact {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) (k : AccountKey) :
    balanceOf a.next.accounts k + withdrawnFrom tx.body.withdrawals k = balanceOf s.accounts k + paidTo tx.body k ∧
    ((∀ w ∈ tx.body.withdrawals, w.account ≠ k) → paidTo tx.body k = 0 → balanceOf a.next.accounts k = balanceOf s.accounts k) := by
  have st := accepted_stages h
  have moved := settleAccounts_ok (settle_ok st.settleOk).2 k
  have next : a.next.accounts = a.accounts := by rw [st.nextIs]; rfl
  rw [next]
  refine ⟨moved.2, fun none unpaid => ?_⟩
  have zero : withdrawnFrom tx.body.withdrawals k = 0 := by
    rcases Nat.eq_zero_or_pos (withdrawnFrom tx.body.withdrawals k) with z | p
    · exact z
    · obtain ⟨w, hw, e⟩ := withdrawnFrom_pos p
      exact absurd e (none w hw)
  have := moved.2
  rw [zero] at this
  rw [paidTo] at unpaid
  omega

/-- **A withdrawal never spends what its own transition pays in.** Each is covered by what its account
    held before the transition; payments are added to what the withdrawal left. -/
theorem withdrawals_covered {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) {w : Withdrawal} (hw : w ∈ tx.body.withdrawals) :
    w.amount.val ≤ balanceOf s.accounts w.account ∧
    balanceOf a.next.accounts w.account = (balanceOf s.accounts w.account - w.amount.val) + paidTo tx.body w.account := by
  have st := accepted_stages h
  have moved := settleAccounts_ok (settle_ok st.settleOk).2 w.account
  rw [withdrawnFrom_one (withdrawals_nodup (syntax_ok st.syntaxOk).2.2.2.2.1) hw] at moved
  have next : a.next.accounts = a.accounts := by rw [st.nextIs]; rfl
  rw [next, paidTo]
  omega

/-- **A balance falls only by its owner's leave**: through a withdrawal from that account of at least
    the difference, which its owner signed, which the predicate of the object it belongs to accepted, or
    which a `SpendCap` of the owner's covers and is charged for. -/
theorem balance_falls_by_leave {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) {k : AccountKey} (less : balanceOf a.next.accounts k < balanceOf s.accounts k) :
    ∃ i w, tx.body.withdrawals[i]? = some w ∧ w.account = k ∧ balanceOf s.accounts k ≤ balanceOf a.next.accounts k + w.amount.val ∧
      ((∃ sig ∈ tx.signatures, Signed c (sigPayload s.logId s.domainId a.prepared.id) k.1 sig) ∨ ObjectAccepts c s tx a i k.1 ∨
        ∃ live, steps (revoke (speaks tx.body.requiredSigners a.authorized.loaded)) s.grants tx.body.revocations = .ok live ∧
          Spent tx.body c.effectiveTimeMs live a.authorized.loaded a.authorized.authority.uses (.account i) k.1 k.2 w.amount.val) := by
  have moved := (accounts_exact h k).1
  obtain ⟨w, hw, e⟩ := withdrawnFrom_pos (ws := tx.body.withdrawals) (k := k) (by omega)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
  have covered := withdrawals_covered h hw
  rw [e] at covered
  refine ⟨i, w, hi, e, by omega, ?_⟩
  subst e
  obtain ⟨live, hl, all⟩ := withdrawals_authorize h
  rcases all i w hi with signs | owns | spent
  · exact .inl (signers_signed h _ signs)
  · exact .inr (.inl owns)
  · exact .inr (.inr ⟨live, hl, spent⟩)

/-! ## Withdrawals under a capability, over a history -/

/-- What a step withdraws under `id` without the account owner's signature: by `id` itself or
    anything delegated below it. -/
def withdrawnUnder (x : Step) (id : ObjectId) : Nat := (x.tx.body.withdrawals.zipIdx.map fun (w, i) =>
  if w.principalId ∉ x.tx.body.requiredSigners ∧
    ∃ u ∈ x.did.authorized.authority.uses, u.purpose = .spend (.account i) ∧ id ∈ u.charged then w.amount.val else 0).sum
def withdrawnOver (during : Step → Bool) (txs : List Step) (id : ObjectId) : Nat :=
  ((txs.filter during).map fun x => withdrawnUnder x id).sum

private theorem used_parts (p : Use → Bool) (uses : List Use) (id : ObjectId) :
    usedUnder uses id = usedUnder (uses.filter p) id + usedUnder (uses.filter (!p ·)) id := by
  induction uses with
  | nil => rfl
  | cons u us ih =>
    simp only [usedUnder] at ih
    cases h : p u <;> simp only [usedUnder, List.filter_cons, h, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, List.sum_cons] <;> omega

/-- Uses for different withdrawals are different uses. -/
private theorem used_apart (id : ObjectId) : ∀ {is : List Nat} {uses : List Use}, is.Nodup →
    (is.map fun i => usedUnder (uses.filter (·.purpose = .spend (.account i))) id).sum ≤ usedUnder uses id
  | [], _, _ => by simp
  | i :: is, uses, nodup => by
    simp only [List.nodup_cons] at nodup
    have ih := used_apart id (uses := uses.filter fun u => !decide (u.purpose = .spend (.account i))) nodup.2
    have same : (is.map fun j => usedUnder ((uses.filter fun u => !decide (u.purpose = .spend (.account i))).filter
        (·.purpose = .spend (.account j))) id) = is.map fun j => usedUnder (uses.filter (·.purpose = .spend (.account j))) id := by
      refine List.map_congr_left fun j hj => ?_
      rw [List.filter_filter]
      congr 1
      refine List.filter_congr fun u _ => ?_
      by_cases h : u.purpose = .spend (.account j)
      · have : i ≠ j := fun e => nodup.1 (e ▸ hj)
        simp [h, Ne.symm this]
      · simp [h]
    rw [same] at ih
    rw [List.map_cons, List.sum_cons, used_parts (fun u => decide (u.purpose = .spend (.account i))) uses id]
    omega

private theorem zipIdx_snd {α : Type} (xs : List α) : (xs.zipIdx.map Prod.snd).Nodup := by
  simp [List.zipIdx_map_snd, List.nodup_range']

private theorem sum_le {α : Type} {f g : α → Nat} : ∀ {xs : List α}, (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => by simp
  | x :: xs, h => by
    have := h x List.mem_cons_self
    have := sum_le fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- What is withdrawn under a capability is part of what is used under it. -/
theorem withdrawn_used {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) (id : ObjectId) :
    withdrawnUnder ⟨c, tx, a⟩ id ≤ usedUnder a.authorized.authority.uses id := by
  obtain ⟨live, _, all⟩ := withdrawals_authorize h
  refine Nat.le_trans ?_ (used_apart id (zipIdx_snd tx.body.withdrawals))
  rw [List.map_map]
  refine sum_le fun x hx => ?_
  obtain ⟨w, i⟩ := x
  dsimp only [Function.comp]
  split
  · rename_i cond
    obtain ⟨unsigned, u, hu, purpose, charged⟩ := cond
    have hw := List.mk_mem_zipIdx_iff_getElem?.mp hx
    rcases all i w hw with signs | object | ⟨_, _, _, held, _, _, _, _, _, _, _, one⟩
    · exact absurd signs unsigned
    · have mem : u ∈ a.authorized.authority.uses.filter (·.purpose = .spend (.account i)) :=
        List.mem_filter.mpr ⟨hu, by simp [purpose]⟩
      rw [object_draw_uncharged h hw (accepts_owning object)] at mem
      cases mem
    · have mem : u ∈ a.authorized.authority.uses.filter (·.purpose = .spend (.account i)) :=
        List.mem_filter.mpr ⟨hu, by simp [purpose]⟩
      rw [one, List.mem_singleton] at mem
      subst mem
      rw [one]
      simp [usedUnder, charged]
  · exact Nat.zero_le _

theorem withdrawnOver_le {s t : LedgerState} {txs : List Step} (run : Run s txs t) (during : Step → Bool) (id : ObjectId) :
    withdrawnOver during txs id ≤ usedOver during txs id := by
  induction run with
  | nil => simp [withdrawnOver, usedOver]
  | @step c s t tx a rest accepted _ _ ih =>
    have here := withdrawn_used accepted id
    simp only [withdrawnOver, usedOver, List.filter_cons] at ih ⊢
    split
    · simp only [List.map_cons, List.sum_cons]; omega
    · exact ih

/-- **A capability's limits bound what leaves accounts under it.** Over any run, withdrawals no owner
    signed, by a capability and everything delegated below it, come to at most its `total`, and those
    of one period to at most the period's amount. -/
theorem withdrawals_within_limits {s t : LedgerState} {txs : List Step} (run : Run s txs t) (rooted : Rooted s) (bounded : Bounded s)
    {id : ObjectId} {g : GrantRecord} (hg : look t.grants id = some g) :
    (∀ m ∈ g.limits.total, withdrawnOver (fun _ => true) txs id ≤ m.val) ∧
    ∀ p ∈ g.limits.period, ∀ k, withdrawnOver (fun x => x.context.effectiveTimeMs / p.lengthMs = k) txs id ≤ p.amount.val :=
  ⟨fun _ hm => Nat.le_trans (withdrawnOver_le run _ id) (total_never_exceeded run rooted bounded hg hm),
    fun _ hp k => Nat.le_trans (withdrawnOver_le run _ id) (period_never_exceeded run rooted bounded hg hp k)⟩

end ChronologLedger

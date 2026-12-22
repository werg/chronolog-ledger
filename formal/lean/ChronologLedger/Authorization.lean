import ChronologLedger.GrantHistory

/-!
# Who authorizes an accepted transition

Every required signer signed it, and every input a principal owns was given up by that principal: by
signing, or through a `SpendCap` they granted, named for each resource the input holds.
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

/-- A `SpendCap` that lets go of one resource of the input at `i`, used in this transition: granted by
    the input's owner, over that resource, held and usable, and paying only where it may. -/
structure Spent (b : IntentBody) (timeMs : Nat) (live : Grants) (l : Loaded) (i : Nat) (owner : PrincipalId) (r : ResourceId) : Prop where
  named : ∃ u ∈ b.capabilityUses, u.use = .spend i r ∧ ∃ h ids to, findCap l u.capRef = .ok h ∧ h.cap.spec = .spend owner ids to ∧
    r ∈ ids ∧ requireUsable b timeMs live h = .ok () ∧
    ∀ rs ∈ to, (∀ d ∈ b.resourceDeltas, d.entry.resourceId ≠ r) ∧
      ∀ o ∈ b.proposedOutputs, (∀ e ∈ o.resources, e.resourceId ≠ r) ∨ ownedWithin owner rs o

private theorem useSpend_ok {b : IntentBody} {timeMs : Nat} {g : Grants} {l : Loaded} {s t : AuthState} {h : Held} {i : Nat} {r : ResourceId}
    (e : useSpend b timeMs g l s h i r = .ok t) :
    t.needed = s.needed.filter (fun n => ¬(n.inputIndex = i ∧ n.resourceId = r)) ∧
    ∃ o grantor ids to, l.inputs[i]? = some o ∧ o.ownership = .ownedByPrincipal grantor ∧ h.cap.spec = .spend grantor ids to ∧ r ∈ ids ∧
      requireUsable b timeMs g h = .ok () ∧ ∀ rs ∈ to, (∀ d ∈ b.resourceDeltas, d.entry.resourceId ≠ r) ∧
        ∀ o ∈ b.proposedOutputs, (∀ e ∈ o.resources, e.resourceId ≠ r) ∨ ownedWithin grantor rs o := by
  unfold useSpend at e
  split at e
  · rename_i need o grantor ids to _ ho spec
    simp only [bind_ok, require_ok, Except.ok.injEq] at e
    obtain ⟨_, ⟨owner, covered⟩, _, pays, uses, used, rfl⟩ := e
    simp only [exercise, bind_ok] at used
    obtain ⟨_, usable, _⟩ := used
    exact ⟨rfl, o, grantor, ids, to, ho, owner, spec, covered, usable, pays⟩
  · simp at e
  · simp at e

private theorem useAct_needed {b : IntentBody} {timeMs : Nat} {g : Grants} {l : Loaded} {s t : AuthState} {h : Held} {target : PredicateTarget}
    {amount : U256} (e : useAct b timeMs g l s h target amount = .ok t) : t.needed = s.needed := by
  simp only [useAct, bind_ok] at e
  obtain ⟨_, _, e⟩ := e
  split at e
  · simp only [bind_ok, Except.ok.injEq] at e
    obtain ⟨_, _, _, _, rfl⟩ := e
    rfl
  · simp at e

/-- **An owned input is spent only by its owner's leave.** In any accepted transition, the owner of
    each input a principal owns is a required signer, or the input carries no capability and every
    resource it holds was let go through a `SpendCap` of that owner. `live` is the grant table with this
    transition's revocations made. -/
theorem owners_authorize {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) :
    ∃ live, steps (revoke tx.body.requiredSigners) s.grants tx.body.revocations = .ok live ∧
      ∀ i o p, a.authorized.loaded.inputs[i]? = some o → o.ownership = .ownedByPrincipal p →
        p ∈ tx.body.requiredSigners ∨ (o.capability = none ∧ o.resources ≠ [] ∧
          ∀ e ∈ o.resources, Spent tx.body c.effectiveTimeMs live a.authorized.loaded i p e.resourceId) := by
  have ok := read_authority (accepted_stages h).readOk
  simp only [authorize, bind_ok, require_ok, Except.ok.injEq] at ok
  obtain ⟨live, hl, needed, hn, z, hz, _, done, _⟩ := ok
  refine ⟨live, hl, fun i o p ho owner => ?_⟩
  by_cases signs : p ∈ tx.body.requiredSigners
  · exact .inl signs
  obtain ⟨mine, hm, own⟩ := collect_get hn (List.getElem?_eq_some_iff.mpr ⟨by simpa using (List.getElem?_eq_some_iff.mp ho).1,
    by simp [(List.getElem?_eq_some_iff.mp ho).2]⟩ : a.authorized.loaded.inputs.zipIdx[i]? = some (o, i))
  simp only [needsOf, owner, signs, ↓reduceIte, bind_ok, require_ok, Except.ok.injEq] at own
  obtain ⟨_, ⟨some_, plain⟩, rfl⟩ := own
  refine .inr ⟨plain, some_, fun e he => ?_⟩
  -- each need is still open, or a use let it go; none is open at the end
  have all := steps_invariant (fun s : AuthState => (⟨i, e.resourceId, e.quantity⟩ : Need) ∈ s.needed ∨
      Spent tx.body c.effectiveTimeMs live a.authorized.loaded i p e.resourceId)
    (fun s u t hu open_ step => by
      rcases open_ with open_ | spent
      · simp only [useCapability, bind_ok] at step
        obtain ⟨held, found, step⟩ := step
        split at step
        · rename_i j r use
          obtain ⟨left, o', grantor, ids, to, ho', owner', spec, covered, usable, pays⟩ := useSpend_ok step
          by_cases same_ : i = j ∧ e.resourceId = r
          · obtain ⟨rfl, rfl⟩ := same_
            rw [ho] at ho'
            cases ho'
            rw [owner] at owner'
            cases owner'
            exact .inr ⟨u, hu, use, held, ids, to, found, spec, covered, usable, pays⟩
          · left
            rw [left, List.mem_filter]
            exact ⟨open_, decide_eq_true same_⟩
        · left
          rw [useAct_needed step]
          exact open_
      · exact .inr spent)
    (.inl (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? hm, List.mem_map.mpr ⟨e, he, rfl⟩⟩)) hz
  rcases all with open_ | spent
  · rw [List.isEmpty_iff.mp done] at open_
    cases open_
  · exact spent

end ChronologLedger

import ChronologLedger.History

/-!
# Objects of other ledgers, over a transition and over a history

An accepted transition uses exactly the imports its fact carries, each from a source the ledger pins
and attested by that source's committee (`imports_attested`), and no import is used twice
(`import_used_once`).
-/

namespace ChronologLedger

/-- What reading references keeps of the imports: they are the carried ones so far, each checked. -/
private structure Reading (c : BatchContext) (s : LedgerState) (a : References) : Prop where
  carried : a.imports.map Prod.snd = c.imports.take a.imports.length
  checked : ∀ p ∈ a.imports, p.2.id = .ok p.1 ∧ p.1 ∉ s.imports.map Prod.fst ∧ ∃ source, Attested c.verify c.sources p.2 source

private theorem reference_ok {c : BatchContext} {s : LedgerState} {b : IntentBody} {a t : References} {r : ReadOnlyRef}
    (sofar : Reading c s a) (h : readReference c s b a r = .ok t) :
    Reading c s t ∧ t.imports.map Prod.fst = a.imports.map Prod.fst ++ ({ b with readOnlyRefs := [r] } : IntentBody).importIds := by
  unfold readReference at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    exact ⟨sofar, by simp [IntentBody.importIds]⟩
  · simp only [bind_ok, Except.ok.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    exact ⟨⟨sofar.carried, sofar.checked⟩, by simp [IntentBody.importIds]⟩
  · split at h
    · simp at h
    · rename_i id _ x next
      simp only [bind_ok, require_ok, recode_ok, Except.ok.injEq] at h
      obtain ⟨named, isId, _, rfl, _, unused, _, attested, rfl⟩ := h
      refine ⟨⟨?_, fun p hp => ?_⟩, by simp [IntentBody.importIds]⟩
      · simp only [List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_cons, List.length_nil,
          Nat.zero_add, sofar.carried]
        rw [List.take_add_one, next]
        rfl
      · rcases List.mem_append.mp hp with old | new
        · exact sofar.checked p old
        · simp only [List.mem_singleton] at new
          subst new
          exact ⟨isId, unused, checkImport_ok attested⟩

private theorem references_ok {c : BatchContext} {s : LedgerState} {b : IntentBody} : ∀ {rs : List ReadOnlyRef} {a t : References},
    Reading c s a → steps (readReference c s b) a rs = .ok t →
    Reading c s t ∧ t.imports.map Prod.fst = a.imports.map Prod.fst ++ ({ b with readOnlyRefs := rs } : IntentBody).importIds
  | [], a, t, sofar, h => by
    simp only [steps, Except.ok.injEq] at h
    subst h
    exact ⟨sofar, by simp [IntentBody.importIds]⟩
  | r :: rs, a, t, sofar, h => by
    simp only [steps, bind_ok] at h
    obtain ⟨m, hm, rest⟩ := h
    obtain ⟨one, ids⟩ := reference_ok sofar hm
    obtain ⟨all, more⟩ := references_ok one rest
    refine ⟨all, ?_⟩
    rw [more, ids, List.append_assoc]
    simp only [IntentBody.importIds, ← List.filterMap_append, List.singleton_append]

private theorem imports_read {c : BatchContext} {s : LedgerState} {b : IntentBody} {outputs : List VersionedObject} {a : Authorized}
    (h : readStage c s b outputs = .ok a) :
    a.imports.map Prod.snd = c.imports ∧ a.imports.map Prod.fst = b.importIds ∧
    ∀ p ∈ a.imports, p.2.id = .ok p.1 ∧ p.1 ∉ s.imports.map Prod.fst ∧ ∃ source, Attested c.verify c.sources p.2 source := by
  simp only [readStage, bind_ok, require_ok] at h
  obtain ⟨_, _, refs, hrefs, _, whole, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
  simp only [Except.ok.injEq] at h
  subst h
  obtain ⟨read, ids⟩ := references_ok ⟨by simp, by simp⟩ hrefs
  exact ⟨by rw [read.carried, whole, List.take_length], by simpa using ids, read.checked⟩

/-- **Every import is attested by a source the ledger pins.** The imports of an accepted transition
    are those its fact carries, named by the signed intent in order. Each comes from a source the
    ledger's config pins, by log and domain, under signatures of more than two thirds of the weight
    of that source's committee over the attested state, and its object is an entry of that state. -/
theorem imports_attested {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) :
    a.authorized.imports.map Prod.snd = c.imports ∧ a.authorized.imports.map Prod.fst = tx.body.importIds ∧
    ∀ p ∈ a.authorized.imports, p.2.id = .ok p.1 ∧ ∃ source, Attested c.verify c.sources p.2 source := by
  obtain ⟨carried, ids, checked⟩ := imports_read (accepted_stages h).readOk
  exact ⟨carried, ids, fun p hp => ⟨(checked p hp).1, (checked p hp).2.2⟩⟩

/-- Every import a run used, each under its id, oldest transition first. -/
def importedIn (txs : List Step) : List (Digest32 × ObjectImport) := txs.flatMap (·.did.authorized.imports)

/-- **No import is used twice.** Over any run, no version of any object of any source is imported
    twice, whichever cuts and certificates proved it, and none the ledger had used before is used again. -/
theorem import_used_once {s t : LedgerState} {txs : List Step} (run : Run s txs t) :
    ((importedIn txs).map (·.2.key)).Nodup ∧ ∀ p ∈ importedIn txs, p.2.id = .ok p.1 ∧ p.1 ∉ s.imports.map Prod.fst := by
  have ids : ((importedIn txs).map Prod.fst).Nodup ∧
      ∀ p ∈ importedIn txs, p.2.id = .ok p.1 ∧ p.1 ∉ s.imports.map Prod.fst := by
    induction run with
    | nil => simp [importedIn]
    | @step c s t tx a rest accepted _ _ ih =>
      have st := accepted_stages accepted
      obtain ⟨_, named, checked⟩ := imports_read st.readOk
      have distinct : tx.body.importIds.Nodup := (syntax_ok st.syntaxOk).2.1.2.2.2.2.2.2
      have later : ∀ id, id ∈ a.next.imports.map Prod.fst ↔ id ∈ a.authorized.imports.map Prod.fst ∨ id ∈ s.imports.map Prod.fst := by
        intro id
        rw [st.nextIs]
        simp [commit, List.map_map, Function.comp_def]
      have split : importedIn (⟨c, tx, a⟩ :: rest) = a.authorized.imports ++ importedIn rest := by simp [importedIn]
      rw [split, List.map_append]
      refine ⟨List.nodup_append.mpr ⟨named ▸ distinct, ih.1, fun x hx y hy eq => ?_⟩, fun p hp => ?_⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        exact (ih.2 p hp).2 ((later _).mpr (.inl (eq ▸ hx)))
      · rcases List.mem_append.mp hp with here | after
        · exact ⟨(checked p here).1, (checked p here).2.1⟩
        · exact ⟨(ih.2 p after).1, fun used => (ih.2 p after).2 ((later _).mpr (.inr used))⟩
  refine ⟨?_, ids.2⟩
  have apart := List.pairwise_map.mp ids.1
  refine List.pairwise_map.mpr (apart.imp_of_mem fun {p q} hp hq ne same => ne ?_)
  have one := (ids.2 p hp).1
  have other := (ids.2 q hq).1
  simp only [ObjectImport.id, same] at one other
  exact Except.ok.inj (one.symm.trans other)

end ChronologLedger

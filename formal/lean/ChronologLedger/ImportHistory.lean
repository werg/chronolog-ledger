import ChronologLedger.Settlement

/-!
# Objects of other ledgers, over a transition and over a history

An accepted transition uses exactly the imports its fact carries, each attested by the committee it
names (`imports_attested`) and judged by the predicate it is for (`import_judged`), and nobody uses
one twice (`import_used_once`).
-/

namespace ChronologLedger

/-- What reading references keeps of the imports: they are the carried ones so far, each checked. -/
private structure Reading (c : BatchContext) (a : References) : Prop where
  carried : a.imports.map Prod.snd = c.imports.take a.imports.length
  checked : ∀ p ∈ a.imports, p.2.id = .ok p.1.1 ∧ Attested c.verify c.commits p.2 ∧ c.vouches p.2 = true

private theorem reference_ok {c : BatchContext} {s : LedgerState} {b : IntentBody} {a t : References} {r : ReadOnlyRef}
    (sofar : Reading c a) (h : readReference c s b a r = .ok t) :
    Reading c t ∧ t.imports.map Prod.fst = a.imports.map Prod.fst ++ ({ b with readOnlyRefs := [r] } : IntentBody).namedImports := by
  unfold readReference at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    exact ⟨sofar, by simp [IntentBody.namedImports]⟩
  · simp only [bind_ok, Except.ok.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    exact ⟨⟨sofar.carried, sofar.checked⟩, by simp [IntentBody.namedImports]⟩
  · split at h
    · simp at h
    · rename_i id target _ x next
      simp only [bind_ok, require_ok, recode_ok, Except.ok.injEq] at h
      obtain ⟨named, isId, _, rfl, _, attested, _, so, rfl⟩ := h
      refine ⟨⟨?_, fun p hp => ?_⟩, by simp [IntentBody.namedImports]⟩
      · simp only [List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_cons, List.length_nil,
          Nat.zero_add, sofar.carried]
        rw [List.take_add_one, next]
        rfl
      · rcases List.mem_append.mp hp with old | new
        · exact sofar.checked p old
        · simp only [List.mem_singleton] at new
          subst new
          exact ⟨isId, checkImport_ok attested, so⟩

private theorem references_ok {c : BatchContext} {s : LedgerState} {b : IntentBody} : ∀ {rs : List ReadOnlyRef} {a t : References},
    Reading c a → steps (readReference c s b) a rs = .ok t →
    Reading c t ∧ t.imports.map Prod.fst = a.imports.map Prod.fst ++ ({ b with readOnlyRefs := rs } : IntentBody).namedImports
  | [], a, t, sofar, h => by
    simp only [steps, Except.ok.injEq] at h
    subst h
    exact ⟨sofar, by simp [IntentBody.namedImports]⟩
  | r :: rs, a, t, sofar, h => by
    simp only [steps, bind_ok] at h
    obtain ⟨m, hm, rest⟩ := h
    obtain ⟨one, ids⟩ := reference_ok sofar hm
    obtain ⟨all, more⟩ := references_ok one rest
    refine ⟨all, ?_⟩
    rw [more, ids, List.append_assoc]
    simp only [IntentBody.namedImports, ← List.filterMap_append, List.singleton_append]

private theorem used_ok {s : LedgerState} {b : IntentBody} {l : Loaded} {definition : ResourceId → Option ResourceDescriptor}
    {xs : List ((Digest32 × PredicateTarget) × LedgerImport)} {us : List ImportUse} (h : collect (useImport s b l definition) xs = .ok us) :
    us.map (fun u => ((u.id, u.target), u.carried)) = xs ∧
    ∀ u ∈ us, importActor b l definition u.target = some u.actor ∧ (u.actor, u.id) ∉ s.imports.map Prod.fst := by
  have one : ∀ {x u}, useImport s b l definition x = .ok u → ((u.id, u.target), u.carried) = x ∧
      importActor b l definition u.target = some u.actor ∧ (u.actor, u.id) ∉ s.imports.map Prod.fst := by
    intro x u h
    unfold useImport at h
    split at h
    · simp at h
    · rename_i actor is
      simp only [bind_ok, require_ok, Except.ok.injEq] at h
      obtain ⟨_, unused, rfl⟩ := h
      exact ⟨rfl, is, unused⟩
  refine ⟨List.ext_getElem? fun i => ?_, fun u hu => ?_⟩
  · have len := collect_length h
    cases hx : xs[i]? with
    | none => simp only [List.getElem?_eq_none_iff, List.length_map] at hx ⊢; omega
    | some x =>
      obtain ⟨u, hu, got⟩ := collect_get h hx
      rw [List.getElem?_map, hu, Option.map_some, (one got).1]
  · obtain ⟨x, _, got⟩ := collect_mem h hu
    exact (one got).2

private theorem imports_read {c : BatchContext} {s : LedgerState} {b : IntentBody} {outputs : List VersionedObject} {a : Authorized}
    (h : readStage c s b outputs = .ok a) :
    a.imports.map (·.carried) = c.imports ∧ a.imports.map (fun u => (u.id, u.target)) = b.namedImports ∧
    ∀ u ∈ a.imports, u.carried.id = .ok u.id ∧ (Attested c.verify c.commits u.carried ∧ c.vouches u.carried = true) ∧
      importActor b a.loaded (knownTo s b []).definition u.target = some u.actor ∧ (u.actor, u.id) ∉ s.imports.map Prod.fst := by
  simp only [readStage, bind_ok, require_ok] at h
  obtain ⟨_, _, refs, hrefs, _, whole, _, _, us, hus, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
  simp only [Except.ok.injEq] at h
  subst h
  obtain ⟨read, ids⟩ := references_ok (b := b) ⟨by simp, by simp⟩ hrefs
  obtain ⟨same, used⟩ := used_ok hus
  refine ⟨?_, ?_, fun u hu => ?_⟩
  · have := congrArg (List.map Prod.snd) same
    rw [List.map_map] at this
    rw [show us.map (·.carried) = refs.imports.map Prod.snd from this, read.carried, whole, List.take_length]
  · have := congrArg (List.map Prod.fst) same
    rw [List.map_map] at this
    rw [show us.map (fun u => (u.id, u.target)) = refs.imports.map Prod.fst from this, ids]
    simp
  · have mem : ((u.id, u.target), u.carried) ∈ refs.imports := same ▸ List.mem_map.mpr ⟨u, hu, rfl⟩
    exact ⟨(read.checked _ mem).1, (read.checked _ mem).2, used u hu⟩

/-- **Every import is attested.** The imports of an accepted transition are those its fact carries,
    named by the signed intent in order. Under each are signatures of more than two thirds of the weight
    of the committee it names over the attested state, and its row holds in that state. Which committee
    that is, a predicate sees; whether to believe it is the predicate's to say (`import_judged`). And whoever
    runs the transition vouches for it, which says something where it is a ledger checking another's
    (`Disputes.lean`). -/
theorem imports_attested {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) :
    a.authorized.imports.map (·.carried) = c.imports ∧ a.authorized.imports.map (fun u => (u.id, u.target)) = tx.body.namedImports ∧
    ∀ u ∈ a.authorized.imports, u.carried.id = .ok u.id ∧ Attested c.verify c.commits u.carried ∧ c.vouches u.carried = true := by
  obtain ⟨carried, ids, checked⟩ := imports_read (accepted_stages h).readOk
  exact ⟨carried, ids, fun u hu => ⟨(checked u hu).1, (checked u hu).2.1⟩⟩

/-- **What an import shows is a row of the other ledger**: in all tables with the root its committee signed, the row it
    carries is there, or, for one that shows something unused, none is. -/
theorem import_is_a_row {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : transition c s tx = .accepted a)
    {u : ImportUse} (hu : u ∈ a.authorized.imports) {table : String} {key : ByteArray} {value : Option ByteArray} {tables : Tables}
    (row : u.carried.row.entry u.carried.attestation.domainId = .ok (table, key, value))
    (root : c.commits.rootOf tables = .ok u.carried.attestation.domainStateRoot)
    (apart : c.commits.Apart tables u.carried.attestation.domainStateRoot table key value u.carried.proof) : RowIs tables table key value := by
  obtain ⟨_, _, _, at_, holds⟩ := ((imports_attested h).2.2 u hu).2.1.inState
  cases at_.symm.trans row
  exact holds tables root apart

/-- **Only the predicate it is for uses an import up.** Each import of an accepted transition is used up
    for the object, the owner of an object's accounts, or the resource its target names, and the
    predicate of that object or resource accepted the transition. So nobody can spoil an import that is
    meant for someone else. -/
theorem import_judged {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}
    (h : transition c s tx = .accepted a) {u : ImportUse} (hu : u ∈ a.authorized.imports) :
    importActor tx.body a.authorized.loaded (knownTo s tx.body []).definition u.target = some u.actor ∧
    ∃ ref, Judged c s tx a u.target ref := by
  have actor := ((imports_read (accepted_stages h).readOk).2.2 u hu).2.2.1
  refine ⟨actor, ?_⟩
  have run : ∀ {ref}, (u.target, ref) ∈ requiredPredicates s.grants tx.body a.authorized.loaded (knownTo s tx.body a.authorized.published) →
      ∃ ref, Judged c s tx a u.target ref := fun r => ⟨_, required_judged h r⟩
  cases ht : u.target with
  | output i => rw [ht] at actor; simp [importActor] at actor
  | input i =>
    rw [ht] at actor run
    simp only [importActor, Option.bind_eq_some_iff] at actor
    obtain ⟨o, ho, is⟩ := actor
    split at is
    · rename_i guard
      obtain ⟨ref, guard⟩ := Option.isSome_iff_exists.mp guard
      refine run (ref := ref) ?_
      simp only [requiredPredicates, List.mem_append, List.mem_filterMap]
      exact .inl ⟨(o, i), List.mk_mem_zipIdx_iff_getElem?.mpr ho, by simp [guard]⟩
    · cases is
  | resourceDelta i =>
    rw [ht] at actor run
    simp only [importActor, Option.bind_eq_some_iff, Option.map_eq_some_iff] at actor
    obtain ⟨d, hd, ref, ⟨x, known, policy⟩, _⟩ := actor
    refine run (ref := ref) ?_
    simp only [requiredPredicates, otherPredicates, List.mem_append, List.mem_filterMap]
    have known : (knownTo s tx.body a.authorized.published).definition d.entry.resourceId = some x := known
    exact .inr (.inr (.inl ⟨(d, i), List.mk_mem_zipIdx_iff_getElem?.mpr hd, by simp [known, policy]⟩))
  | grant i => rw [ht] at actor; cases actor
  | revocation i => rw [ht] at actor; cases actor
  | withdrawal i =>
    rw [ht] at actor run
    simp only [importActor, Option.bind_eq_some_iff, Option.map_eq_some_iff] at actor
    obtain ⟨w, hw, o, ho, _⟩ := actor
    have guard := List.find?_some ho
    simp only [Bool.and_eq_true] at guard
    obtain ⟨ref, guard⟩ := Option.isSome_iff_exists.mp guard.1
    refine run (ref := ref) ?_
    simp only [requiredPredicates, otherPredicates, List.mem_append, List.mem_filterMap]
    exact .inr (.inr (.inr (.inl ⟨(w, i), List.mk_mem_zipIdx_iff_getElem?.mpr hw, by simp [ho, guard]⟩)))

/-- Every import a run used, oldest transition first. -/
def importedIn (txs : List Step) : List ImportUse := txs.flatMap (·.did.authorized.imports)

/-- **Nobody uses an import twice.** Over any run, no object, account or resource acts twice on the same
    row of the same ledger, whichever cuts, committees and certificates proved it, and none acts on one
    it had acted on before. -/
theorem import_used_once {s t : LedgerState} {txs : List Step} (run : Run s txs t) :
    ((importedIn txs).map fun u => (u.actor, u.carried.key)).Nodup ∧
    ∀ u ∈ importedIn txs, u.carried.id = .ok u.id ∧ (u.actor, u.id) ∉ s.imports.map Prod.fst := by
  have ids : ((importedIn txs).map fun u => (u.actor, u.id)).Nodup ∧
      ∀ u ∈ importedIn txs, u.carried.id = .ok u.id ∧ (u.actor, u.id) ∉ s.imports.map Prod.fst := by
    induction run with
    | nil => simp [importedIn]
    | @step c s t tx a rest accepted _ _ ih =>
      have st := accepted_stages accepted
      obtain ⟨_, named, checked⟩ := imports_read st.readOk
      have distinct : (a.authorized.imports.map fun u => (u.actor, u.id)).Nodup := by
        have one := (syntax_ok st.syntaxOk).2.1.2.2.2.2.2.2
        rw [← named, List.map_map, List.Nodup, List.pairwise_map] at one
        rw [List.Nodup, List.pairwise_map]
        exact one.imp fun ne e => ne (Prod.mk.inj e).2
      have later : ∀ k, k ∈ a.next.imports.map Prod.fst ↔ k ∈ a.authorized.imports.map (fun u => (u.actor, u.id)) ∨ k ∈ s.imports.map Prod.fst := by
        intro k
        rw [st.nextIs]
        simp [commit, List.map_map, Function.comp_def]
      have split : importedIn (⟨c, tx, a⟩ :: rest) = a.authorized.imports ++ importedIn rest := by simp [importedIn]
      rw [split, List.map_append]
      refine ⟨List.nodup_append.mpr ⟨distinct, ih.1, fun x hx y hy eq => ?_⟩, fun p hp => ?_⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        exact (ih.2 p hp).2 ((later _).mpr (.inl (eq ▸ hx)))
      · rcases List.mem_append.mp hp with here | after
        · exact ⟨(checked p here).1, (checked p here).2.2.2⟩
        · exact ⟨(ih.2 p after).1, fun used => (ih.2 p after).2 ((later _).mpr (.inr used))⟩
  refine ⟨?_, ids.2⟩
  have apart := List.pairwise_map.mp ids.1
  refine List.pairwise_map.mpr (apart.imp_of_mem fun {p q} hp hq ne same => ne ?_)
  obtain ⟨actor, key⟩ := Prod.mk.inj same
  have one := (ids.2 p hp).1
  have other := (ids.2 q hq).1
  simp only [LedgerImport.id, key] at one other
  rw [actor, Except.ok.inj (one.symm.trans other)]

end ChronologLedger

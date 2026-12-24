import ChronologLedger.ImportsSound
import ChronologLedger.Authorization

/-!
# Rows of other ledgers, over a transition and over a history

An accepted transition uses exactly the imports its fact carries, each attested by the committee it
names (`imports_attested`) and used up for a thing whose program answered with that import before it (`import_judged`), and none
uses one twice (`import_used_once`).
-/

namespace ChronologLedger

private theorem import_ok {c : BatchContext} {s : LedgerState} {things : List Thing} {x : ImportRef × LedgerImport} {y : Imported} (h : readImport c s things x = .ok y) :
    y.id = x.1.id ∧ y.carried = x.2 ∧ y.carried.id = .ok y.id ∧ checkImport c.verify c.commits y.carried = .ok () ∧
    (∃ t, things[x.1.ask]? = some t ∧ t.id = y.by_) ∧ s.marked (.account y.by_) (.imported y.id) = none := by
  simp only [readImport, bind_ok, recode_ok, require_ok] at h
  obtain ⟨id, named, _, same, _, checked, h⟩ := h
  split at h
  · rename_i t ht
    simp only [bind_ok, require_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, unused, rfl⟩ := h
    exact ⟨same, rfl, named, checked, ⟨t, ht, rfl⟩, unused⟩
  · cases h

section step
variable {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : transition c s tx = .accepted a)
include h

private theorem imports_read : a.loaded.imports.map (·.carried) = c.imports ∧ a.loaded.imports.map (·.id) = tx.body.imports.map (·.id) ∧
    ∀ y ∈ a.loaded.imports, y.carried.id = .ok y.id ∧ checkImport c.verify c.commits y.carried = .ok () ∧
      (∃ t ∈ a.loaded.things, t.id = y.by_) ∧ s.marked (.account y.by_) (.imported y.id) = none := by
  have reads := read_ok (accepted_stages h).readOk
  have e1 := collect_map (·.carried) Prod.snd (fun _ _ e => (import_ok e).2.1) reads.imports
  have e2 := collect_map (·.id) (·.1.id) (fun _ _ e => (import_ok e).1) reads.imports
  rw [List.map_snd_zip (Nat.le_of_eq reads.carried.symm)] at e1
  refine ⟨e1, e2.trans ?_, fun y hy => ?_⟩
  · exact (List.map_map (f := Prod.fst) (g := ImportRef.id)).symm.trans (by rw [List.map_fst_zip (Nat.le_of_eq reads.carried)])
  · obtain ⟨_, _, one⟩ := collect_mem reads.imports hy
    obtain ⟨_, _, named, checked, ⟨t, ht, e⟩, unused⟩ := import_ok one
    exact ⟨named, checked, ⟨t, List.mem_of_getElem? ht, e⟩, unused⟩

/-- **Every import is attested.** The imports of an accepted transition are those its fact carries,
    named by the signed intent in order. Under each are signatures of more than two thirds of the weight
    of the committee it names over the attested state, and its row holds in that state. Which committee
    that is, the programs see; whether to believe it is theirs to say (`import_judged`). -/
theorem imports_attested (trusted : c.commits.Sound) :
    a.loaded.imports.map (·.carried) = c.imports ∧ a.loaded.imports.map (·.id) = tx.body.imports.map (·.id) ∧
    ∀ y ∈ a.loaded.imports, y.carried.id = .ok y.id ∧ Attested c.verify trusted y.carried := by
  obtain ⟨carried, ids, checked⟩ := imports_read h
  exact ⟨carried, ids, fun y hy => ⟨(checked y hy).1, checkImport_ok trusted (checked y hy).2.1⟩⟩

/-- **What an import shows is a row of the other ledger**: in all tables with the root its committee signed, the row it
    carries is there, or, for one that shows something unused, none is. -/
theorem import_is_a_row (trusted : c.commits.Sound) {y : Imported} (hy : y ∈ a.loaded.imports) {topic : String} {key : ByteArray} {value : Option Row} {tables : Tables}
    (row : y.carried.row.entry = .ok (topic, key, value)) (root : c.commits.rootOf tables = .ok y.carried.attestation.stateRoot)
    (apart : trusted.Apart tables y.carried.attestation.stateRoot topic key value y.carried.proof) : RowIs tables topic key value := by
  obtain ⟨_, _, _, at_, holds⟩ := ((imports_attested h trusted).2.2 y hy).2.inState
  cases at_.symm.trans row
  exact holds tables root apart

/-- **Only the thing it is for uses an import up**: that thing's program was asked about this transition, which tells it of the import, and
    answered yes. So nobody can spoil an import that is meant for someone else. -/
theorem import_judged {y : Imported} (hy : y ∈ a.loaded.imports) : ∃ x ∈ a.heard, x.thing.id = y.by_ ∧ Says c tx a x := by
  obtain ⟨t, ht, e⟩ := ((imports_read h).2.2 y hy).2.2.1
  obtain ⟨_, len, each_⟩ := ask_ok (accepted_stages h)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
  have there := List.getElem?_eq_getElem (len ▸ (List.getElem?_eq_some_iff.mp hi).1 : i < a.heard.length)
  obtain ⟨t', _, ht', _, hears⟩ := each_ i _ there
  cases hi.symm.trans ht'
  have mem := List.mem_of_getElem? there
  exact ⟨_, mem, (congrArg (·.id) hears.thing).trans e, (answered_by_its_program h mem).1⟩

end step

/-- Every import a run used, oldest transition first. -/
def importedIn (txs : List Step) : List Imported := txs.flatMap (·.did.loaded.imports)

/-- **Nobody uses an import twice.** Over any run, no thing acts twice on the same row of the same ledger, whichever
    times, committees and certificates proved it, and none acts on one it had acted on before. -/
theorem import_used_once {s t : LedgerState} {txs : List Step} (run : Run s txs t) :
    ((importedIn txs).map fun y => (y.by_, y.carried.key)).Nodup ∧
    ∀ y ∈ importedIn txs, y.carried.id = .ok y.id ∧ (s.marked (.account y.by_) (.imported y.id)).isSome = false := by
  let mark (y : Imported) : Topic × Mark := (.account y.by_, .imported y.id)
  have once := once_in_run run (fun x => x.did.loaded.imports.map mark) (fun x m hm => ?_)
    (fun {c s tx a} h => ⟨?_, fun m hm => ?_⟩) (fun {c s tx a} h m hm => ?_)
  · have flat : ∀ xs : List Step, (xs.flatMap fun x => x.did.loaded.imports.map mark) = (importedIn xs).map mark := fun xs => by simp [importedIn, List.map_flatMap]
    rw [flat] at once
    have named : ∀ y ∈ importedIn txs, y.carried.id = .ok y.id := by
      clear once flat
      induction run with
      | nil => simp [importedIn]
      | step accepted _ _ ih =>
        intro y hy
        rcases List.mem_append.mp (by simpa only [importedIn, List.flatMap_cons] using hy) with here | later
        · exact ((imports_read accepted).2.2 y here).1
        · exact ih y later
    refine ⟨List.pairwise_map.mpr ((List.pairwise_map.mp once.1).imp_of_mem fun {p q} hp hq ne same => ne ?_), fun y hy =>
      ⟨named y hy, once.2 _ (List.mem_map_of_mem hy)⟩⟩
    obtain ⟨by_, key⟩ := Prod.mk.inj same
    have one := named p hp
    have other := named q hq
    simp only [LedgerImport.id, key] at one other
    simp only [mark]
    rw [by_, Except.ok.inj (one.symm.trans other)]
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hm; rfl
  · have one := (syntax_ok (accepted_stages h).syntaxOk).formed.2.2.2.1
    rw [← (imports_read h).2.1] at one
    refine List.pairwise_map.mpr ((List.pairwise_map.mp one).imp fun ne e => ne ?_)
    simp only [mark, Prod.mk.injEq, Mark.imported.injEq] at e
    exact e.2
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
    have := ((imports_read h).2.2 y hy).2.2.2
    simp [mark, this]
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
    exact ⟨_, by simp only [marksOf, List.mem_append]; exact .inl (.inr (List.mem_map_of_mem hy))⟩

end ChronologLedger

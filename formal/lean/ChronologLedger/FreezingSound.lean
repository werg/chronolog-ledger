import ChronologLedger.Review
import ChronologLedger.SupplyHistory

/-!
# What freezing does, and what it can't do (Spec 13 §6, Spec 03 §2.2 and §6)

What somebody frozen has of an asset doesn't get less (`frozen_keeps`) and stays free of terms (`frozen_stays`), so the freezer can't take it either.
Only the asset's freezer freezes and releases (`frozen_by_freezer`), and an asset whose id says that there is none is never frozen for anybody (`frozen_is_marked`).
-/

namespace ChronologLedger

/-- A name for somebody is read back as it was. -/
theorem principalOf_placeOf {p : PrincipalId} (size : p.size = 32) : principalOf (placeOf p) = p := by
  refine placeOf_inj (bigEndian_size _ _) size ?_
  have := fromBigEndian_lt size
  simp only [placeOf, principalOf, Nat.add_sub_cancel, fromBigEndian_bigEndian, Nat.mod_eq_of_lt this]

private theorem written {xs : List (AccountKey × Option Frozen)} : ∀ {old : FrozenRows} {k : AccountKey}, look (xs.foldl writeFrozen old) k ≠ look old k → ∃ x ∈ xs, x.1 = k := by
  induction xs with
  | nil => intro _ _ ne; exact absurd rfl ne
  | cons x xs ih =>
    intro old k ne
    by_cases e : x.1 = k
    · exact ⟨x, List.mem_cons_self, e⟩
    · have same : look (writeFrozen old x) k = look old k := by
        unfold writeFrozen
        split
        · rw [look_put, ite_eq_right e]
        · rw [look_filter, ite_eq_right e]
      obtain ⟨y, hy, is⟩ := ih (old := writeFrozen old x) (by rw [same]; exact ne)
      exact ⟨y, List.mem_cons_of_mem _ hy, is⟩

section
variable {c : BatchContext} {s : LedgerState} {e : Entry} {a : Accepted} (h : transition c s e = .accepted a)
include h

private theorem freeze_settled : checkFrozen s.frozen e.deal e.own a.loaded.rows a.settled.takes (c.effectiveTimeMs / 86400000) = .ok () ∧
    collect (settleFreeze s.frozen (s.ledgered e.deal).definitions (decides e.deal a.heard) c.effectiveTimeMs) e.own.freezes = .ok a.settled.frozen := by
  have settled := (accepted_stages h).settleOk
  simp only [settleStage, bind_ok, Except.ok.injEq] at settled
  obtain ⟨_, _, _, _, _, _, _, checked, _, frozen, eq⟩ := settled
  rw [← eq]
  exact ⟨checked, frozen⟩

private theorem accepted_sized_own : SizedOwn e.own := by
  have back := (syntax_ok (accepted_stages h).syntaxOk).reads.2
  unfold readsBackOwn at back
  split at back
  · split at back
    · rename_i bytes _ o read
      simp only [decide_eq_true_eq] at back
      subst back
      unfold decodeAs at read
      split at read
      · exact read_sized_own read
      · cases read
    · cases back
  · cases back

/-- **Whatever is taken from a frozen holder stays with them, free of terms**, but for what they had already given out of their hands. -/
theorem frozen_stays {t : Go} (ht : t ∈ a.settled.takes) {x : RowSource} {r : Rows.Row} (from_ : e.deal.sources[t.row]? = some x) (there : x.supply? = none)
    (row : a.loaded.rows[t.row]? = some r) (can : canFreeze (holderOf r).2 = true) (is : (look s.frozen (holderOf r)).isSome = true)
    (loose : ¬isBound (c.effectiveTimeMs / 86400000) r) : staysWith (holderOf r) t := by
  have each_ := each_ok.mp (freeze_settled h).1 ((x, r), t.row)
    (List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_zip_eq_some, from_, row]))
  simp only [checkFrozenRow, there, can, Option.isSome_none, Bool.false_eq_true, false_or, Bool.true_eq_false] at each_
  split at each_
  · rename_i free
    exact free.elim (absurd · loose) (· t ht rfl)
  · simp only [bind_ok, require_ok] at each_
    obtain ⟨_, _, none⟩ := each_
    rw [Option.isNone_iff_eq_none] at none; rw [none] at is; cases is

/-- **What a frozen account has doesn't get less.** -/
theorem frozen_keeps (good : Good s) {k : AccountKey} (can : canFreeze k.2 = true) (is : (look s.frozen k).isSome = true) :
    balanceOf s.accounts k ≤ balanceOf a.next.accounts k := by
  have moved := (accounts_exact (carried h) good k).1
  dsimp only [Entry.toBookTx] at moved
  have d := carried_deals (carried h)
  suffices back : takenOut e.deal.sources a.settled.takes k ≤ paidIn a.loaded.rows a.settled.takes k by omega
  have one : ∀ t ∈ a.settled.takes, paidInto (t.drawn e.deal.sources) k ≤ paidInto (t.credits a.loaded.rows) k := by
    intro t ht
    unfold Go.drawn
    split
    · rename_i j from_
      by_cases eq : j = k
      · subst eq
        have sized := (accepted_sized (carried h)).sources _ (List.mem_of_getElem? from_)
        obtain ⟨r, row, load⟩ := d.rests.row from_
        simp only [loadRow, Except.ok.injEq] at load
        have holder : holderOf r = j := by
          rw [← load]
          exact Prod.ext (principalOf_placeOf sized.1) (Review.resourceOf_assetOf sized.2)
        have free : ¬isBound (c.effectiveTimeMs / 86400000) r := by rw [← load]; simp [isBound, Rows.plain]
        obtain ⟨to_, laid⟩ := frozen_stays h ht from_ rfl row (holder ▸ can) (holder ▸ is) free
        rw [holder] at to_
        have what : resourceOf r.what = j.2 := congrArg Prod.snd holder
        simp [Go.credits, row, laid, to_, what, paidInto]
      · simp [paidInto, eq]
    · exact Nat.zero_le _
  have all_ : ∀ ts : List Go, (∀ t ∈ ts, paidInto (t.drawn e.deal.sources) k ≤ paidInto (t.credits a.loaded.rows) k) →
      takenOut e.deal.sources ts k ≤ paidIn a.loaded.rows ts k := by
    intro ts
    induction ts with
    | nil => intro _; exact Nat.le_refl _
    | cons t ts ih =>
      intro each_
      have := each_ t List.mem_cons_self
      have := ih fun u hu => each_ u (List.mem_cons_of_mem _ hu)
      simp only [takenOut, paidIn, List.flatMap_cons, Review.paidInto_append] at *
      omega
  exact all_ _ one

private theorem frozen_changes {k : AccountKey} (new : look a.next.frozen k ≠ look s.frozen k) :
    ∃ f ∈ e.own.freezes, f.key = k ∧ ∃ d who, a.next.definition? f.of_.resourceId = some d ∧ d.freezer = some who ∧ decides e.deal a.heard who = true := by
  have next : a.next.frozen = a.settled.frozen.foldl writeFrozen s.frozen := by rw [(accepted_stages h).nextIs]; rfl
  obtain ⟨x, hx, is⟩ := written (next ▸ new)
  obtain ⟨f, hf, ok⟩ := collect_mem (freeze_settled h).2 hx
  simp only [settleFreeze, bind_ok] at ok
  obtain ⟨d, supply, ok⟩ := ok
  split at ok
  · cases ok
  · rename_i who freezer
    simp only [bind_ok, require_ok, Except.ok.injEq] at ok
    obtain ⟨_, says, _, _, eq⟩ := ok
    refine ⟨f, hf, by rw [← is, ← eq], d, who, ?_, freezer, says⟩
    rw [definition_next (carried h)]
    unfold checkSupply at supply
    split at supply
    · cases supply
    · rename_i d' known
      simp only [bind_ok, Except.ok.injEq] at supply
      obtain ⟨_, _, rfl⟩ := supply
      exact known

/-- **Only the asset's freezer freezes and releases**, by their signature or by the answer of a program that decides about all of the transition. -/
theorem frozen_by_freezer {k : AccountKey} (new : look a.next.frozen k ≠ look s.frozen k) :
    ∃ f ∈ e.own.freezes, f.key = k ∧ ∃ d who, a.next.definition? f.of_.resourceId = some d ∧ d.freezer = some who ∧
      (Agreed c s (e.toBookTx a.prepared.ownDigest) a who ∨ ∃ x ∈ a.heard, x.contract.id = who ∧ Says c (e.toBookTx a.prepared.ownDigest) a x ∧ x.said.agrees = .deal) := by
  obtain ⟨f, hf, key, d, who, known, freezer, says⟩ := frozen_changes h new
  refine ⟨f, hf, key, d, who, known, freezer, ?_⟩
  rcases of_decide_eq_true says with signs | ⟨x, hx, is, once⟩
  · exact .inl (signers_signed (carried h) _ signs)
  · exact .inr ⟨x, hx, is, (answered_by_its_program (carried h) hx).1, once⟩

/-- **What nobody can freeze, its id says**: whether somebody is frozen changes only for what has the mark. -/
theorem frozen_is_marked {k : AccountKey} (new : look a.next.frozen k ≠ look s.frozen k) : canFreeze k.2 = true := by
  obtain ⟨f, hf, rfl, d, who, known, freezer, _⟩ := frozen_changes h new
  have long := (accepted_sized_own h).freezes f hf
  have is : d.resourceId = f.of_.resourceId := by
    rw [LedgerState.definition?] at known
    simpa using List.find?_some known
  have marked : canFreeze f.of_.resourceId = true := by
    rw [← is] at long ⊢
    unfold ResourceDescriptor.resourceId at long ⊢
    split at long
    · rw [canFreeze_marked _ _ ((markedId_size _ _).symm.trans long), freezer]
      rfl
    · cases long
  show canFreeze f.of_.what = true
  unfold SupplyOf.what
  split
  · exact marked
  · rw [unitId, canFreeze_marked _ _ (by unfold prefixedHash; exact sha256_size _), marked]
end

end ChronologLedger

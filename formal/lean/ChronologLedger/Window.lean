import ChronologLedger.Review

/-!
# What a whole history can take from somebody whose key only the approval window uses

`Review.lean` speaks of one transition. Here is what it comes to over any history, made by anybody: other people, their programs, and the page that asks.
**All that ever leaves somebody is at most what the window showed them in what they said yes to, each yes counted once** (`never_more_than_shown`).
-/

namespace ChronologLedger
namespace Window

open Review

/-- What somebody said yes to: a deal by the name that is signed, and the lines that they saw. -/
structure Yes where
  id : Digest32
  deal : Deal
  own : Digest32
  lines : List Line

/-- The window works: it names just this deal, and the lines are those of its signers' gives. -/
def Yes.Right (v : Yes) : Prop := txId v.deal v.own = .ok v.id ∧ Review.lines v.deal.sources v.deal.gives = some v.lines

/-- Whether somebody's key was used for a step: for the deal itself, or for the entry that it stands in. -/
def Used (who : PrincipalId) (x : Step) : Prop :=
  agreedBy x.context x.tx.signatures (sigPayload x.tx.deal.logId x.tx.deal.domainId x.did.prepared.id) who

/-- **All that is asked of the window and the key**, over the steps `txs`. -/
structure OnlyWindow (who : PrincipalId) (yes : List Yes) (txs : List Step) : Prop where
  /-- The window shows what it signs. -/
  right : ∀ v ∈ yes, v.Right
  /-- The key signs nothing but that, and nobody signs without it. -/
  signs : ∀ x ∈ txs, Used who x → ∃ v ∈ yes, v.id = x.did.prepared.id
  /-- None of these transitions has the name of another. -/
  apart : ∀ x ∈ txs, ∀ v ∈ yes, v.id = x.did.prepared.id → v.deal = x.tx.deal
  /-- It is a key: no thing has its name. -/
  key : ∀ x ∈ txs, who ∉ x.did.loaded.contracts.map (·.id)

theorem OnlyWindow.rest {who : PrincipalId} {yes : List Yes} {x : Step} {txs : List Step} (h : OnlyWindow who yes (x :: txs)) : OnlyWindow who yes txs :=
  ⟨h.right, fun y m => h.signs y (List.mem_cons_of_mem _ m), fun y m => h.apart y (List.mem_cons_of_mem _ m), fun y m => h.key y (List.mem_cons_of_mem _ m)⟩

/-- What was carried out is marked. -/
theorem done_next {c : BatchContext} {s : LedgerState} {tx : BookTx} {a : Accepted} (h : Carried c s tx a) : a.next.done tx.deal.once := by
  have st := h
  have mem : (tx.deal.once.mark.1, tx.deal.once.mark.2, ({ txId := a.prepared.id } : Marked)) ∈ marksOf tx.deal a.prepared.id a.settled := by
    simp only [marksOf, List.mem_append]; exact .inr (List.mem_singleton.mpr rfl)
  cases u : tx.deal.once.until_ with
  | none =>
    have kept : tx.deal.once.mark.2.half = none := by simpa [Once.mark, Mark.half, Once.until_] using u
    rw [LedgerState.done, st.nextIs]
    exact (marked_next _ kept).mpr (.inl ⟨_, mem⟩)
  | some n =>
    have half : tx.deal.once.mark.2.half = some (decide (n / oncePeriod % 2 = 1), n / oncePeriod) := by
      simp only [Once.mark, Mark.half]; rw [show untilMinute tx.deal.once.id = some n from u]; rfl
    obtain ⟨s', same, e⟩ := timed_next (s := s) (d := tx.deal) (p := a.prepared) (a := a.loaded) (x := a.settled)
    simp only [LedgerState.done, LedgerState.marked, half, st.nextIs]
    rw [e]
    simp only [LedgerState.mark, half, look_put, ↓reduceIte, Option.bind_some, Option.isSome_some]

/-- No later step carries out the same. -/
theorem once_ {c : BatchContext} {s t : LedgerState} {tx : BookTx} {a : Accepted} {txs : List Step} {ms : Nat} (h : Carried c s tx a) (run : BookRun a.next txs t)
    (timely : Timely s ms) (later : ms ≤ c.effectiveTimeMs) (forward : Forward c.effectiveTimeMs txs) : ∀ x ∈ txs, x.tx.deal.once ≠ tx.deal.once := by
  have done_ := done_next h
  cases u : tx.deal.once.until_ with
  | some n => exact once_until u run (timely_next h timely later) forward (.inl done_)
  | none => intro x hx e; exact (carried_out_once run).2 x hx (e ▸ u) (e ▸ done_)

/-- One step: no more leaves than the lines say. -/
theorem step_leaves {c : BatchContext} {s : LedgerState} {tx : BookTx} {a : Accepted} (h : Carried c s tx a) (good : Good s) {who : PrincipalId}
    (key : who ∉ a.loaded.contracts.map (·.id)) (r : ResourceId) :
    balanceOf s.accounts (who, r) ≤ balanceOf a.next.accounts (who, r) + takenOut tx.deal.sources tx.deal.gives (who, r) := by
  have exact_ := (accounts_exact h good (who, r)).1
  have both : ∀ gs hs k, takenOut tx.deal.sources (gs ++ hs) k = takenOut tx.deal.sources gs k + takenOut tx.deal.sources hs k := by
    intro gs hs k; simp only [takenOut, List.flatMap_append, paidInto_append]
  rw [h.gives, both, nothing_by_things h key r] at exact_
  omega

/-- Without the key's word nothing leaves. -/
theorem unsigned_leaves {c : BatchContext} {s : LedgerState} {tx : BookTx} {a : Accepted} (h : Carried c s tx a) {who : PrincipalId}
    (no : who ∉ tx.deal.signers) (r : ResourceId) : takenOut tx.deal.sources tx.deal.gives (who, r) = 0 := by
  refine sum_zero fun p hp => ite_eq_right fun e => ?_
  obtain ⟨g, hg, hp⟩ := List.mem_flatMap.mp hp
  unfold Give.drawn at hp
  split at hp
  · rename_i j is
    rw [List.mem_singleton] at hp; subst hp
    simp only at e; subst e
    have may := h.reads.leave g hg
    simp only [checkGiver, is, require_ok] at may
    exact no may
  · cases hp

/-- **Never more than was shown.** Over any history, whoever wrote its transitions and whatever programs answered, a key's balance falls by at most the sum of what the
    window showed as leaving it, over all that its person said yes to, each once. -/
theorem never_more_than_shown {who : PrincipalId} (r : ResourceId) : ∀ {txs : List Step} {s t : LedgerState} {ms : Nat} {yes : List Yes}, BookRun s txs t → Good s → Timely s ms →
    Forward ms txs → OnlyWindow who yes txs → balanceOf s.accounts (who, r) ≤ balanceOf t.accounts (who, r) + (yes.map fun v => leaves (who, r) v.lines).sum
  | [], _, _, _, _, .nil _, _, _, _, _ => Nat.le_add_right _ _
  | ⟨c, tx, a⟩ :: rest, s, t, ms, yes, .step accepted apart more, good, timely, ⟨later, forward⟩, only => by
    have one := step_leaves accepted good (only.key _ List.mem_cons_self) r
    have next := good_next good accepted apart
    have timely' := timely_next accepted timely later
    by_cases signs : who ∈ tx.deal.signers
    · have home := (transition_stays_home accepted).1
      have used : Used who ⟨c, tx, a⟩ := by
        have := signers_signed accepted who signs
        simpa only [Used, Agreed, home.1, home.2] using this
      obtain ⟨v, hv, id⟩ := only.signs _ List.mem_cons_self used
      have deal := only.apart _ List.mem_cons_self v hv id
      obtain ⟨before, after, rfl⟩ := List.append_of_mem hv
      have fewer : ∀ {w}, w ∈ before ++ after → w ∈ before ++ v :: after := fun m => by
        rcases List.mem_append.mp m with m | m
        · exact List.mem_append_left _ m
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ m)
      have again := once_ accepted more timely later forward
      have less : OnlyWindow who (before ++ after) rest := by
        refine ⟨fun w m => only.right w (fewer m), fun x hx u => ?_, fun x hx w m => only.rest.apart x hx w (fewer m), only.rest.key⟩
        obtain ⟨w, hw, id'⟩ := only.rest.signs x hx u
        rcases List.mem_append.mp hw with m | m
        · exact ⟨w, List.mem_append_left _ m, id'⟩
        · rcases List.mem_cons.mp m with rfl | m
          · have := only.rest.apart x hx w hv id'
            exact absurd (congrArg Deal.once (this.symm.trans deal)) (again x hx)
          · exact ⟨w, List.mem_append_right _ m, id'⟩
      have ih := never_more_than_shown r more next timely' forward less
      have shown := (only.right v hv).2
      rw [deal] at shown
      rw [← leaves_is _ shown] at one
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
      omega
    · rw [unsigned_leaves accepted signs r] at one
      have ih := never_more_than_shown r more next timely' forward only.rest
      omega

/-- What a step took from an account: all that was given from it, by the deal and by whatever its programs answered. -/
def took (x : Step) (k : AccountKey) : Nat := takenOut x.tx.deal.sources x.did.settled.gives k

/-- **What is asked where a program speaks for the account**, as for somebody's account under `account`: whatever a step that is `theirs`, such as one that their key
    signed, takes from it, it takes in a transaction that they said yes to, and no more than that yes came to (`most`). Nothing is asked of any other step, nor of
    one that takes nothing from this account. -/
structure Heeds {V : Type} (theirs : Step → Prop) (k : AccountKey) (id : V → Digest32) (deal : V → Deal) (most : V → Nat) (yes : List V) (txs : List Step) : Prop where
  only : ∀ x ∈ txs, theirs x → 0 < took x k → ∃ v ∈ yes, id v = x.did.prepared.id ∧ deal v = x.tx.deal ∧ took x k ≤ most v

/-- **No more than each yes came to, each counted once, and what was let go without them.** Over any history such an account falls by at most the sum over all that its
    person said yes to, and what the steps that aren't theirs took, such as by a right that they gave: what was carried out once is never carried out again
    (`once_`), so no yes is counted twice. -/
theorem never_more_than_said {V : Type} {theirs : Step → Prop} [DecidablePred theirs] {k : AccountKey} {id : V → Digest32} {deal : V → Deal} {most : V → Nat} :
    ∀ {txs : List Step} {s t : LedgerState} {ms : Nat} {yes : List V}, BookRun s txs t → Good s → Timely s ms → Forward ms txs → Heeds theirs k id deal most yes txs →
      balanceOf s.accounts k ≤ balanceOf t.accounts k + (yes.map most).sum + (txs.map fun x => if theirs x then 0 else took x k).sum
  | [], _, _, _, _, .nil _, _, _, _, _ => by
    simp only [List.map_nil, List.sum_nil, Nat.add_zero]
    exact Nat.le_add_right _ _
  | ⟨c, tx, a⟩ :: rest, s, t, ms, yes, .step accepted apart more, good, timely, ⟨later, forward⟩, heeds => by
    have exact_ := (accounts_exact accepted good k).1
    have one : balanceOf s.accounts k ≤ balanceOf a.next.accounts k + took ⟨c, tx, a⟩ k := by
      simp only [took]
      omega
    have next := good_next good accepted apart
    have timely' := timely_next accepted timely later
    have rest_ : Heeds theirs k id deal most yes rest := ⟨fun x hx => heeds.only x (List.mem_cons_of_mem _ hx)⟩
    simp only [List.map_cons, List.sum_cons]
    by_cases mine : theirs ⟨c, tx, a⟩ ∧ 0 < took ⟨c, tx, a⟩ k
    · obtain ⟨v, hv, _, is, fits⟩ := heeds.only _ List.mem_cons_self mine.1 mine.2
      obtain ⟨before, after, rfl⟩ := List.append_of_mem hv
      have again := once_ accepted more timely later forward
      have less : Heeds theirs k id deal most (before ++ after) rest := by
        refine ⟨fun x hx u m => ?_⟩
        obtain ⟨w, hw, name, same, fits'⟩ := rest_.only x hx u m
        rcases List.mem_append.mp hw with m | m
        · exact ⟨w, List.mem_append_left _ m, name, same, fits'⟩
        · rcases List.mem_cons.mp m with rfl | m
          · exact absurd (congrArg Deal.once (same.symm.trans is)) (again x hx)
          · exact ⟨w, List.mem_append_right _ m, name, same, fits'⟩
      have ih := never_more_than_said more next timely' forward less
      rw [ite_eq_left mine.1]
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
      omega
    · have ih := never_more_than_said more next timely' forward rest_
      by_cases is : theirs ⟨c, tx, a⟩
      · have nothing : took ⟨c, tx, a⟩ k = 0 := Nat.eq_zero_of_not_pos fun h => mine ⟨is, h⟩
        rw [ite_eq_left is]
        omega
      · rw [ite_eq_right is]
        omega

/-- **Ask spend ceilings hold across any history (Spec 18 §6):** in every step of a run, any heard ask
    that declared `maxGives = some caps` moved at most `capOf caps asset` of any asset `asset`,
    whatever its Wasm program returned. -/
theorem ask_gives_bounded_run {s t : LedgerState} {txs : List Step} (run : BookRun s txs t) :
    ∀ st ∈ txs, ∀ x ∈ st.did.heard, ∀ caps, x.contract.ask.maxGives = some caps →
      ∀ asset : Strike.Asset, askMoved st.did.loaded.lots x.said.gives asset ≤ capOf caps asset := by
  induction run with
  | nil => intro _ h; cases h
  | step accepted _ _ ih =>
    intro st hst x hx caps hc asset
    rcases List.mem_cons.mp hst with rfl | hst
    · exact Review.ask_gives_bounded_step accepted hx hc asset
    · exact ih st hst x hx caps hc asset

private theorem sum_nodup_at_most_one {α : Type} (p : α → PrincipalId) (f : α → Nat) (target : PrincipalId) (bound : Nat) :
    ∀ (xs : List α), (xs.map p).Nodup → (∀ x ∈ xs, p x ≠ target → f x = 0) → (∀ x ∈ xs, p x = target → f x ≤ bound) →
      (xs.map f).sum ≤ bound
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, nd, h0, hle => by
    simp only [List.map_cons, List.nodup_cons, List.sum_cons] at nd ⊢
    by_cases heq : p x = target
    · have restZero : (xs.map f).sum = 0 := sum_zero fun y hy =>
        h0 y (List.mem_cons_of_mem _ hy) fun eq => nd.1 (List.mem_map.mpr ⟨y, hy, eq.trans heq.symm⟩)
      have hx := hle x List.mem_cons_self heq
      omega
    · have hx := h0 x List.mem_cons_self heq
      have ih := sum_nodup_at_most_one p f target bound xs nd.2 (fun y hy => h0 y (List.mem_cons_of_mem _ hy)) (fun y hy => hle y (List.mem_cons_of_mem _ hy))
      omega

private theorem takenOut_flatMap {α : Type} (sources : List Source) (f : α → List Give) (k : AccountKey) :
    ∀ (xs : List α), takenOut sources (xs.flatMap f) k = (xs.map fun x => takenOut sources (f x) k).sum
  | [] => rfl
  | x :: xs => by
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    have split_ : takenOut sources (f x ++ xs.flatMap f) k = takenOut sources (f x) k + takenOut sources (xs.flatMap f) k := by
      simp only [takenOut, List.flatMap_append, paidInto_append]
    rw [split_, takenOut_flatMap sources f k xs]

private theorem takenOut_le_askMoved {c : BatchContext} {s : LedgerState} {tx : BookTx} {a : Accepted} (h : Carried c s tx a)
    (mine : PrincipalId) (asset : ResourceId) :
    ∀ (gs : List Give), takenOut tx.deal.sources gs (mine, asset) ≤ askMoved a.loaded.lots gs (assetOf asset)
  | [] => Nat.le_refl _
  | g :: gs => by
    have ih := takenOut_le_askMoved h mine asset gs
    have split_ : takenOut tx.deal.sources (g :: gs) (mine, asset) = paidInto (g.drawn tx.deal.sources) (mine, asset) + takenOut tx.deal.sources gs (mine, asset) := by
      simp only [takenOut, List.flatMap_cons, paidInto_append]
    rw [split_]
    unfold askMoved at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    suffices paidInto (g.drawn tx.deal.sources) (mine, asset) ≤ (match a.loaded.lots[g.from_]? with | some q => if q.what = assetOf asset then g.amount.val else 0 | none => 0) from Nat.add_le_add this ih
    unfold Give.drawn
    cases hs : tx.deal.sources[g.from_]? with
    | none => simp [paidInto]
    | some src =>
      cases src with
      | supply _ => simp [paidInto]
      | account k =>
        simp only [paidInto, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        by_cases hk : k = (mine, asset)
        · subst hk
          obtain ⟨q, hq, load⟩ := (carried_deals h).rests.lot hs
          simp only [loadSource, Except.ok.injEq] at load
          subst load
          simp [hq]
        · simp [hk]

/-- **Book-enforced account spend bound without trusting the account contract (`Obeys` eliminated for capped asks):**
    in any accepted step where the deal has no direct key `gives` (`tx.deal.gives = []`) and every ask for `mine`
    declares `maxGives = some caps` with `capOf caps (assetOf asset) ≤ bound`, the step takes at most `bound`
    of `(mine, asset)` from `mine`, whatever Wasm program `mine` runs. -/
theorem took_bounded_by_maxGives {c : BatchContext} {s : LedgerState} {tx : BookTx} {a : Accepted} (h : Carried c s tx a)
    {mine : PrincipalId} {asset : ResourceId} {bound : Nat} (noDirect : tx.deal.gives = [])
    (capped : ∀ ask ∈ tx.deal.asks, ask.at_ = mine → ∃ caps, ask.maxGives = some caps ∧ capOf caps (assetOf asset) ≤ bound) :
    took ⟨c, tx, a⟩ (mine, asset) ≤ bound := by
  have contract_ask : ∀ (i : Nat) (t : Contract), a.loaded.contracts[i]? = some t → tx.deal.asks[i]? = some t.ask ∧ t.id = t.ask.at_ := by
    intro i t ht
    have lenC := collect_length h.reads.contracts
    have ilt : i < (tx.deal.asks.zip a.prepared.brings).length := lenC ▸ (List.getElem?_eq_some_iff.mp ht).1
    obtain ⟨ab, hab⟩ : ∃ ab, (tx.deal.asks.zip a.prepared.brings)[i]? = some ab := ⟨_, List.getElem?_eq_getElem ilt⟩
    obtain ⟨t', ht', ok⟩ := collect_get h.reads.contracts hab
    cases ht.symm.trans ht'
    obtain ⟨hask, _⟩ := List.getElem?_zip_eq_some.mp hab
    simp only [readContract, Except.ok.injEq] at ok
    subst ok
    exact ⟨hask, rfl⟩
  have heard_nodup : (a.heard.map (·.contract.id)).Nodup := by
    have asks_nd : (tx.deal.asks.map (·.at_)).Nodup := by
      have shapes := h.opened.asks
      simp only [checkAskShapes, require_ok] at shapes
      exact shapes.2.1
    have eq_map : a.heard.map (·.contract.id) = (tx.deal.asks.take a.heard.length).map (·.at_) := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_take]
      by_cases hi : i < a.heard.length
      · simp only [hi, ↓reduceIte]
        obtain ⟨x, hx⟩ : ∃ x, a.heard[i]? = some x := ⟨_, List.getElem?_eq_getElem hi⟩
        obtain ⟨t, _, ht, _, hears⟩ := (ask_ok h).2 i x hx
        obtain ⟨hask, hid⟩ := contract_ask i t ht
        rw [hx, hask, Option.map_some, Option.map_some, hears.contract, hid]
      · simp [hi]
    rw [eq_map]
    exact asks_nd.sublist ((List.take_sublist _ _).map _)
  unfold took
  rw [h.gives, noDirect, List.nil_append, takenOut_flatMap]
  refine sum_nodup_at_most_one (·.contract.id) (fun x => takenOut tx.deal.sources x.said.gives (mine, asset)) mine bound a.heard heard_nodup ?_ ?_
  · intro x hx hne
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨t, _, _, _, hears⟩ := (ask_ok h).2 i x hi
    refine sum_zero fun p hp => ite_eq_right fun e => ?_
    obtain ⟨g, hg, hp⟩ := List.mem_flatMap.mp hp
    unfold Give.drawn at hp
    split at hp
    · rename_i j is
      rw [List.mem_singleton] at hp; subst hp
      simp only at e; subst e
      have al := hearGive_ok (hearGives_each hears.gives g hg)
      obtain ⟨src, at_, own⟩ := al.own
      cases is.symm.trans at_
      simp only [heardFrom, require_ok] at own
      exact hne (by rw [hears.contract]; exact own.symm)
    · cases hp
  · intro x hx heq
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨t, _, ht, _, hears⟩ := (ask_ok h).2 i x hi
    obtain ⟨hask, hid⟩ := contract_ask i t ht
    have hmem : x.contract.ask ∈ tx.deal.asks := hears.contract ▸ List.mem_of_getElem? hask
    have hat : x.contract.ask.at_ = mine := by rw [hears.contract, ← hid, ← hears.contract, heq]
    obtain ⟨caps, hcaps, hbound⟩ := capped x.contract.ask hmem hat
    exact Nat.le_trans (takenOut_le_askMoved h mine asset x.said.gives) (Nat.le_trans (Review.ask_gives_bounded_step h hx hcaps (assetOf asset)) hbound)

end Window
end ChronologLedger

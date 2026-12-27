import ChronologLedger.Review

/-!
# What a whole history can take from somebody whose key only the approval window uses

`Review.lean` speaks of one transition. Here is what it comes to over any history, made by anybody: other people, their programs, and the page that asks. **All that
ever leaves somebody is at most what the window showed them in what they said yes to, each yes counted once** (`never_more_than_shown`).

It joins three parts: the window, which shows lines worked out from the bytes that it then signs; the key, which is used nowhere else; and the ledger. What has to be
true of the first two for it stands in `OnlyWindow`, and is all that has to be. No page, host or program is among it.
-/

namespace ChronologLedger
namespace Window

open Review

/-- What somebody said yes to: a transition by the name that is signed, and the lines that they saw. -/
structure Yes where
  id : Digest32
  body : IntentBody
  look : Look
  lines : List Line
/-- The window works: it names just this body, and the lines are those of its signers' takes. -/
def Yes.Right (v : Yes) : Prop := txId v.body = .ok v.id ∧ Review.lines v.look v.body.sources (v.body.gos v.id) = some v.lines

/-- Whether somebody's key was used for a step: on what it holds, or on the entry around it. -/
def Used (who : PrincipalId) (x : Step) : Prop :=
  (∃ sig, some sig ∈ x.tx.signatures ∧ Signed x.context (sigPayload x.tx.body.logId x.tx.body.domainId x.did.prepared.id) who sig) ∨ x.context.author = some who

/-- **All that is asked of the window and the key**, over the steps `txs`. -/
structure OnlyWindow (who : PrincipalId) (yes : List Yes) (txs : List Step) : Prop where
  /-- The window shows what it signs. -/
  right : ∀ v ∈ yes, v.Right
  /-- The key signs nothing but that, and nobody signs without it. -/
  signs : ∀ x ∈ txs, Used who x → ∃ v ∈ yes, v.id = x.did.prepared.id
  /-- None of these transitions has the name of another. -/
  apart : ∀ x ∈ txs, ∀ v ∈ yes, v.id = x.did.prepared.id → v.body = x.tx.body
  /-- It is a key: no thing has its name. -/
  key : ∀ x ∈ txs, who ∉ x.did.loaded.things.map (·.id)

theorem OnlyWindow.rest {who : PrincipalId} {yes : List Yes} {x : Step} {txs : List Step} (h : OnlyWindow who yes (x :: txs)) : OnlyWindow who yes txs :=
  ⟨h.right, fun y m => h.signs y (List.mem_cons_of_mem _ m), fun y m => h.apart y (List.mem_cons_of_mem _ m), fun y m => h.key y (List.mem_cons_of_mem _ m)⟩

/-- What was carried out is marked. -/
theorem done_next {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : transition c s tx = .accepted a) : a.next.done tx.body.once := by
  have st := accepted_stages h
  have mem : (tx.body.once.mark.1, tx.body.once.mark.2, ({ txId := a.prepared.id } : Marked)) ∈ marksOf tx.body a.prepared.id a.settled := by
    simp only [marksOf, List.mem_append]; exact .inr (List.mem_singleton.mpr rfl)
  cases u : tx.body.once.until_ with
  | none =>
    have kept : tx.body.once.mark.2.half = none := by simpa [Once.mark, Mark.half, Once.until_] using u
    rw [LedgerState.done, st.nextIs]
    exact (marked_next _ kept).mpr (.inl ⟨_, mem⟩)
  | some n =>
    have half : tx.body.once.mark.2.half = some (decide (n / oncePeriod % 2 = 1), n / oncePeriod) := by
      simp only [Once.mark, Mark.half]; rw [show untilMinute tx.body.once.id = some n from u]; rfl
    obtain ⟨s', same, e⟩ := timed_next (s := s) (b := tx.body) (p := a.prepared) (a := a.loaded) (h := a.heard) (x := a.settled)
    simp only [LedgerState.done, LedgerState.marked, half, st.nextIs]
    rw [e]
    simp only [LedgerState.mark, half, look_put, ↓reduceIte, Option.bind_some, Option.isSome_some]

/-- No later step carries out the same. -/
theorem once_ {c : BatchContext} {s t : LedgerState} {tx : TransitionIntent} {a : Accepted} {txs : List Step} {ms : Nat} (h : transition c s tx = .accepted a) (run : Run a.next txs os t)
    (timely : Timely s ms) (later : ms ≤ c.effectiveTimeMs) (forward : Forward c.effectiveTimeMs txs) : ∀ x ∈ txs, x.tx.body.once ≠ tx.body.once := by
  have done_ := done_next h
  cases u : tx.body.once.until_ with
  | some n => exact once_until u run (timely_next h timely later) forward (.inl done_)
  | none => intro x hx e; exact (carried_out_once run).2 x hx (e ▸ u) (e ▸ done_)

/-- One step, where nobody has to know what lies in rows: no more leaves than the lines say. -/
theorem step_leaves {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : transition c s tx = .accepted a) (good : Good s) {who : PrincipalId}
    (key : who ∉ a.loaded.things.map (·.id)) (r : ResourceId) :
    balanceOf s.accounts (who, r) ≤ balanceOf a.next.accounts (who, r) + takenOut tx.body.sources (tx.body.gos a.prepared.id) (who, r) := by
  have exact_ := (accounts_exact h good (who, r)).1
  have both : ∀ gs hs k, takenOut tx.body.sources (gs ++ hs) k = takenOut tx.body.sources gs k + takenOut tx.body.sources hs k := by
    intro gs hs k; simp only [takenOut, List.flatMap_append, paidInto_append]
  rw [takes_split h, both, nothing_by_things h key r] at exact_
  omega

/-- Without the key's word nothing leaves. -/
theorem unsigned_leaves {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : transition c s tx = .accepted a) {who : PrincipalId}
    (no : who ∉ tx.body.signers) (r : ResourceId) : takenOut tx.body.sources (tx.body.gos a.prepared.id) (who, r) = 0 := by
  refine Rows.sum_zero fun p hp => ite_eq_right fun e => ?_
  obtain ⟨g, hg, hp⟩ := List.mem_flatMap.mp hp
  unfold Go.drawn at hp
  split at hp
  · rename_i j is
    rw [List.mem_singleton] at hp; subst hp
    simp only at e; subst e
    have reads := read_ok (accepted_stages h).readOk
    have mem : g ∈ a.settled.takes := by rw [takes_split h]; exact List.mem_append_left _ hg
    have mine := (account_by_owner h mem is).1
    have may := reads.leave g (reads.takes ▸ hg)
    have none_ : g.mints = none := by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
      show mintsOf tx.body.sources _ = none
      unfold mintsOf
      rw [show tx.body.sources[t.1.row]? = some (.balance (who, r)) from is]; rfl
    simp only [checkTake, none_, require_ok] at may
    rw [mine] at may; exact no may
  · cases hp

/-- What was taken from an account for the entries that its owner wrote, or signed that they pay for. -/
abbrev charged (k : AccountKey) (os : List Owed) : Nat := (os.map fun o => if (o.by_, o.asset) = k then o.due else 0).sum

/-- **Never more than was shown.** Over any history, whoever wrote its transitions and whatever programs answered, a key's balance falls by at most the sum of what the
    window showed as leaving it, over all that its person said yes to, each once, and by what was taken for the entries that they wrote or signed for, which is never
    more than they said there (`never_dearer`), and once for each (`agreed_once`). -/
theorem never_more_than_shown {who : PrincipalId} (r : ResourceId) : ∀ {txs : List Step} {os : List Owed} {s t : LedgerState} {ms : Nat} {yes : List Yes}, Run s txs os t → Good s → Timely s ms →
    Forward ms txs → OnlyWindow who yes txs → balanceOf s.accounts (who, r) ≤ balanceOf t.accounts (who, r) + (yes.map fun v => leaves (who, r) v.lines).sum + charged (who, r) os
  | [], _, _, _, _, _, .nil _, _, _, _, _ => Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | _, _, s, _, _, _, .paid o covered more, good, timely, forward, only => by
    have ih := never_more_than_shown r more (good_paid o covered good) timely forward only
    have one := paid_balance (s := s) o covered (who, r)
    simp only [charged, List.map_cons, List.sum_cons] at ih ⊢
    omega
  | ⟨c, tx, a⟩ :: rest, _, s, t, ms, yes, .step accepted apart more, good, timely, ⟨later, forward⟩, only => by
    have one := step_leaves accepted good (only.key _ List.mem_cons_self) r
    have next := good_next good accepted apart
    have timely' := timely_next accepted timely later
    by_cases signs : who ∈ tx.body.signers
    · -- It is one of those they said yes to, and none of the later steps is that one again
      have home := (transition_stays_home accepted).1
      have used : Used who ⟨c, tx, a⟩ := by
        have := signers_signed accepted who signs
        simpa only [Used, Agreed, home.1, home.2] using this
      obtain ⟨v, hv, id⟩ := only.signs _ List.mem_cons_self used
      have body := only.apart _ List.mem_cons_self v hv id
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
            exact absurd (congrArg IntentBody.once (this.symm.trans body)) (again x hx)
          · exact ⟨w, List.mem_append_right _ m, id'⟩
      have ih := never_more_than_shown r more next timely' forward less
      have shown := (only.right v hv).2
      rw [body, show v.id = a.prepared.id from id] at shown
      rw [← leaves_is _ shown] at one
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
      omega
    · rw [unsigned_leaves accepted signs r] at one
      have ih := never_more_than_shown r more next timely' forward only.rest
      omega

/-- **Ask spend ceilings hold across any history (Spec 18 §6):** in every step of a run, any heard ask
    that declared `maxGives = some caps` moved at most `capOf caps asset` of any asset `asset`,
    whatever its Wasm program returned. -/
theorem ask_gives_bounded_run {s t : LedgerState} {txs : List Step} (run : Run s txs os t) :
    ∀ st ∈ txs, ∀ x ∈ st.did.heard, ∀ caps, x.thing.ask.maxGives = some caps →
      ∀ asset : Rows.Asset, askMoved st.did.loaded.rows x.takes asset ≤ capOf caps asset := by
  induction run with
  | nil => intro _ h; cases h
  | paid _ _ _ ih => exact ih
  | step accepted _ _ ih =>
    intro st hst x hx caps hc asset
    rcases List.mem_cons.mp hst with rfl | hst
    · exact Review.ask_gives_bounded_step accepted hx hc asset
    · exact ih st hst x hx caps hc asset

end Window
end ChronologLedger

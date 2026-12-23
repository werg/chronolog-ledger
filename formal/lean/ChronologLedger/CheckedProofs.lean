import ChronologLedger.CheckedRules
import ChronologLedger.VaultProofs

/-!
# A checked vault pays only what the other ledger's rules came to

`docs/specs/07-DISPUTES.md`. Nobody's signature is believed here: for the root of every state a checked
vault goes by, there are transitions by the other ledger's rules that lead to it from where the vault's
founder said it starts (`stood_true`), and every payout is of a row in such a state (`pays_by_the_rules`).

What it rests on:

- `Watched`: of a post whose claim is false, someone asks for a step nobody has evidence for, and strikes the
  post when no answer came, before the post has lain there for `finalMs`. No vault goes by it earlier
  (`stood_in_time`), and each of the two guards sees to that alone (`vault_waits`, `post_waits`). A false
  claim always has such a step (`false_claim`); that the guards let the post be struck is tested, not proved.
- `Fair`: this ledger runs its rules and looks for what a transition says it found; the programs under
  the three references are, and stay, the kit's; no object is named by 32 zero bytes.
- `Judge.Apart`: the hash that names the steps of a claim has no collision among what is hashed in checking the
  evidence somebody has.

A committee of the other ledger appears nowhere, nor does the committee that signed the import a payout uses.
-/

namespace ChronologLedger.Bridge

open CRL
open Disputes

/-- The references a checked vault's programs name. -/
structure Refs where
  notes : Digest32
  posts : Digest32
  vault : Digest32
def Refs.postsProgram (r : Refs) : Program := postsGuard r.notes
def Refs.vaultProgram (r : Refs) : Program := checkedVaultGuard r.notes r.posts

/-! ## Objects over a history -/

section accepted
variable {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}

/-- An object with this id is live, or was used up. -/
def Known (s : LedgerState) (id : Digest32) : Prop := (∃ o ∈ s.objects, o.ref.objectId = id) ∨ s.isConsumed ⟨id, 0⟩
def Dead (s : LedgerState) (id : Digest32) : Prop := (∀ o ∈ s.objects, o.ref.objectId ≠ id) ∧ s.isConsumed ⟨id, 0⟩
/-- Every object began at version 0. -/
def Versions (s : LedgerState) : Prop := ∀ o ∈ s.objects, o.ref.version = 0 ∨ s.isConsumed ⟨o.ref.objectId, 0⟩

theorem consumed_next (h : transition c s tx = .accepted a) (q : ObjectRef) : a.next.isConsumed q ↔ q ∈ tx.body.consumedInputs ∨ s.isConsumed q := by
  rw [(accepted_stages h).nextIs]
  simp [LedgerState.isConsumed, commit]

/-- A live object that is not consumed stays; one that is, is an input. -/
theorem stays_or_input (good : Good s) (h : transition c s tx = .accepted a) {o : VersionedObject} (live : o ∈ s.objects) :
    o ∈ a.next.objects ∨ ∃ i : Nat, a.authorized.loaded.inputs[i]? = some o := by
  by_cases used : o.ref.objectId ∈ tx.body.consumedInputs.map (·.objectId)
  · obtain ⟨r, hr, same⟩ := List.mem_map.mp used
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    obtain ⟨o', ho', read⟩ := collect_get (read_ok (accepted_stages h).readOk).inputs hi
    obtain ⟨live', rfl, _⟩ := input_mem read
    obtain rfl := one_live good live' live same
    exact .inr ⟨i, ho'⟩
  · left
    rw [(accepted_stages h).nextIs]
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨live, by simpa using used⟩)

/-- An object used up has no next version but those the transition makes. -/
theorem not_kept (h : transition c s tx = .accepted a) {i : Nat} {o : VersionedObject} (hi : a.authorized.loaded.inputs[i]? = some o) {o' : VersionedObject}
    (live : o' ∈ a.next.objects) (same : o'.ref.objectId = o.ref.objectId) :
    ∃ (j : Nat) (q : ProposedObject), (a.authorized.loaded.outputs.zip tx.body.proposedOutputs)[j]? = some (o', q) := by
  rw [(accepted_stages h).nextIs] at live
  rcases List.mem_append.mp live with new | old
  · obtain ⟨⟨_, q⟩, mem, rfl⟩ := List.mem_map.mp new
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp mem).1
    exact ⟨j, q, by rw [(outputs_paired h).1]; exact hj⟩
  · have := (List.mem_filter.mp old).2
    simp only [decide_eq_true_eq] at this
    exact absurd (List.mem_map.mpr ⟨_, List.mem_of_getElem? (inputs_live h hi).2, same.symm⟩) this

/-- An input has one next version at most. -/
theorem next_once (h : transition c s tx = .accepted a) {i : Nat} {x y : VersionedObject × ProposedObject} (hx : x ∈ a.authorized.loaded.outputs.zip tx.body.proposedOutputs)
    (hy : y ∈ a.authorized.loaded.outputs.zip tx.body.proposedOutputs) (nx : x.2.identity = .successor i) (ny : y.2.identity = .successor i) : x = y := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hy
  have earlier : ∀ {j k : Nat} {x y : VersionedObject × ProposedObject}, (a.authorized.loaded.outputs.zip tx.body.proposedOutputs)[j]? = some x →
      (a.authorized.loaded.outputs.zip tx.body.proposedOutputs)[k]? = some y → x.2.identity = .successor i → y.2.identity = .successor i → ¬ j < k := by
    intro j k x y hj hk nx ny lt
    rcases output_ref h (o := y.1) (q := y.2) hk with ⟨fresh, _⟩ | ⟨i', _, is, _, _, first⟩
    · exact fresh i ny
    · rw [ny] at is
      cases is
      have hq := (List.getElem?_zip_eq_some.mp (show _ = some (x.1, x.2) from hj)).2
      exact first x.2 (List.mem_of_getElem? (by rw [List.getElem?_take_of_lt lt]; exact hq)) nx
  obtain rfl : j = k := Nat.le_antisymm (Nat.le_of_not_lt (earlier hk hj ny nx)) (Nat.le_of_not_lt (earlier hj hk nx ny))
  exact Option.some.inj (hj.symm.trans hk)

/-- Where a live object comes from: it was there, its id is new, or it is the next version of an input. -/
theorem origin (h : transition c s tx = .accepted a) {o : VersionedObject} (live : o ∈ a.next.objects) :
    o ∈ s.objects ∨ ∃ (j : Nat) (q : ProposedObject), (a.authorized.loaded.outputs.zip tx.body.proposedOutputs)[j]? = some (o, q) ∧
      (((∀ i, q.identity ≠ .successor i) ∧ o.ref.version = 0 ∧ ¬ Known s o.ref.objectId) ∨
        ∃ (i : Nat) (own : VersionedObject), q.identity = .successor i ∧ a.authorized.loaded.inputs[i]? = some own ∧ own ∈ s.objects ∧ o.ref = ⟨own.ref.objectId, own.ref.version + 1⟩) := by
  rcases next_object h live with old | ⟨j, q, hj⟩
  · exact .inl old
  refine .inr ⟨j, q, hj, ?_⟩
  rcases output_ref h hj with ⟨fresh, zero⟩ | ⟨i, own, next, hown, e, _⟩
  · refine .inl ⟨fresh, zero, ?_⟩
    have made := (read_ok (accepted_stages h).readOk).created o (by
      rw [← (outputs_paired h).1]; exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mp hj).1)
    simp only [checkNewOutput, bind_ok, require_ok] at made
    obtain ⟨_, _, new⟩ := made
    obtain ⟨unseen, unused_⟩ := new zero
    rintro (⟨o', live', same⟩ | used)
    · have := List.find?_eq_none.mp unseen o' live'
      simp [same] at this
    · refine unused_ ?_
      have : o.ref = ⟨o.ref.objectId, 0⟩ := by rw [← zero]
      rw [this]
      exact used
  · exact .inr ⟨i, own, next, hown, (inputs_live h hown).1, e⟩

theorem versions_next (versions : Versions s) (h : transition c s tx = .accepted a) : Versions a.next := by
  intro o live
  rcases origin h live with old | ⟨j, q, _, ⟨_, zero, _⟩ | ⟨i, own, _, hown, before, e⟩⟩
  · exact (versions o old).imp id fun used => (consumed_next h _).mpr (.inr used)
  · exact .inl zero
  · refine .inr ((consumed_next h _).mpr ?_)
    rcases versions own before with zero | used
    · refine .inl (List.mem_of_getElem? (?_ : tx.body.consumedInputs[i]? = some ⟨o.ref.objectId, 0⟩))
      rw [(inputs_live h hown).2, e, ← zero]
    · exact .inr (by rw [e]; exact used)

theorem used_up (versions : Versions s) (h : transition c s tx = .accepted a) {i : Nat} {o : VersionedObject} (hi : a.authorized.loaded.inputs[i]? = some o) :
    a.next.isConsumed ⟨o.ref.objectId, 0⟩ := by
  obtain ⟨live, at_⟩ := inputs_live h hi
  refine (consumed_next h _).mpr ((versions o live).imp (fun zero => List.mem_of_getElem? (?_ : tx.body.consumedInputs[i]? = _)) id)
  rw [at_, ← zero]

theorem known_next (good : Good s) (versions : Versions s) (h : transition c s tx = .accepted a) {id : Digest32} (known : Known s id) : Known a.next id := by
  rcases known with ⟨o, live, rfl⟩ | used
  · rcases stays_or_input good h live with stays | ⟨i, hi⟩
    · exact .inl ⟨o, stays, rfl⟩
    · exact .inr (used_up versions h hi)
  · exact .inr ((consumed_next h _).mpr (.inr used))

theorem dead_next (h : transition c s tx = .accepted a) {id : Digest32} (gone : Dead s id) : Dead a.next id := by
  refine ⟨fun o live same => ?_, (consumed_next h _).mpr (.inr gone.2)⟩
  rcases origin h live with old | ⟨j, q, _, ⟨_, _, new⟩ | ⟨i, own, _, _, before, e⟩⟩
  · exact gone.1 o old same
  · exact new (.inr (same ▸ gone.2))
  · exact gone.1 own before (by rw [← same, e])

/-! ## One step of posts and vaults -/

variable {r : Refs}

theorem post_consumed (here : Keeps r.postsProgram r.posts s) (spares : Spares r.postsProgram r.posts a) (h : transition c s tx = .accepted a) {i : Nat} {o : VersionedObject} {p : Post}
    (hi : a.authorized.loaded.inputs[i]? = some o) (is : IsPost r.posts o p) :
    ∃ since, PostSince r.posts o since ∧ PostGoes (seen c s tx a) i r.posts o.ref.objectId p since := by
  obtain ⟨guard, y, dec, isP⟩ := is
  obtain ⟨ctx, τ, sees, dec', ok, res⟩ := consumed_runs here spares h hi guard
  rw [dec] at dec'
  rcases posts_input hi ok res sees with ⟨y', p', since, e, isP', from_, goes⟩ | ⟨y', _, e, _⟩
  · obtain ⟨_, rfl⟩ := variantVal_inj ((Except.ok.inj dec').trans e)
    exact ⟨since, ⟨guard, y, dec, from_⟩, Post.once isP isP' ▸ goes⟩
  · exact absurd (variantVal_inj ((Except.ok.inj dec').trans e)).1 (by decide)

theorem question_consumed (here : Keeps r.postsProgram r.posts s) (spares : Spares r.postsProgram r.posts a) (h : transition c s tx = .accepted a) {i : Nat} {o : VersionedObject} {q : Question}
    (hi : a.authorized.loaded.inputs[i]? = some o) (is : IsQuestion r.posts o q) : QuestionGoes (seen c s tx a) r.posts q := by
  obtain ⟨guard, y, dec, isQ⟩ := is
  obtain ⟨ctx, τ, sees, dec', ok, res⟩ := consumed_runs here spares h hi guard
  rw [dec] at dec'
  rcases posts_input hi ok res sees with ⟨y', _, _, e, _⟩ | ⟨y', q', e, isQ', goes⟩
  · exact absurd (variantVal_inj ((Except.ok.inj dec').trans e)).1 (by decide)
  · obtain ⟨_, rfl⟩ := variantVal_inj ((Except.ok.inj dec').trans e)
    exact Question.once isQ isQ' ▸ goes

/-- A consumed post's next version, if it has one, is the same post. -/
theorem post_goes_on (here : Keeps r.postsProgram r.posts s) (spares : Spares r.postsProgram r.posts a) (h : transition c s tx = .accepted a) {i j : Nat} {own o : VersionedObject}
    {q : ProposedObject} {p : Post} (hi : a.authorized.loaded.inputs[i]? = some own) (is : IsPost r.posts own p)
    (hj : (a.authorized.loaded.outputs.zip tx.body.proposedOutputs)[j]? = some (o, q)) (next : q.identity = .successor i) : IsPost r.posts o p := by
  obtain ⟨_, _, ⟨gone, _⟩ | ⟨gone, _⟩ | ⟨_, x, mem, next', isX⟩⟩ := post_consumed here spares h hi is
  · exact absurd next (gone _ (List.mem_of_getElem? hj))
  · exact absurd next (gone _ (List.mem_of_getElem? hj))
  · obtain rfl : (o, q) = x := next_once h (List.mem_of_getElem? hj) mem next next'
    exact isX

/-- Where a live post comes from: it was there, was made just now, or is the next version of the same post. -/
theorem post_before (here : Keeps r.postsProgram r.posts s) (spares : Spares r.postsProgram r.posts a) (h : transition c s tx = .accepted a) {o : VersionedObject} {p : Post}
    (live : o ∈ a.next.objects) (is : IsPost r.posts o p) :
    o ∈ s.objects ∨ (¬ Known s o.ref.objectId ∧ PostMade (seen c s tx a) r.posts p) ∨ ∃ own ∈ s.objects, own.ref.objectId = o.ref.objectId ∧ IsPost r.posts own p := by
  rcases origin h live with old | ⟨j, q, hj, from_⟩
  · exact .inl old
  refine .inr ?_
  obtain ⟨guard, y, dec, isP⟩ := id is
  obtain ⟨ctx, τ, sees, dec', ok, res⟩ := created_runs here spares h hj guard
  obtain ⟨o', q', at_, made⟩ := posts_output ok res sees
  rw [show (seen c s tx a).loaded.outputs.zip (seen c s tx a).body.proposedOutputs = a.authorized.loaded.outputs.zip tx.body.proposedOutputs from rfl, hj] at at_
  cases at_
  rcases made y (Except.ok.inj (dec'.symm.trans dec)) with ⟨fresh, p', isP', made⟩ | ⟨i', own', next', hown', says⟩
  · rcases from_ with ⟨_, _, new⟩ | ⟨i, _, next, _⟩
    · exact .inl ⟨new, Post.once isP isP' ▸ made⟩
    · exact absurd next (fresh i)
  · rcases from_ with ⟨fresh, _⟩ | ⟨i, own, next, hown, before, e⟩
    · exact absurd next' (fresh i')
    · rw [next] at next'
      cases next'
      obtain rfl : own = own' := Option.some.inj (hown.symm.trans hown')
      obtain ⟨guard', z, decz, _⟩ := says
      obtain ⟨ctx, τ, sees, dec', ok, res⟩ := consumed_runs here spares h hown guard'
      rw [decz] at dec'
      rcases posts_input hown ok res sees with ⟨z', p', _, e', isP', _⟩ | ⟨z', _, e', _⟩
      · obtain ⟨_, rfl⟩ := variantVal_inj ((Except.ok.inj dec').trans e')
        have isOwn : IsPost r.posts own p' := ⟨guard', z, decz, isP'⟩
        obtain ⟨_, _, x, y⟩ := says_once is (post_goes_on here spares h hown isOwn hj next)
        exact .inr ⟨own, before, by rw [e], Post.once x y ▸ isOwn⟩
      · exact absurd (variantVal_inj ((Except.ok.inj dec').trans e')).1 (by decide)

theorem vault_consumed (here : Keeps r.vaultProgram r.vault s) (spares : Spares r.vaultProgram r.vault a) (h : transition c s tx = .accepted a) {i : Nat} {o : VersionedObject} {v : CheckedVault}
    (hi : a.authorized.loaded.inputs[i]? = some o) (is : IsCheckedVault r.vault o v) :
    ∃ (j : Nat) (o' : VersionedObject) (q : ProposedObject) (w : CheckedVault), (a.authorized.loaded.outputs.zip tx.body.proposedOutputs)[j]? = some (o', q) ∧
      q.identity = .successor i ∧ IsCheckedVault r.vault o' w ∧ CheckedMoves (seen c s tx a) r.posts o.ref.objectId v w := by
  obtain ⟨guard, y, dec, isV⟩ := is
  obtain ⟨ctx, τ, sees, dec', ok, res⟩ := consumed_runs here spares h hi guard
  obtain ⟨v', isV', becomes⟩ := checked_input ok res sees (Except.ok.inj (dec'.symm.trans dec))
  obtain rfl := CheckedVault.once isV isV'
  obtain ⟨j, o', q, hj, next, _, _, guard', x, dec, z, w, rfl, isW, moves⟩ := becomes_next h hi becomes guard
  exact ⟨j, o', q, w, hj, next, ⟨guard', z, dec, isW⟩, moves⟩

/-- Where a live vault comes from: it was there, was opened just now and has no state yet, or is the next version of one. -/
theorem checked_before (here : Keeps r.vaultProgram r.vault s) (spares : Spares r.vaultProgram r.vault a) (h : transition c s tx = .accepted a) {o : VersionedObject} {w : CheckedVault}
    (live : o ∈ a.next.objects) (is : IsCheckedVault r.vault o w) :
    o ∈ s.objects ∨ (¬ Known s o.ref.objectId ∧ w.tip = none) ∨ ∃ own ∈ s.objects, own.ref.objectId = o.ref.objectId ∧ ∃ v, IsCheckedVault r.vault own v ∧
      o ∈ a.authorized.loaded.outputs ∧ CheckedMoves (seen c s tx a) r.posts own.ref.objectId v w := by
  rcases origin h live with old | ⟨j, q, hj, from_⟩
  · exact .inl old
  refine .inr ?_
  obtain ⟨guard, y, dec, isW⟩ := id is
  obtain ⟨ctx, τ, sees, dec', ok, res⟩ := created_runs here spares h hj guard
  obtain ⟨o', q', w', at_, isW', made⟩ := checked_output ok res sees (Except.ok.inj (dec'.symm.trans dec))
  rw [show (seen c s tx a).loaded.outputs.zip (seen c s tx a).body.proposedOutputs = a.authorized.loaded.outputs.zip tx.body.proposedOutputs from rfl, hj] at at_
  cases at_
  obtain rfl := CheckedVault.once isW isW'
  rcases made with ⟨fresh, tip⟩ | ⟨i', own', next', hown', says⟩
  · rcases from_ with ⟨_, _, new⟩ | ⟨i, _, next, _⟩
    · exact .inl ⟨new, tip⟩
    · exact absurd next (fresh i)
  · rcases from_ with ⟨fresh, _⟩ | ⟨i, own, next, hown, before, e⟩
    · exact absurd next' (fresh i')
    · rw [next] at next'
      cases next'
      obtain rfl : own = own' := Option.some.inj (hown.symm.trans hown')
      obtain ⟨guard', z, decz, _⟩ := says
      obtain ⟨ctx, τ, sees, dec', ok, res⟩ := consumed_runs here spares h hown guard'
      obtain ⟨v, isV, _⟩ := checked_input ok res sees (Except.ok.inj (dec'.symm.trans decz))
      have isOwn : IsCheckedVault r.vault own v := ⟨guard', z, decz, isV⟩
      obtain ⟨j', o', q', w', hj', next', isO', moves⟩ := vault_consumed here spares h hown isOwn
      have : (o, q) = (o', q') := next_once h (List.mem_of_getElem? hj) (List.mem_of_getElem? hj') next next'
      cases this
      obtain ⟨_, _, x, y⟩ := says_once is isO'
      exact .inr ⟨own, before, by rw [e], v, isOwn, List.mem_of_getElem? (List.getElem?_zip_eq_some.mp hj).1, CheckedVault.once x y ▸ moves⟩

theorem since_once {o : VersionedObject} {n m : Nat} (h : PostSince r.posts o n) (h' : PostSince r.posts o m) : n = m := by
  obtain ⟨_, _, x, y⟩ := says_once h h'
  exact once_field once_nat x y

/-- **The post's own guard keeps vaults off it until its time is up.** If a transition uses up a post and
    writes a vault that goes by it, under whatever guard, then the post has had its whole time, and it is
    neither struck nor shown there: it is gone. The vault's guard is not asked here. -/
theorem post_waits (here : Keeps r.postsProgram r.posts s) (spares : Spares r.postsProgram r.posts a) (h : transition c s tx = .accepted a) {i : Nat} {o : VersionedObject} {p : Post} {since : Nat}
    (hi : a.authorized.loaded.inputs[i]? = some o) (is : IsPost r.posts o p) (from_ : PostSince r.posts o since) (goneBy : GoneBy (seen c s tx a) o.ref.objectId) :
    since + p.terms.finalMs ≤ c.effectiveTimeMs ∧ Gone (seen c s tx a) i := by
  obtain ⟨_, from', goes⟩ := post_consumed here spares h hi is
  cases since_once from_ from'
  cases goes with
  | over gone waited => exact ⟨waited, gone⟩
  | struck _ idle => exact absurd goneBy idle
  | shown idle _ => exact absurd goneBy idle

/-- **The vault's own guard waits too.** Where a vault goes by another state than before, its founder said
    where to begin, or a post is used up that has had its whole time by the vault's terms. The post's guard
    is not asked here. -/
theorem vault_waits (here : Keeps r.vaultProgram r.vault s) (spares : Spares r.vaultProgram r.vault a) (h : transition c s tx = .accepted a) {i : Nat} {o : VersionedObject} {v : CheckedVault}
    (hi : a.authorized.loaded.inputs[i]? = some o) (is : IsCheckedVault r.vault o v) :
    ∃ o' ∈ a.authorized.loaded.outputs, ∃ w, IsCheckedVault r.vault o' w ∧ (w.tip = v.tip ∨ (v.tip = none ∧ v.founder ∈ tx.body.requiredSigners) ∨
      ∃ b ∈ a.authorized.loaded.inputs, ∃ p since S, IsPost r.posts b p ∧ PostSince r.posts b since ∧ p.vault = o.ref.objectId ∧ p.terms = v.terms ∧ since + v.terms.finalMs ≤ c.effectiveTimeMs ∧
        w.tip = some S ∧ S.post = b.ref.objectId ∧ S.root = p.claim.to) := by
  obtain ⟨j, o', q, w, hj, _, isW, moves⟩ := vault_consumed here spares h hi is
  refine ⟨o', List.mem_of_getElem? (List.getElem?_zip_eq_some.mp hj).1, w, isW, ?_⟩
  cases moves with
  | begins S new _ by_ => exact .inr (.inl ⟨new, by_⟩)
  | stands b p S closing since from_ terms waited mem isB about _ _ _ => exact .inr (.inr ⟨b, mem, p, since, _, isB, from_, about, terms, waited, rfl, rfl, rfl⟩)
  | follows => exact .inl rfl
  | closes => exact .inl rfl

/-- What is used up and has no next version is not there any more. -/
theorem used_and_gone (h : transition c s tx = .accepted a) {i : Nat} {o : VersionedObject} (hi : a.authorized.loaded.inputs[i]? = some o) (gone : Gone (seen c s tx a) i) {o' : VersionedObject}
    (live : o' ∈ a.next.objects) (same : o'.ref.objectId = o.ref.objectId) : False := by
  obtain ⟨j, q, hj⟩ := not_kept h hi live same
  rcases output_ref h hj with ⟨fresh, zero⟩ | ⟨i', own, next, hown, e, _⟩
  · have made := (read_ok (accepted_stages h).readOk).created o' (by
      rw [← (outputs_paired h).1]; exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mp hj).1)
    simp only [checkNewOutput, bind_ok, require_ok] at made
    obtain ⟨_, _, new⟩ := made
    have := List.find?_eq_none.mp (new zero).1 o (inputs_live h hi).1
    simp [same] at this
  · have : i' = i := by
      have ids := sortedIds_nodup (syntax_ok (accepted_stages h).syntaxOk).2.1.2.2.2.2.1
      have h1 := (inputs_live h hown).2
      have h2 := (inputs_live h hi).2
      refine (List.Nodup.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.mp h1).1) ids).mp ?_
      rw [List.getElem?_map, List.getElem?_map, h1, h2]
      simp [← same, e]
    exact gone _ (List.mem_of_getElem? hj) (this ▸ next)

/-- **A post struck is gone**, and stays so (`dead_next`): no vault goes by it any more. -/
theorem struck_dead (here : Keeps r.postsProgram r.posts s) (spares : Spares r.postsProgram r.posts a) (versions : Versions s) (h : transition c s tx = .accepted a) {o : VersionedObject} {p : Post}
    (mem : o ∈ a.authorized.loaded.inputs) (is : IsPost r.posts o p)
    (none_ : ∀ x ∈ a.authorized.loaded.outputs.zip tx.body.proposedOutputs, ∀ y, conforms postsDatumTy (variantVal "Post" y) = true → decodeLedgerCbor x.1.datum ≠ .ok (variantVal "Post" y)) :
    Dead a.next o.ref.objectId := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨fun o' live same => used_and_gone h hi (fun x mem next => ?_) live same, used_up versions h hi⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨guard, y, dec, isP⟩ := post_goes_on here spares h hi is (o := x.1) (q := x.2) hj next
  obtain ⟨ctx, τ, sees, dec', ok, res⟩ := created_runs here spares h (o := x.1) (q := x.2) hj guard
  rw [dec] at dec'
  exact none_ _ mem y (Except.ok.inj dec' ▸ ok) dec

end accepted

/-! ## What answers are worth -/

/-- Of this ledger, `x` shows only an object that some of these states held; of others it says nothing here. -/
def Was (log : Digest32) (domain : String) (states : List LedgerState) (x : LedgerImport) : Prop :=
  x.attestation.logId = log → x.attestation.domainId = domain → ∃ o, x.row = .object o ∧ Disputes.Held states o

/-- What an answer to a question about `c` proves. -/
def Settled (j : Judge) (So : LedgerImport → Prop) (c : Claim) : Asks → Prop
  | .data => True
  | .omitted input => Refuses j (fun x yes => yes = true → So x) c.rules c.to c.throughMs input
  | .step i => Shown j So c i

/-- If this is a finding that a step ran, and evidence for it, then somebody came up with that evidence. -/
def Brings (j : Judge) (finding evidence : ByteArray) : Prop :=
  ∀ v c i e, decodeLedgerCbor finding = .ok v → readFinding v = some (.step c i) → j.evidence evidence = some (.step e) → j.known i e

/-- What each step of a run is trusted for. -/
structure Fair (r : Refs) (j : Judge) (x : Step) : Prop where
  posts : Spares r.postsProgram r.posts x.did
  vault : Spares r.vaultProgram r.vault x.did
  /-- This ledger looks for what a transition says it found. -/
  judges : ∀ f, x.context.findings = some f → f.holds = j.holds
  /-- The evidence it brings for a step is among what the judge calls known. -/
  brings : ∀ f, x.context.findings = some f → ∀ p ∈ (findingsOf x.did.statements).zip f.evidence, Brings j p.1 p.2
  named : ∀ o ∈ x.did.authorized.loaded.outputs, o.ref.objectId ≠ CheckedProgram.noPost

theorem answer_settled {j : Judge} {So : LedgerImport → Prop} {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (h : transition c s tx = .accepted a)
    (judges : ∀ f, c.findings = some f → f.holds = j.holds) (brings : ∀ f, c.findings = some f → ∀ p ∈ (findingsOf a.statements).zip f.evidence, Brings j p.1 p.2) (so : ∀ x, isSo s x = true → So x) {claim : Claim} {q : Asks} (answer : Answer (seen c s tx a) claim q) :
    Settled j So claim q := by
  cases q with
  | data => trivial
  | omitted input =>
    obtain ⟨x, mem, type, _, y, dec, h1, h2, h3, h4⟩ := answer
    obtain ⟨_, f, ev, hf, _, holds⟩ := found_itself h mem type
    rw [judges f hf] at holds
    obtain ⟨_, _, _, holds⟩ := holds_refused holds dec h1 h2 h3 h4
    exact refused_by_rules (So := fun x yes => yes = true → So x) so holds
  | step i =>
    obtain ⟨x, mem, type, _, y, dec, h1, h2⟩ := answer
    obtain ⟨_, f, ev, hf, pair, holds⟩ := found_itself h mem type
    rw [judges f hf] at holds
    obtain ⟨e, reads, is, holds⟩ := holds_step holds dec h1 h2
    exact ⟨e, s, brings f hf _ pair _ _ _ _ dec reads is, holds, so⟩

/-! ## Over a history -/

/-- The states of a run so far. -/
def statesOf (first : LedgerState) (done : List Step) : List LedgerState := first :: done.map (·.did.next)
theorem states_next {first t : LedgerState} {done : List Step} {x : Step} (h : t ∈ statesOf first (done ++ [x])) : t ∈ statesOf first done ∨ t = x.did.next := by
  simpa [statesOf, or_assoc] using h
theorem states_more {first : LedgerState} {done more : List Step} : ∀ t ∈ statesOf first done, t ∈ statesOf first (done ++ more) := by
  intro t h
  simp only [statesOf, List.mem_cons, List.map_append, List.mem_append] at h ⊢
  exact h.imp id .inl

/-- In this step a vault goes by the post `id`. -/
def Stands (r : Refs) (x : Step) (id : Digest32) : Prop :=
  ∃ o ∈ x.did.authorized.loaded.outputs, ∃ w S, IsCheckedVault r.vault o w ∧ w.tip = some S ∧ S.post = id

/-- **Someone watches.** It is about time alone, and says nothing of what a vault does. When the time of a post
    is up, `finalMs` after it began to run, and for some step of its claim nobody has evidence, then before that
    time was up someone used up a question that asks for such a step, and not by taking it back. (The guard
    takes such a question only within `askMs`, and has it used up only once the answer is overdue.) -/
def Watched (r : Refs) (j : Judge) (So : LedgerImport → Prop) (done : List Step) (x : Step) : Prop :=
  ∀ o ∈ x.did.authorized.loaded.inputs, ∀ p since, IsPost r.posts o p → PostSince r.posts o since → since + p.terms.finalMs ≤ x.context.effectiveTimeMs →
    (∃ i < p.claim.count, ¬ Shown j So p.claim i) →
    ∃ y ∈ done, y.context.effectiveTimeMs < since + p.terms.finalMs ∧ ∃ b ∈ y.did.authorized.loaded.inputs, ∃ q i, IsQuestion r.posts b q ∧ q.post = o.ref.objectId ∧ q.asks = .step i ∧
      ¬ Shown j So p.claim i ∧ y.context.effectiveTimeMs < q.backMs

/-- The vault `id` had this state from its founder, by no post. -/
def Began (r : Refs) (states : List LedgerState) (id : Digest32) (start : Digest32 × Nat) : Prop :=
  ∃ t ∈ states, ∃ o ∈ t.objects, ∃ v S, IsCheckedVault r.vault o v ∧ o.ref.objectId = id ∧ v.tip = some S ∧ S.post = CheckedProgram.noPost ∧ (S.root, S.clockMs) = start

/-- What a post goes on from, found in some state. -/
def GoesOn (r : Refs) (states : List LedgerState) (p : Post) : Prop :=
  (∃ t ∈ states, ∃ o ∈ t.objects, ∃ v S, Reads o.datum "Vault" (CheckedVault.Is v) ∧ o.ref.objectId = p.vault ∧ v.tip = some S ∧ S.post = p.base ∧
    (S.root, S.clockMs) = (p.claim.start, p.claim.startMs)) ∨
  ∃ t ∈ states, ∃ o ∈ t.objects, ∃ b, IsPost r.posts o b ∧ o.ref.objectId = p.base ∧ (b.claim.to, b.claim.toMs) = (p.claim.start, p.claim.startMs)

structure Inv (r : Refs) (j : Judge) (So : LedgerImport → Prop) (first : LedgerState) (done : List Step) (s : LedgerState) : Prop where
  here : s ∈ statesOf first done
  good : Good s
  versions : Versions s
  postsKept : Keeps r.postsProgram r.posts s
  vaultKept : Keeps r.vaultProgram r.vault s
  self : s.logId = first.logId ∧ s.domainId = first.domainId
  marked : Marked (statesOf first done) s
  known : ∀ t ∈ statesOf first done, ∀ o ∈ t.objects, Known s o.ref.objectId
  named : ∀ t ∈ statesOf first done, ∀ o ∈ t.objects, o.ref.objectId ≠ CheckedProgram.noPost
  /-- A post stays the post it is. -/
  posts : ∀ t ∈ statesOf first done, ∀ o ∈ t.objects, ∀ t' ∈ statesOf first done, ∀ o' ∈ t'.objects, o.ref.objectId = o'.ref.objectId → ∀ p, IsPost r.posts o p → IsPost r.posts o' p
  made : ∀ t ∈ statesOf first done, ∀ o ∈ t.objects, ∀ p, IsPost r.posts o p →
    (p.claim.count = 0 → (p.claim.start, p.claim.startMs) = (p.claim.to, p.claim.toMs)) ∧ p.away.rules = p.claim.rules ∧ GoesOn r (statesOf first done) p
  vaults : ∀ t ∈ statesOf first done, ∀ o ∈ t.objects, ∀ t' ∈ statesOf first done, ∀ o' ∈ t'.objects, o.ref.objectId = o'.ref.objectId →
    (∃ v, IsCheckedVault r.vault o v) → ∃ v, IsCheckedVault r.vault o' v
  /-- A state a vault goes by is what the post it names claims. -/
  tips : ∀ t ∈ statesOf first done, ∀ o ∈ t.objects, ∀ v S, IsCheckedVault r.vault o v → v.tip = some S → S.post = CheckedProgram.noPost ∨
    ∃ t' ∈ statesOf first done, ∃ b ∈ t'.objects, ∃ p, IsPost r.posts b p ∧ b.ref.objectId = S.post ∧ (p.claim.to, p.claim.toMs) = (S.root, S.clockMs)
  /-- A founder says once where the other ledger starts. -/
  starts : ∀ id x y, Began r (statesOf first done) id x → Began r (statesOf first done) id y → x = y
  unbegun : ∀ o ∈ s.objects, ∀ v, IsCheckedVault r.vault o v → v.tip = none → ∀ t ∈ statesOf first done, ∀ o' ∈ t.objects, o'.ref.objectId = o.ref.objectId →
    ∀ v', IsCheckedVault r.vault o' v' → v'.tip = none
  reached : ∀ t ∈ statesOf first done, ∀ o ∈ t.objects, ∀ v S, IsCheckedVault r.vault o v → v.tip = some S →
    ∃ start, Began r (statesOf first done) o.ref.objectId start ∧ Lead j So v.away.rules start (S.root, S.clockMs)
  /-- A question used up in time was answered, or its post is gone. -/
  answered : ∀ y ∈ done, ∀ b ∈ y.did.authorized.loaded.inputs, ∀ q, IsQuestion r.posts b q → y.context.effectiveTimeMs < q.backMs →
    q.asks = .data ∨ (∃ t ∈ statesOf first done, ∃ o ∈ t.objects, ∃ p, IsPost r.posts o p ∧ o.ref.objectId = q.post ∧ Settled j So p.claim q.asks) ∨ Dead s q.post

section step
variable {r : Refs} {j : Judge} {So : LedgerImport → Prop} {first s : LedgerState} {done : List Step} {c : BatchContext} {tx : TransitionIntent} {a : Accepted}

theorem Began.more {id : Digest32} {start : Digest32 × Nat} {more : List Step} (b : Began r (statesOf first done) id start) : Began r (statesOf first (done ++ more)) id start := by
  obtain ⟨t, ht, rest⟩ := b
  exact ⟨t, states_more t ht, rest⟩
theorem GoesOn.more {p : Post} {more : List Step} (g : GoesOn r (statesOf first done) p) : GoesOn r (statesOf first (done ++ more)) p := by
  rcases g with ⟨t, ht, rest⟩ | ⟨t, ht, rest⟩
  · exact .inl ⟨t, states_more t ht, rest⟩
  · exact .inr ⟨t, states_more t ht, rest⟩

theorem same_post {o : VersionedObject} {p p' : Post} (h : IsPost r.posts o p) (h' : IsPost r.posts o p') : p = p' := by
  obtain ⟨_, _, x, y⟩ := says_once h h'
  exact Post.once x y
theorem same_vault {o : VersionedObject} {v v' : CheckedVault} (h : IsCheckedVault r.vault o v) (h' : IsCheckedVault r.vault o v') : v = v' := by
  obtain ⟨_, _, x, y⟩ := says_once h h'
  exact CheckedVault.once x y

/-- What a vault goes by is settled by the post it names. -/
theorem Inv.tip_once (inv : Inv r j So first done s) {t t' : LedgerState} (ht : t ∈ statesOf first done) (ht' : t' ∈ statesOf first done) {o o' : VersionedObject} (ho : o ∈ t.objects)
    (ho' : o' ∈ t'.objects) (same : o.ref.objectId = o'.ref.objectId) {v v' : CheckedVault} {S S' : Tip} (is : IsCheckedVault r.vault o v) (is' : IsCheckedVault r.vault o' v')
    (tip : v.tip = some S) (tip' : v'.tip = some S') (post : S.post = S'.post) : (S.root, S.clockMs) = (S'.root, S'.clockMs) := by
  rcases inv.tips t ht o ho v S is tip with zero | ⟨t1, ht1, b, hb, p, isP, id, e⟩
  · exact inv.starts o.ref.objectId _ _ ⟨t, ht, o, ho, v, S, is, rfl, tip, zero, rfl⟩ ⟨t', ht', o', ho', v', S', is', same.symm, tip', post ▸ zero, rfl⟩
  · rcases inv.tips t' ht' o' ho' v' S' is' tip' with zero | ⟨t2, ht2, b', hb', p', isP', id', e'⟩
    · exact absurd (id.trans (post.trans zero)) (inv.named t1 ht1 b hb)
    · have := same_post (inv.posts t1 ht1 b hb t2 ht2 b' hb' (id.trans (post.trans id'.symm)) p isP) isP'
      rw [← e, ← e', this]

/-- **A post whose time is up claims the truth**, if someone watches. -/
theorem Inv.stood (inv : Inv r j So first done s) (apart : j.Apart) (watched : Watched r j So done ⟨c, tx, a⟩) {o : VersionedObject} {p : Post} (live : o ∈ s.objects)
    (mem : o ∈ a.authorized.loaded.inputs) (is : IsPost r.posts o p) {since : Nat} (from_ : PostSince r.posts o since) (waited : since + p.terms.finalMs ≤ c.effectiveTimeMs) :
    Lead j So p.claim.rules (p.claim.start, p.claim.startMs) (p.claim.to, p.claim.toMs) := by
  refine claim_true apart (inv.made s inv.here o live p is).1 fun i lt => Classical.byContradiction fun no => ?_
  obtain ⟨y, hy, _, b, hb, q, i', isQ, about, asks, no', inTime⟩ := watched o mem p since is from_ waited ⟨i, lt, no⟩
  rcases inv.answered y hy b hb q isQ inTime with data | ⟨t, ht, o', ho', p', isP', id, settled⟩ | dead
  · rw [asks] at data; cases data
  · have := same_post (inv.posts t ht o' ho' s inv.here o live (id.trans about) p' isP') is
    rw [asks, this] at settled
    exact no' settled
  · exact dead.1 o live about.symm

theorem inv_next (inv : Inv r j So first done s) (apart : j.Apart) (h : transition c s tx = .accepted a) (hash : NoFreshCollision tx.body a.prepared.id) (fair : Fair r j ⟨c, tx, a⟩)
    (watched : Watched r j So done ⟨c, tx, a⟩) (so : ∀ x, Was first.logId first.domainId (statesOf first done) x → So x) : Inv r j So first (done ++ [Step.mk c tx a]) a.next := by
  have good' := good_next inv.good h hash
  have now : a.next ∈ statesOf first (done ++ [Step.mk c tx a]) := by simp [statesOf]
  have past : ∀ {t}, t ∈ statesOf first done → t ∈ statesOf first (done ++ [Step.mk c tx a]) := fun ht => states_more _ ht
  have kp := inv.postsKept
  have kv := inv.vaultKept
  have sp : Spares r.postsProgram r.posts a := fair.posts
  have sv : Spares r.vaultProgram r.vault a := fair.vault
  -- Every object now was one of these before, or has a new id.
  have before : ∀ o ∈ a.next.objects, ¬ Known s o.ref.objectId ∨ ∃ own ∈ s.objects, own.ref.objectId = o.ref.objectId ∧ (∀ p, IsPost r.posts own p ↔ IsPost r.posts o p) ∧
      ((∃ v, IsCheckedVault r.vault own v) ↔ ∃ v, IsCheckedVault r.vault o v) := by
    intro o live
    rcases origin h live with old | ⟨k, q, hk, ⟨_, _, new⟩ | ⟨i, own, next, hown, liveOwn, e⟩⟩
    · exact .inr ⟨o, old, rfl, fun _ => .rfl, .rfl⟩
    · exact .inl new
    · have id : own.ref.objectId = o.ref.objectId := by rw [e]
      refine .inr ⟨own, liveOwn, id, fun p => ⟨fun is => post_goes_on kp sp h hown is hk next, fun is => ?_⟩, fun ⟨v, is⟩ => ?_, fun ⟨w, is⟩ => ?_⟩
      · rcases post_before kp sp h live is with old | ⟨new, _⟩ | ⟨own', live', id', is'⟩
        · exact one_live inv.good old liveOwn id.symm ▸ is
        · exact absurd (.inl ⟨own, liveOwn, id⟩) new
        · exact one_live inv.good live' liveOwn (id'.trans id.symm) ▸ is'
      · obtain ⟨_, o', q', w, hk', next', isO, _⟩ := vault_consumed kv sv h hown is
        have : (o, q) = (o', q') := next_once h (List.mem_of_getElem? hk) (List.mem_of_getElem? hk') next next'
        cases this
        exact ⟨w, isO⟩
      · rcases checked_before kv sv h live is with old | ⟨new, _⟩ | ⟨own', live', id', v, is', _⟩
        · exact ⟨w, one_live inv.good old liveOwn id.symm ▸ is⟩
        · exact absurd (.inl ⟨own, liveOwn, id⟩) new
        · exact ⟨v, one_live inv.good live' liveOwn (id'.trans id.symm) ▸ is'⟩
  have posts' : ∀ t ∈ statesOf first (done ++ [Step.mk c tx a]), ∀ o ∈ t.objects, ∀ t' ∈ statesOf first (done ++ [Step.mk c tx a]), ∀ o' ∈ t'.objects, o.ref.objectId = o'.ref.objectId →
      ∀ p, IsPost r.posts o p → IsPost r.posts o' p := by
    intro t ht o ho t' ht' o' ho' same p is
    rcases states_next ht with ht | rfl <;> rcases states_next ht' with ht' | rfl
    · exact inv.posts t ht o ho t' ht' o' ho' same p is
    · rcases before o' ho' with new | ⟨own, live, id, iff, _⟩
      · exact absurd (same ▸ inv.known t ht o ho) new
      · exact (iff p).mp (inv.posts t ht o ho s inv.here own live (same.trans id.symm) p is)
    · rcases before o ho with new | ⟨own, live, id, iff, _⟩
      · exact absurd (same ▸ inv.known t' ht' o' ho') new
      · exact inv.posts s inv.here own live t' ht' o' ho' (id.trans same) p ((iff p).mpr is)
    · exact one_live good' ho ho' same ▸ is
  have vaults' : ∀ t ∈ statesOf first (done ++ [Step.mk c tx a]), ∀ o ∈ t.objects, ∀ t' ∈ statesOf first (done ++ [Step.mk c tx a]), ∀ o' ∈ t'.objects, o.ref.objectId = o'.ref.objectId →
      (∃ v, IsCheckedVault r.vault o v) → ∃ v, IsCheckedVault r.vault o' v := by
    intro t ht o ho t' ht' o' ho' same is
    rcases states_next ht with ht | rfl <;> rcases states_next ht' with ht' | rfl
    · exact inv.vaults t ht o ho t' ht' o' ho' same is
    · rcases before o' ho' with new | ⟨own, live, id, _, iff⟩
      · exact absurd (same ▸ inv.known t ht o ho) new
      · exact iff.mp (inv.vaults t ht o ho s inv.here own live (same.trans id.symm) is)
    · rcases before o ho with new | ⟨own, live, id, _, iff⟩
      · exact absurd (same ▸ inv.known t' ht' o' ho') new
      · exact inv.vaults s inv.here own live t' ht' o' ho' (id.trans same) (iff.mpr is)
    · exact one_live good' ho ho' same ▸ is
  -- What a vault goes by now: what it went by, where its founder says it starts, or what a post of this state claims.
  have goes : ∀ o ∈ a.next.objects, ∀ w S, IsCheckedVault r.vault o w → w.tip = some S →
      (∃ own ∈ s.objects, own.ref.objectId = o.ref.objectId ∧ ∃ v, IsCheckedVault r.vault own v ∧ v.tip = some S ∧ v.away.rules = w.away.rules) ∨
      (S.post = CheckedProgram.noPost ∧ ∃ own ∈ s.objects, own.ref.objectId = o.ref.objectId ∧ ∃ v, IsCheckedVault r.vault own v ∧ v.tip = none) ∨
      ∃ own ∈ s.objects, own.ref.objectId = o.ref.objectId ∧ ∃ v S', IsCheckedVault r.vault own v ∧ v.tip = some S' ∧ v.away.rules = w.away.rules ∧
        ∃ b ∈ s.objects, ∃ p, IsPost r.posts b p ∧ b.ref.objectId = S.post ∧ (p.claim.to, p.claim.toMs) = (S.root, S.clockMs) ∧ p.vault = own.ref.objectId ∧ p.away = v.away ∧ S'.post = p.base ∧
          Lead j So p.claim.rules (p.claim.start, p.claim.startMs) (p.claim.to, p.claim.toMs) := by
    intro o live w S is tip
    rcases checked_before kv sv h live is with old | ⟨_, none_⟩ | ⟨own, liveOwn, id, v, isOwn, out, moves⟩
    · exact .inl ⟨o, old, rfl, w, is, tip, rfl⟩
    · rw [none_] at tip; cases tip
    · cases moves with
      | begins S' new from_ _ =>
        cases tip
        exact .inr (.inl ⟨from_, own, liveOwn, id, v, isOwn, new⟩)
      | stands b p S' closing since from_ terms waited mem isB about away last next =>
        cases tip
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
        have liveB := (inputs_live h hi).1
        exact .inr (.inr ⟨own, liveOwn, id, v, S', isOwn, last, rfl, b, liveB, p, isB, rfl, rfl, about, away, next, inv.stood apart watched liveB mem isB from_ (terms ▸ waited)⟩)
      | follows => exact .inl ⟨own, liveOwn, id, v, isOwn, tip, rfl⟩
      | closes since isOpen => exact .inl ⟨own, liveOwn, id, v, isOwn, tip, rfl⟩
  have starts' : ∀ id x y, Began r (statesOf first (done ++ [Step.mk c tx a])) id x → Began r (statesOf first (done ++ [Step.mk c tx a])) id y → x = y := by
    -- A start said now is the one said before, or the first.
    have first_ : ∀ o ∈ a.next.objects, ∀ w S, IsCheckedVault r.vault o w → w.tip = some S → S.post = CheckedProgram.noPost →
        Began r (statesOf first done) o.ref.objectId (S.root, S.clockMs) ∨ ∀ t ∈ statesOf first done, ∀ o' ∈ t.objects, o'.ref.objectId = o.ref.objectId → ∀ v', IsCheckedVault r.vault o' v' → v'.tip = none := by
      intro o live w S is tip zero
      rcases goes o live w S is tip with ⟨own, liveOwn, id, v, isOwn, tip', _⟩ | ⟨_, own, liveOwn, id, v, isOwn, none_⟩ | ⟨_, _, _, _, _, _, _, _, b, liveB, _, _, id, _⟩
      · exact .inl ⟨s, inv.here, own, liveOwn, v, S, isOwn, id, tip', zero, rfl⟩
      · exact .inr fun t ht o' ho' same => inv.unbegun own liveOwn v isOwn none_ t ht o' ho' (same.trans id.symm)
      · exact absurd (id.trans zero) (inv.named s inv.here b liveB)
    have one : ∀ {id x y}, Began r (statesOf first done) id x → (∃ o ∈ a.next.objects, ∃ v S, IsCheckedVault r.vault o v ∧ o.ref.objectId = id ∧ v.tip = some S ∧ S.post = CheckedProgram.noPost ∧ (S.root, S.clockMs) = y) → x = y := by
      rintro id x y bx ⟨o, live, w, S, is, rfl, tip, zero, rfl⟩
      rcases first_ o live w S is tip zero with by_ | none_
      · exact inv.starts _ _ _ bx by_
      · obtain ⟨t, ht, o', ho', v', S', is', same, tip', _⟩ := bx
        rw [none_ t ht o' ho' same v' is'] at tip'
        cases tip'
    rintro id x y ⟨t, ht, o, ho, v, S, is, e, tip, zero, ex⟩ ⟨t', ht', o', ho', v', S', is', e', tip', zero', ey⟩
    rcases states_next ht with ht | rfl <;> rcases states_next ht' with ht' | rfl
    · exact inv.starts id x y ⟨t, ht, o, ho, v, S, is, e, tip, zero, ex⟩ ⟨t', ht', o', ho', v', S', is', e', tip', zero', ey⟩
    · exact one ⟨t, ht, o, ho, v, S, is, e, tip, zero, ex⟩ ⟨o', ho', v', S', is', e', tip', zero', ey⟩
    · exact (one ⟨t', ht', o', ho', v', S', is', e', tip', zero', ey⟩ ⟨o, ho, v, S, is, e, tip, zero, ex⟩).symm
    · obtain rfl := one_live good' ho ho' (e.trans e'.symm)
      obtain rfl := same_vault is is'
      rw [tip] at tip'
      cases tip'
      exact ex.symm.trans ey
  have dies : ∀ id, Dead s id → Dead a.next id := fun _ => dead_next h
  refine ⟨now, good', versions_next inv.versions h, keeps_next kp sp h, keeps_next kv sv h, ?_, ?_, ?_, ?_, posts', ?_, vaults', ?_, starts', ?_, ?_, ?_⟩
  · rw [(accepted_stages h).nextIs]; exact inv.self
  · exact marked_next h (fun q m hm => let ⟨t, ht, rest⟩ := inv.marked q m hm; ⟨t, past ht, rest⟩) (past inv.here)
  · intro t ht o ho
    rcases states_next ht with ht | rfl
    · exact known_next inv.good inv.versions h (inv.known t ht o ho)
    · exact .inl ⟨o, ho, rfl⟩
  · intro t ht o ho
    rcases states_next ht with ht | rfl
    · exact inv.named t ht o ho
    · rcases next_object h ho with old | ⟨k, q, hk⟩
      · exact inv.named s inv.here o old
      · exact fair.named o (List.mem_of_getElem? (List.getElem?_zip_eq_some.mp hk).1)
  · intro t ht o ho p is
    have keep : ∀ {t}, t ∈ statesOf first done → ∀ o ∈ t.objects, IsPost r.posts o p → _ := fun ht o ho is =>
      let ⟨e, rules_, on⟩ := inv.made _ ht o ho p is
      (⟨e, rules_, on.more⟩ : _ ∧ _ ∧ GoesOn r (statesOf first (done ++ [Step.mk c tx a])) p)
    rcases states_next ht with ht | rfl
    · exact keep ht o ho is
    rcases post_before kp sp h ho is with old | ⟨_, made⟩ | ⟨own, live, _, isOwn⟩
    · exact keep inv.here o old is
    · obtain ⟨empty, v, mem, V, reads, about, away, rules_, on⟩ := made
      refine ⟨empty, rules_, ?_⟩
      rcases on with ⟨S, tip, post, root, clock⟩ | ⟨b, memB, B, isB, base, _, root, clock⟩
      · exact .inl ⟨s, past inv.here, v, refs_live h v mem, V, S, reads, about, tip, post, by rw [root, clock]⟩
      · exact .inr ⟨s, past inv.here, b, refs_live h b memB, B, isB, base, by rw [root, clock]⟩
    · exact keep inv.here own live isOwn
  · intro t ht o ho v S is tip
    have keep : (S.post = CheckedProgram.noPost ∨ ∃ t' ∈ statesOf first done, ∃ b ∈ t'.objects, ∃ p, IsPost r.posts b p ∧ b.ref.objectId = S.post ∧ (p.claim.to, p.claim.toMs) = (S.root, S.clockMs)) → _ :=
      fun h => (h.imp id fun ⟨t', ht', rest⟩ => ⟨t', past ht', rest⟩ : S.post = CheckedProgram.noPost ∨
        ∃ t' ∈ statesOf first (done ++ [Step.mk c tx a]), ∃ b ∈ t'.objects, ∃ p, IsPost r.posts b p ∧ b.ref.objectId = S.post ∧ (p.claim.to, p.claim.toMs) = (S.root, S.clockMs))
    rcases states_next ht with ht | rfl
    · exact keep (inv.tips t ht o ho v S is tip)
    rcases goes o ho v S is tip with ⟨own, live, _, v', isOwn, tip', _⟩ | ⟨zero, _⟩ | ⟨_, _, _, _, _, _, _, _, b, liveB, p, isB, id, e, _⟩
    · exact keep (inv.tips s inv.here own live v' S isOwn tip')
    · exact .inl zero
    · exact .inr ⟨s, past inv.here, b, liveB, p, isB, id, e⟩
  · intro o live w is none_ t ht o' ho' same v' is'
    rcases states_next ht with ht | rfl
    · rcases checked_before kv sv h live is with old | ⟨new, _⟩ | ⟨own, liveOwn, id, v, isOwn, _, moves⟩
      · exact inv.unbegun o old w is none_ t ht o' ho' same v' is'
      · exact absurd (same ▸ inv.known t ht o' ho') new
      · refine inv.unbegun own liveOwn v isOwn ?_ t ht o' ho' (same.trans id.symm) v' is'
        cases moves with
        | begins | stands => cases none_
        | follows | closes => exact none_
    · obtain rfl := one_live good' ho' live same
      exact same_vault is' is ▸ none_
  · intro t ht o ho w S is tip
    rcases states_next ht with ht | rfl
    · obtain ⟨start, began, lead⟩ := inv.reached t ht o ho w S is tip
      exact ⟨start, began.more, lead⟩
    rcases goes o ho w S is tip with ⟨own, live, id, v, isOwn, tip', rules_⟩ | ⟨zero, _⟩ | ⟨own, live, id, v, S', isOwn, tip', rules_, b, liveB, p, isB, _, e, about, away, base, lead⟩
    · obtain ⟨start, began, lead⟩ := inv.reached s inv.here own live v S isOwn tip'
      exact ⟨start, id ▸ began.more, rules_ ▸ lead⟩
    · exact ⟨_, ⟨a.next, now, o, ho, w, S, is, rfl, tip, zero, rfl⟩, .start⟩
    · obtain ⟨start, began, sofar⟩ := inv.reached s inv.here own live v S' isOwn tip'
      obtain ⟨_, ofClaim, on⟩ := inv.made s inv.here b liveB p isB
      -- The post goes on from the very state the vault goes by.
      have joins : (S'.root, S'.clockMs) = (p.claim.start, p.claim.startMs) := by
        rcases on with ⟨t, ht, o', ho', v', S1, reads, about', tip1, post, e⟩ | ⟨t, ht, o', ho', p', isP', base', e⟩
        · obtain ⟨v1, is1⟩ := inv.vaults s inv.here own live t ht o' ho' (about.symm.trans about'.symm) ⟨v, isOwn⟩
          obtain ⟨_, _, x, y⟩ := reads_once is1.reads reads
          obtain rfl := CheckedVault.once x y
          exact (inv.tip_once inv.here ht live ho' (about.symm.trans about'.symm) isOwn is1 tip' tip1 (base.trans post.symm)).trans e
        · rcases inv.tips s inv.here own live v S' isOwn tip' with zero | ⟨t2, ht2, b2, hb2, p2, is2, id2, e2⟩
          · exact absurd (base'.trans (base.symm.trans zero)) (inv.named t ht o' ho')
          · have := same_post (inv.posts t2 ht2 b2 hb2 t ht o' ho' (id2.trans (base.trans base'.symm)) p2 is2) isP'
            rw [← e2, this, e]
      refine ⟨start, id ▸ began.more, ?_⟩
      have names : p.claim.rules = w.away.rules := by rw [← ofClaim, away, rules_]
      rw [← e, ← names]
      refine .trans ?_ lead
      rw [← joins, names, ← rules_]
      exact sofar
  · intro y hy b hb q isQ inTime
    have keep : (∃ t ∈ statesOf first done, ∃ o ∈ t.objects, ∃ p, IsPost r.posts o p ∧ o.ref.objectId = q.post ∧ Settled j So p.claim q.asks) → _ :=
      fun ⟨t, ht, rest⟩ => (⟨t, past ht, rest⟩ : ∃ t ∈ statesOf first (done ++ [Step.mk c tx a]), ∃ o ∈ t.objects, ∃ p, IsPost r.posts o p ∧ o.ref.objectId = q.post ∧ Settled j So p.claim q.asks)
    rcases List.mem_append.mp hy with hy | hy
    · rcases inv.answered y hy b hb q isQ inTime with data | settled | dead
      · exact .inl data
      · exact .inr (.inl (keep settled))
      · exact .inr (.inr (dies _ dead))
    · obtain rfl := List.mem_singleton.mp hy
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
      cases question_consumed kp sp h hi isQ with
      | answered o p mem isP about answer =>
        refine .inr (.inl (keep ⟨s, inv.here, o, refs_live h o mem, p, isP, about, answer_settled h fair.judges fair.brings (fun x yes => so x ?_) answer⟩))
        exact fun log domain => so_was_held inv.marked inv.here yes (log.trans inv.self.1.symm) (domain.trans inv.self.2.symm)
      | struck o p mem isP about none_ => exact .inr (.inr (about ▸ struck_dead kp sp inv.versions h mem isP none_))
      | shown data => exact .inl data
      | late over => exact absurd inTime (Nat.not_lt.mpr over)
end step

/-- A ledger as it begins: nothing used up yet, no posts, and no checked vault that already goes by a state. -/
structure Begins (r : Refs) (first : LedgerState) : Prop where
  good : Good first
  unused_ : first.consumed = []
  versions : ∀ o ∈ first.objects, o.ref.version = 0
  named : ∀ o ∈ first.objects, o.ref.objectId ≠ CheckedProgram.noPost
  posts : Keeps r.postsProgram r.posts first
  vault : Keeps r.vaultProgram r.vault first
  noPosts : ∀ o ∈ first.objects, ∀ p, ¬ IsPost r.posts o p
  noTips : ∀ o ∈ first.objects, ∀ v, IsCheckedVault r.vault o v → v.tip = none

theorem inv_first {r : Refs} {j : Judge} {So : LedgerImport → Prop} {first : LedgerState} (b : Begins r first) : Inv r j So first [] first := by
  have only_ : ∀ {t}, t ∈ statesOf first [] → t = first := fun h => by simpa [statesOf] using h
  refine ⟨by simp [statesOf], b.good, fun o ho => .inl (b.versions o ho), b.posts, b.vault, ⟨rfl, rfl⟩, fun q m hm => by simp [b.unused_] at hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩
  · intro t ht o ho; cases only_ ht; exact .inl ⟨o, ho, rfl⟩
  · intro t ht o ho; cases only_ ht; exact b.named o ho
  · intro t ht o ho _ _ _ _ _ p is; cases only_ ht; exact absurd is (b.noPosts o ho p)
  · intro t ht o ho p is; cases only_ ht; exact absurd is (b.noPosts o ho p)
  · intro t ht o ho t' ht' o' ho' same is; cases only_ ht; cases only_ ht'; exact one_live b.good ho ho' same ▸ is
  · intro t ht o ho v S is tip; cases only_ ht; rw [b.noTips o ho v is] at tip; cases tip
  · rintro _ _ _ ⟨t, ht, o, ho, v, S, is, _, tip, _⟩; cases only_ ht; rw [b.noTips o ho v is] at tip; cases tip
  · intro _ _ _ _ _ t ht o ho _ v is; cases only_ ht; exact b.noTips o ho v is
  · intro t ht o ho v S is tip; cases only_ ht; rw [b.noTips o ho v is] at tip; cases tip

theorem inv_run {r : Refs} {j : Judge} {So : LedgerImport → Prop} {first s t : LedgerState} {done txs : List Step} (run : Run s txs t) (apart : j.Apart) (inv : Inv r j So first done s)
    (fair : ∀ x ∈ txs, Fair r j x) (watched : ∀ pre x rest, txs = pre ++ x :: rest → Watched r j So (done ++ pre) x)
    (so : ∀ x, Was first.logId first.domainId (statesOf first (done ++ txs)) x → So x) {x : Step} {pre rest : List Step} (at_ : txs = pre ++ x :: rest) :
    ∃ m, Inv r j So first (done ++ pre) m ∧ transition x.context m x.tx = .accepted x.did := by
  induction run generalizing done pre with
  | nil => simp at at_
  | @step c s t tx a more accepted hash _ ih =>
    cases pre with
    | nil =>
      cases at_
      exact ⟨s, by simpa using inv, accepted⟩
    | cons y pre =>
      cases at_
      have next := inv_next inv apart accepted hash (fair _ List.mem_cons_self) (by simpa using watched [] _ _ rfl) fun x was => so x fun log domain =>
        let ⟨o, row, m, hm, held⟩ := was log domain
        ⟨o, row, m, states_more m hm, held⟩
      obtain ⟨m, invM, h⟩ := ih next (fun x hx => fair x (List.mem_cons_of_mem _ hx)) (fun pre' x' rest' e => by simpa using watched (⟨c, tx, a⟩ :: pre') x' rest' (by rw [e]; rfl))
        (by simpa using so) rfl
      exact ⟨m, by simpa using invM, h⟩

section history
variable {r : Refs} {j : Judge} {first t : LedgerState} {txs : List Step}

/-- What is trusted of a run, and of the ledger it begins with. `Was` says what is so: of this ledger, only what it held. -/
structure Checks (r : Refs) (j : Judge) (first : LedgerState) (txs : List Step) (t : LedgerState) : Prop where
  run : Run first txs t
  begins : Begins r first
  apart : j.Apart
  fair : ∀ x ∈ txs, Fair r j x
  watched : ∀ pre x rest, txs = pre ++ x :: rest → Watched r j (Was first.logId first.domainId (statesOf first txs)) pre x

theorem Checks.at (k : Checks r j first txs t) {x : Step} {pre rest : List Step} (at_ : txs = pre ++ x :: rest) :
    ∃ m, Inv r j (Was first.logId first.domainId (statesOf first txs)) first pre m ∧ transition x.context m x.tx = .accepted x.did := by
  simpa using inv_run k.run k.apart (inv_first k.begins) k.fair (by simpa using k.watched) (by simp) at_

/-- **A checked vault pays only what the other ledger's rules came to.** Each withdrawal from its account
    rests on one import, from the state the vault goes by. That state was reached, from the one its
    founder began with, by transitions which the rules the vault names accept, one after the other, and
    which took from this ledger only objects it held. The import shows there the exit, the claim or the
    deposit not taken up that `CheckedBacked` describes, for exactly this amount. -/
theorem pays_by_the_rules (k : Checks r j first txs t) {x : Step} (hx : x ∈ txs) {i : Nat} {w : Withdrawal} (hw : x.tx.body.withdrawals[i]? = some w) {o : VersionedObject}
    (owns : owningObject x.did.authorized.loaded w.principalId = some o) (guard : GuardedBy r.vault o.ownership) :
    ∃ m v S u start, IsCheckedVault r.vault o v ∧ v.tip = some S ∧
      Began r (statesOf first txs) o.ref.objectId start ∧ Lead j (Was first.logId first.domainId (statesOf first txs)) v.away.rules start (S.root, S.clockMs) ∧
      OfTip (seen x.context m x.tx x.did) (.withdrawal i) v S u ∧ Attested x.context.verify x.context.commits u.carried ∧
      CheckedBacked (seen x.context m x.tx x.did) r.notes r.vault o.ref.objectId v w.amount.val u := by
  obtain ⟨pre, rest, at_⟩ := List.append_of_mem hx
  obtain ⟨m, inv, h⟩ := k.at at_
  obtain ⟨c, tx, a⟩ := x
  have program : o.ownership.program = some r.vault := by obtain ⟨_, own⟩ := guard; rw [own]; rfl
  have hw : tx.body.withdrawals[i]? = some w := hw
  have owns : owningObject a.authorized.loaded w.principalId = some o := owns
  have judged : Judged c m tx a (.withdrawal i) r.vault := required_judged h (by
    simp only [requiredPredicates, otherPredicates, List.mem_append, List.mem_filterMap]
    exact .inr (.inr (.inr (.inl ⟨(w, i), List.mk_mem_zipIdx_iff_getElem?.mpr hw, by simp [owns, program]⟩))))
  obtain ⟨ctx, raw, τ, sees, hraw, dec, ok, res⟩ := judged_runs inv.vaultKept (k.fair _ hx).vault judged
  obtain ⟨key, o', v, y, S, u, hk, ho, e, isV, tip, of, backed⟩ := checked_withdrawal ok res sees (outputs_paired h).2 (withdrawn_small h)
  obtain rfl : key = w.account := Option.some.inj (hk.symm.trans (touched_withdrawal h hw))
  obtain rfl : o' = o := Option.some.inj (ho.symm.trans owns)
  have : raw = o'.datum := by
    simp only [targetDatum, checkedView, hw, Option.bind_some, owns, Except.ok.injEq] at hraw
    exact hraw.symm
  have is : IsCheckedVault r.vault o' v := ⟨guard, y, by rw [← this, dec, e], isV⟩
  have live : o' ∈ m.objects := by
    rcases List.mem_append.mp (List.mem_of_find?_eq_some owns) with h' | h'
    · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp h'
      exact (inputs_live h hn).1
    · exact refs_live h _ h'
  obtain ⟨start, began, lead⟩ := inv.reached m inv.here o' live v S is tip
  have taken : withdrawnFrom tx.body.withdrawals w.account = w.amount.val :=
    withdrawnFrom_one (withdrawals_nodup (syntax_ok (accepted_stages h).syntaxOk).2.2.2.2.1) (List.mem_of_getElem? hw)
  have shown : u ∈ a.authorized.imports := by
    have : a.authorized.imports = [u] := of.1.1
    simp [this]
  exact ⟨m, v, S, u, start, is, tip, at_ ▸ began.more, lead, of, ((imports_attested h).2.2 u shown).2.1, taken ▸ backed⟩

/-- **Every state a checked vault goes by, the rules came to**, from the one start its founder gave. -/
theorem stood_true (k : Checks r j first txs t) {x : Step} {pre rest : List Step} (at_ : txs = pre ++ x :: rest) {m : LedgerState} (hm : m ∈ statesOf first pre) {o : VersionedObject}
    (live : o ∈ m.objects) {v : CheckedVault} {S : Tip} (is : IsCheckedVault r.vault o v) (tip : v.tip = some S) :
    ∃ start, Began r (statesOf first txs) o.ref.objectId start ∧ (∀ other, Began r (statesOf first pre) o.ref.objectId other → other = start) ∧
      Lead j (Was first.logId first.domainId (statesOf first txs)) v.away.rules start (S.root, S.clockMs) := by
  obtain ⟨_, inv, _⟩ := k.at at_
  obtain ⟨start, began, lead⟩ := inv.reached m hm o live v S is tip
  exact ⟨start, at_ ▸ began.more, fun other b => inv.starts _ _ _ b began, lead⟩

/-- **No vault goes by a post before its time.** When a transition uses up a post and writes a vault that goes by
    it, the post has lain there for `finalMs`, counted from when it was made or its steps were last shown;
    it is neither struck nor shown in that same transition, and it is gone after it. -/
theorem stood_in_time (k : Checks r j first txs t) {x : Step} (hx : x ∈ txs) {o : VersionedObject} (mem : o ∈ x.did.authorized.loaded.inputs) {p : Post} (is : IsPost r.posts o p)
    (stands : Stands r x o.ref.objectId) : ∃ since, PostSince r.posts o since ∧ since + p.terms.finalMs ≤ x.context.effectiveTimeMs ∧ ∀ o' ∈ x.did.next.objects, o'.ref.objectId ≠ o.ref.objectId := by
  obtain ⟨pre, rest, at_⟩ := List.append_of_mem hx
  obtain ⟨m, inv, h⟩ := k.at at_
  have fair := k.fair _ hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨since, from_, _⟩ := post_consumed inv.postsKept fair.posts h hi is
  have goneBy : GoneBy (seen x.context m x.tx x.did) o.ref.objectId := by
    obtain ⟨o', mem', w, S, isW, tip, post⟩ := stands
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp mem'
    have pairs := (outputs_paired h).2
    have lt := (List.getElem?_eq_some_iff.mp hn).1
    have hj : (x.did.authorized.loaded.outputs.zip x.tx.body.proposedOutputs)[n]? = some (o', x.tx.body.proposedOutputs[n]'(by omega)) :=
      List.getElem?_zip_eq_some.mpr ⟨hn, List.getElem?_eq_getElem _⟩
    obtain ⟨guard, y, dec, isW⟩ := isW
    obtain ⟨ctx, τ, sees, dec', ok, res⟩ := created_runs inv.vaultKept fair.vault h hj guard
    rw [dec] at dec'
    exact ⟨_, List.mem_of_getElem? hj, y, w, S, dec, Except.ok.inj dec' ▸ ok, isW, tip, post⟩
  obtain ⟨waited, gone⟩ := post_waits inv.postsKept fair.posts h hi is from_ goneBy
  exact ⟨since, from_, waited, fun o' live same => used_and_gone h hi gone live same⟩

/-- **Nobody is left out unsaid.** If someone asked what became of a transaction and used the question up in
    time, then a post still there was answered: the state it claims refuses that transaction, by the rules
    or as one no home could check (`Refuses`). -/
theorem omitted_refused (k : Checks r j first txs t) {x : Step} {pre rest : List Step} (at_ : txs = pre ++ x :: rest) {o : VersionedObject} (mem : o ∈ x.did.authorized.loaded.inputs) {p : Post}
    (is : IsPost r.posts o p) {y : Step} (hy : y ∈ pre) {b : VersionedObject} (hb : b ∈ y.did.authorized.loaded.inputs) {q : Question} (isQ : IsQuestion r.posts b q) (about : q.post = o.ref.objectId)
    {input : Digest32} (asks : q.asks = .omitted input) (inTime : y.context.effectiveTimeMs < q.backMs) :
    Refuses j (fun x yes => yes = true → Was first.logId first.domainId (statesOf first txs) x) p.claim.rules p.claim.to p.claim.throughMs input := by
  obtain ⟨m, inv, h⟩ := k.at at_
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
  have live := (inputs_live h hi).1
  rcases inv.answered y hy b hb q isQ inTime with data | ⟨t, ht, o', ho', p', isP', id, settled⟩ | dead
  · rw [asks] at data; cases data
  · have := same_post (inv.posts t ht o' ho' m inv.here o live (id.trans about) p' isP') is
    rw [asks, this] at settled
    exact settled
  · exact absurd about.symm (dead.1 o live)
end history

/-! ## What was held is so

The other side of `so_was_held`: a deposit that was made cannot be denied. -/

/-- Every object some state held is live, or its marker says what it was. -/
def Kept (states : List LedgerState) (s : LedgerState) : Prop := ∀ t ∈ states, ∀ o ∈ t.objects, o ∈ s.objects ∨ ∃ m, s.consumed.lookup o.ref = some m ∧ m.object = objectHash o

/-- Versions of an object come one after the other: what is used up is older than what is live. -/
structure Aged (s : LedgerState) : Prop where
  versions : Versions s
  first : ∀ q, s.isConsumed q → s.isConsumed ⟨q.objectId, 0⟩
  older : ∀ o ∈ s.objects, ∀ q, s.isConsumed q → q.objectId = o.ref.objectId → q.version < o.ref.version

theorem aged_next {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} (good : Good s) (aged : Aged s) (h : transition c s tx = .accepted a) : Aged a.next := by
  have input : ∀ {q}, q ∈ tx.body.consumedInputs → ∃ (i : Nat) (o : VersionedObject), a.authorized.loaded.inputs[i]? = some o ∧ o.ref = q := fun hq => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
    obtain ⟨o, ho, read⟩ := collect_get (read_ok (accepted_stages h).readOk).inputs hi
    exact ⟨i, o, ho, (input_mem read).2.1⟩
  refine ⟨versions_next aged.versions h, fun q used => ?_, fun o live q used same => ?_⟩
  · rcases (consumed_next h _).mp used with new | old
    · obtain ⟨i, o, ho, rfl⟩ := input new
      exact used_up aged.versions h ho
    · exact (consumed_next h _).mpr (.inr (aged.first q old))
  · rcases (consumed_next h _).mp used with new | old
    · obtain ⟨i, o', ho', rfl⟩ := input new
      obtain ⟨j, p, hj⟩ := not_kept h ho' live same.symm
      rcases origin h live with was | ⟨_, _, _, ⟨_, _, unknown⟩ | ⟨i', own, _, hown, before, e⟩⟩
      · obtain rfl := one_live good was (inputs_live h ho').1 same.symm
        rcases output_ref h hj with ⟨_, zero⟩ | ⟨i', own, _, hown, e, _⟩
        · have made := (read_ok (accepted_stages h).readOk).created o (by
            rw [← (outputs_paired h).1]; exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mp hj).1)
          simp only [checkNewOutput, bind_ok, require_ok] at made
          obtain ⟨_, _, new⟩ := made
          simpa using List.find?_eq_none.mp (new zero).1 o was
        · have := one_live good (inputs_live h hown).1 was (by rw [e])
          rw [this] at e
          have := congrArg ObjectRef.version e
          simp at this
      · exact absurd (.inl ⟨o', (inputs_live h ho').1, same⟩) unknown
      · obtain rfl := one_live good before (inputs_live h ho').1 (by rw [same, e])
        rw [e]
        exact Nat.lt_succ_self _
    · rcases origin h live with was | ⟨_, _, _, ⟨_, _, unknown⟩ | ⟨i', own, _, hown, before, e⟩⟩
      · exact aged.older o was q old same
      · exact absurd (.inr (same ▸ aged.first q old)) unknown
      · have := aged.older own before q old (by rw [same, e])
        rw [e]
        exact Nat.lt_succ_of_lt this

theorem lookup_new {α β : Type} [BEq α] [LawfulBEq α] (f : α → β) : ∀ {ks : List α} {k : α}, k ∈ ks → (ks.map fun k => (k, f k)).lookup k = some (f k)
  | [], _, h => by cases h
  | k' :: ks, k, h => by
    rw [List.map_cons, List.lookup_cons]
    split
    · rename_i e; rw [beq_iff_eq.mp e]
    · rename_i ne
      rcases List.mem_cons.mp h with rfl | h
      · simp at ne
      · exact lookup_new f h

theorem kept_next {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted} {states : List LedgerState} (good : Good s) (h : transition c s tx = .accepted a)
    (kept : Kept states s) : Kept (states ++ [a.next]) a.next := by
  have marks : ∀ {o : VersionedObject}, a.next.consumed.lookup o.ref = (((tx.body.consumedInputs.map fun q => (q, (⟨a.prepared.id, c.factId, c.effectiveTimeMs,
      ((s.object? q.objectId).map objectHash).getD ByteArray.empty⟩ : ConsumedMarker))).lookup o.ref).or (s.consumed.lookup o.ref)) := by
    intro o
    rw [(accepted_stages h).nextIs]
    simp only [commit, List.lookup_append]
  intro t ht o ho
  rcases List.mem_append.mp ht with ht | ht
  rotate_left
  · obtain rfl := List.mem_singleton.mp ht
    exact .inl ho
  rcases kept t ht o ho with live | ⟨m, found, is⟩
  · rcases stays_or_input good h live with stays | ⟨i, hi⟩
    · exact .inl stays
    · refine .inr ⟨_, by rw [marks, lookup_new _ (List.mem_of_getElem? (inputs_live h hi).2)]; rfl, ?_⟩
      have found : s.object? o.ref.objectId = some o := by
        cases e : s.object? o.ref.objectId with
        | none => simpa using List.find?_eq_none.mp e o live
        | some o' =>
          have same := List.find?_some e
          simp only [decide_eq_true_eq] at same
          rw [one_live good (List.mem_of_find?_eq_some e) live same]
      simp [found]
  · refine .inr ⟨m, ?_, is⟩
    rw [marks]
    have unused_ : (tx.body.consumedInputs.map fun q => (q, (⟨a.prepared.id, c.factId, c.effectiveTimeMs, ((s.object? q.objectId).map objectHash).getD ByteArray.empty⟩ : ConsumedMarker))).lookup o.ref = none := by
      cases e : (tx.body.consumedInputs.map fun q => (q, (⟨a.prepared.id, c.factId, c.effectiveTimeMs, ((s.object? q.objectId).map objectHash).getD ByteArray.empty⟩ : ConsumedMarker))).lookup o.ref with
      | none => rfl
      | some m' =>
        obtain ⟨q, hq, e⟩ := List.mem_map.mp (mem_of_lookup e)
        cases (Prod.mk.inj e).1
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
        obtain ⟨_, _, read⟩ := collect_get (read_ok (accepted_stages h).readOk).inputs hi
        simp only [readInput, bind_ok, require_ok] at read
        exact absurd (List.mem_map.mpr ⟨_, mem_of_lookup found, rfl⟩ : s.isConsumed o.ref) read.choose_spec.1
    rw [unused_]
    exact found

/-- **What a ledger held it confirms**, as long as its state tells it. -/
theorem held_is_so {states : List LedgerState} {here t : LedgerState} (good : Good here) (aged : Aged here) (kept : Kept states here) (ht : t ∈ states) {o : VersionedObject} (held : o ∈ t.objects)
    (encodes : ∃ bs, encodeLedgerCbor o.encode = .ok bs) {x : LedgerImport} (row : x.row = .object o) : isSo here x = true := by
  unfold isSo
  split
  rotate_left
  · rfl
  rw [row]
  have used : (∃ m, here.consumed.lookup o.ref = some m ∧ m.object = objectHash o) → usedUp here o = true := fun ⟨m, found, is⟩ => by simp [usedUp, found, is]
  rcases kept t ht o held with live | marked
  · have found : here.object? o.ref.objectId = some o := by
      cases e : here.object? o.ref.objectId with
      | none => simpa using List.find?_eq_none.mp e o live
      | some o' =>
        have same := List.find?_some e
        simp only [decide_eq_true_eq] at same
        rw [one_live good (List.mem_of_find?_eq_some e) live same]
    obtain ⟨bs, enc⟩ := encodes
    simp [found, sameObject, enc]
  · have used := used marked
    dsimp only
    split
    · rename_i now found
      split
      · -- A live object is of a version not used up.
        rename_i version
        obtain ⟨m, found', _⟩ := marked
        have same := List.find?_some found
        simp only [decide_eq_true_eq] at same
        have := aged.older now (List.mem_of_find?_eq_some found) o.ref (List.mem_map.mpr ⟨_, mem_of_lookup found', rfl⟩) same.symm
        omega
      · exact used
    · exact used

end ChronologLedger.Bridge

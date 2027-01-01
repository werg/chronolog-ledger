import Aeneas
import Powers
/-!
Who may do what with an agent's purse, proved about the Rust itself: `Powers` is made from `src/lib.rs`, and the program asks it before it does anything.

Six ways round these roles were found in the program by reading. Each theorem under "No way round" is false of the program as it was then. Whose signature there is,
that the program asks for the right act, and that it tells `after` of each turn is the program's to see to, and is tried (`packages/kit/src/sovereign-agent.test.ts`).
-/
open Aeneas Aeneas.Std Result powers
namespace PowersProof

/-- Something is done: nothing keeps everybody from it, and the word of this one is enough. -/
def Does (s : Stand) (act : Act) (role : Role) : Prop := powers.barred s act = ok none ∧ powers.may s act role = ok true

/-! ## No way round -/

/-- Whose word approves an amendment: that of an agent that is its own and awake, or that of its owner. -/
theorem who_approves {s : Stand} {role : Role} (h : powers.may s .Approve role = ok true) :
    (s.sovereign = true ∧ role = .Agent ∧ s.life = .Active) ∨ (s.sovereign = false ∧ role = .Owner) := by
  obtain ⟨sov, life, stop⟩ := s
  cases sov <;> cases life <;> cases role <;> simp_all [powers.may]
/-- **An agent that somebody owns approves nothing for itself.** -/
theorem an_owned_agent_consents_to_nothing {s : Stand} (owned : s.sovereign = false) : powers.may s .Approve .Agent = ok false := by
  simp [powers.may, owned]
/-- **Silence is no consent:** neither asleep nor after its end does an agent approve. -/
theorem silence_is_no_consent {s : Stand} (rests : s.life ≠ .Active) : powers.may s .Approve .Agent = ok false := by
  obtain ⟨sov, life, stop⟩ := s
  cases sov <;> cases life <;> simp_all [powers.may]

/-- **What is left at the end is never the agent's own,** so it can't come by it through retiring. -/
theorem what_is_left_is_never_the_agents (sov heir : Bool) : powers.rest_to sov heir ≠ ok (some .Agent) := by
  cases sov <;> cases heir <;> simp [powers.rest_to]
/-- And it always has somebody to go to: whoever was named, or an owner. -/
theorem what_is_left_has_somebody {sov heir : Bool} (good : powers.settled sov heir = ok true) :
    powers.rest_to sov heir = ok (some .Heir) ∨ (sov = false ∧ powers.rest_to sov heir = ok (some .Owner)) := by
  cases sov <;> cases heir <;> simp_all [powers.settled, powers.rest_to]

/-- **Nobody settles somebody else's order for less than it says.** -/
theorem who_settles_for_less {s : Stand} {role : Role} (h : powers.may s .PayLess role = ok true) : role = .Agent ∨ role = .Payee := by
  cases role <;> simp_all [powers.may]

/-- **A freeze or a pause stops all that pays,** and the agent's retirement with it. -/
theorem a_stop_stops {s : Stand} {act : Act} {role : Role} (stop : s.stopped = true) (h : Does s act role) :
    act ≠ .Work ∧ act ≠ .Order ∧ act ≠ .PayLess ∧ act ≠ .Retire := by
  obtain ⟨sov, life, st⟩ := s
  obtain ⟨b, _⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> cases life <;> simp_all [powers.barred, powers.at_work, powers.stopped]
/-- **Only so it ends:** by an agent that nothing stops, or by its owner. -/
theorem how_it_ends {s : Stand} {act : Act} {role : Role} (h : Does s act role) (ends : act = .Retire ∨ act = .Dismiss) :
    (role = .Agent ∧ s.stopped = false) ∨ (role = .Owner ∧ s.sovereign = false) := by
  obtain ⟨sov, life, stop⟩ := s
  obtain ⟨b, m⟩ := h
  rcases ends with rfl | rfl <;> cases role <;> cases life <;> cases sov <;> cases stop <;>
    simp_all [powers.may, powers.barred, powers.stopped, powers.ended]

/-! ## What was approved before: whoever it belongs to, its key and its reviewer may be others now -/

/-- No more proposals count than there are. -/
def Sound (t : Ties) : Prop := t.since.val ≤ t.proposals.val

theorem graduated (t : Ties) (sov : Bool) : powers.after t sov .Graduated = ok { t with since := t.proposals } := by
  simp [powers.after]
theorem another_reviewer (t : Ties) (sov : Bool) : powers.after t sov .Reviewer = ok { t with since := t.proposals } := by
  simp [powers.after]
theorem another_key (t : Ties) : powers.after t true .Key = ok { since := t.proposals, proposals := t.proposals, successor := false } := by
  simp [powers.after]
theorem another_key_of_an_owned_one (t : Ties) : powers.after t false .Key = ok { t with successor := false } := by
  simp [powers.after]

theorem counts_says (t : Ties) (id : U64) : ∃ b, powers.counts t id = ok b ∧ (b = true ↔ t.since.val ≤ id.val) := by
  unfold powers.counts
  refine ⟨_, rfl, ?_⟩
  simp only [decide_eq_true_eq]
  constructor <;> intro k <;> scalar_tac
theorem void_is_refused {t : Ties} {id : U64} (void : id.val < t.since.val) : powers.counts t id = ok false := by
  obtain ⟨b, h, i⟩ := counts_says t id
  cases b with
  | false => exact h
  | true => have := i.1 rfl; omega

theorem turn_keeps {t u : Ties} {sov : Bool} {how : Turn} (good : Sound t) (h : powers.after t sov how = ok u) :
    Sound u ∧ t.since.val ≤ u.since.val := by
  unfold Sound at good
  cases how with
  | Graduated =>
    rw [graduated, Result.ok.injEq] at h; subst h
    exact ⟨Nat.le_refl _, good⟩
  | Reviewer =>
    rw [another_reviewer, Result.ok.injEq] at h; subst h
    exact ⟨Nat.le_refl _, good⟩
  | Key =>
    cases sov with
    | true =>
      rw [another_key, Result.ok.injEq] at h; subst h
      exact ⟨Nat.le_refl _, good⟩
    | false =>
      rw [another_key_of_an_owned_one, Result.ok.injEq] at h; subst h
      exact ⟨good, Nat.le_refl _⟩

/-- Whatever may come after: more proposals, and turns of every kind, in any order. -/
inductive Later (t : Ties) : Ties → Prop
  | now : Later t t
  | proposed {u v : Ties} (h : Later t u) (same : v.since = u.since) (grows : u.proposals.val ≤ v.proposals.val) : Later t v
  | turned {u v : Ties} {sov : Bool} {how : Turn} (h : Later t u) (is : powers.after u sov how = ok v) : Later t v

theorem later_only_grows {t u : Ties} (good : Sound t) (h : Later t u) : Sound u ∧ t.since.val ≤ u.since.val := by
  induction h with
  | now => exact ⟨good, Nat.le_refl _⟩
  | proposed _ same grows ih =>
    have a := ih.1
    unfold Sound at a ⊢
    rw [same]
    exact ⟨Nat.le_trans a grows, ih.2⟩
  | turned _ is ih =>
    have k := turn_keeps ih.1 is
    exact ⟨k.1, Nat.le_trans ih.2 k.2⟩
/-- What counts no more never counts again. -/
theorem void_stays_void {t u : Ties} {id : U64} (good : Sound t) (void : id.val < t.since.val) (h : Later t u) : powers.counts u id = ok false :=
  void_is_refused (Nat.lt_of_lt_of_le void (later_only_grows good h).2)

/-- **Nothing that its owner approved binds an agent that they let go,** whatever comes after. -/
theorem an_owner_leaves_nothing_behind {t u v : Ties} {sov : Bool} {id : U64} (before : id.val < t.proposals.val)
    (go : powers.after t sov .Graduated = ok u) (h : Later u v) : powers.counts v id = ok false := by
  rw [graduated, Result.ok.injEq] at go; subst go
  have good : Sound { t with since := t.proposals } := Nat.le_refl _
  exact void_stays_void good before h
/-- **Nor what an old key approved for an agent that is its own.** -/
theorem an_old_key_leaves_nothing_behind {t u v : Ties} {id : U64} (before : id.val < t.proposals.val)
    (key : powers.after t true .Key = ok u) (h : Later u v) : powers.counts v id = ok false := by
  rw [another_key, Result.ok.injEq] at key; subst key
  have good : Sound { since := t.proposals, proposals := t.proposals, successor := false } := Nat.le_refl _
  exact void_stays_void good before h
/-- **Nor what an old reviewer did.** -/
theorem an_old_reviewer_leaves_nothing_behind {t u v : Ties} {sov : Bool} {id : U64} (before : id.val < t.proposals.val)
    (other : powers.after t sov .Reviewer = ok u) (h : Later u v) : powers.counts v id = ok false := by
  rw [another_reviewer, Result.ok.injEq] at other; subst other
  have good : Sound { t with since := t.proposals } := Nat.le_refl _
  exact void_stays_void good before h
/-- **Whom an old key named to follow it follows no more.** -/
theorem an_old_key_names_nobody {t u : Ties} {sov : Bool} (key : powers.after t sov .Key = ok u) : u.successor = false := by
  cases sov with
  | true => rw [another_key, Result.ok.injEq] at key; subst key; rfl
  | false => rw [another_key_of_an_owned_one, Result.ok.injEq] at key; subst key; rfl

/-! ## The parts -/

/-- **Whoever let it go has no part in it any more,** but what anybody may do. -/
theorem an_owner_who_let_go {s : Stand} {act : Act} (own : s.sovereign = true) (h : powers.may s act .Owner = ok true) :
    act = .Order ∨ act = .Enact ∨ act = .Sync ∨ act = .WindDown := by
  cases act <;> simp_all [powers.may]
/-- **An agent without an owner changes by amendment alone:** no word, not even its own, changes its limits, roles, beneficiaries or heir at once. -/
theorem a_sovereign_one_changes_by_amendment {s : Stand} {role : Role} (own : s.sovereign = true) : ¬ Does s .Amend role := by
  rintro ⟨b, _⟩
  simp [powers.barred, own] at b
/-- **An amendment has every word it needs:** with a reviewer, theirs too. -/
theorem agreed_says (holder has reviewer : Bool) :
    powers.agreed holder has reviewer = ok true ↔ holder = true ∧ (has = true → reviewer = true) := by
  cases holder <;> cases has <;> cases reviewer <;> simp [powers.agreed]
/-- **Guardian, reviewer, caretaker, waker, heir and whoever is to follow move nothing and decide nothing alone.** Only an agent and its owner do, and a payee takes less. -/
theorem no_other_part_moves_money {s : Stand} {act : Act} {role : Role} (h : powers.may s act role = ok true)
    (moves : act = .Work ∨ act = .PayLess ∨ act = .Amend ∨ act = .Kill ∨ act = .Graduate ∨ act = .Approve ∨ act = .Retire ∨ act = .Dismiss) :
    role = .Owner ∨ role = .Agent ∨ (role = .Payee ∧ act = .PayLess) := by
  rcases moves with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases role <;> simp_all [powers.may]
/-- **An agent alone can't lift its guardian's pause.** -/
theorem only_its_guardian_lifts_a_pause_alone {s : Stand} {role : Role} (h : powers.may s .Unpause role = ok true) : role = .Guardian := by
  cases role <;> simp_all [powers.may]
/-- **An owner can always take it back until they let it go,** in every state. -/
theorem an_owner_can_take_it_back {s : Stand} (owned : s.sovereign = false) : Does s .Kill .Owner := by
  simp [Does, powers.barred, powers.may, owned]
/-- **The end is the end:** nothing but giving out what is left, freeing what was promised, and withdrawing a proposal; and for an owner, freezing and taking back. -/
theorem the_end_is_the_end {s : Stand} {act : Act} {role : Role} (ended : s.life = .Retired) (h : Does s act role) :
    act = .WindDown ∨ act = .Reclaim ∨ act = .Cancel ∨ act = .Freeze ∨ act = .Kill := by
  obtain ⟨sov, life, stop⟩ := s
  obtain ⟨b, _⟩ := h
  cases act <;> cases sov <;> simp_all [powers.barred, powers.ended, powers.at_work, powers.stopped]

#print axioms who_approves
#print axioms an_owned_agent_consents_to_nothing
#print axioms silence_is_no_consent
#print axioms what_is_left_is_never_the_agents
#print axioms what_is_left_has_somebody
#print axioms who_settles_for_less
#print axioms a_stop_stops
#print axioms how_it_ends
#print axioms void_stays_void
#print axioms an_owner_leaves_nothing_behind
#print axioms an_old_key_leaves_nothing_behind
#print axioms an_old_reviewer_leaves_nothing_behind
#print axioms an_old_key_names_nobody
#print axioms an_owner_who_let_go
#print axioms a_sovereign_one_changes_by_amendment
#print axioms agreed_says
#print axioms no_other_part_moves_money
#print axioms only_its_guardian_lifts_a_pause_alone
#print axioms an_owner_can_take_it_back
#print axioms the_end_is_the_end
end PowersProof

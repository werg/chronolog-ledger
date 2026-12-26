import Board
open Ui

/-! What is proved says something: the Guard enforces `means` for any app, preconditions catch post-click races,
    open modals mask background elements, and all theorems use only Lean's three standard axioms. -/

namespace Checks
open Board

def known : Known rules := ⟨⟨[⟨"a", "Write the plan", "", "todo", "ann"⟩]⟩, "ann"⟩

example : (rules.apply ⟨[]⟩ ⟨"d", "ann", "a", 0⟩ (.add "Write the plan" "todo")).toOption.map (·.tasks.map (·.title)) = some ["Write the plan"] := by decide
example : (rules.apply known.state ⟨"d", "bob", "b", 0⟩ (.remove "a" "Write the plan")).toOption.isNone := by decide
example : (rules.apply known.state ⟨"d", "ann", "b", 0⟩ (.remove "a" "Write the plan")).toOption.isSome := by decide
/-- Post-click race: if Bob rewrote "Write the plan" to "Contract for Monday", Ann's delete of "Write the plan" is refused. -/
example : (rules.apply ⟨[⟨"a", "Contract for Monday", "", "todo", "ann"⟩]⟩ ⟨"d", "ann", "b", 0⟩ (.remove "a" "Write the plan")).toOption.isNone := by decide
example : (rules.apply known.state ⟨"d", "bob", "b", 0⟩ (.move "a" "Write the plan" "nowhere")).toOption.isNone := by decide

/-- Modal masking: when `editView` (`<Drawer open>`) is open, the background board's "Tasks" heading is masked from `View.Says`. -/
example : ¬(view known { editing := some ⟨"a", "Write the plan", "Write the plan", ""⟩ }).Says "Tasks" := by
  intro h
  simp [view, editView, boardView, cardView, View.all, ui, known, State.find, Model.found, lanes] at h

/-- Somebody can drop a card, and the Guard checks `means` and accepts it. -/
theorem dropped : (view known {}).Did ["Write the plan", "Done"] (.send .action (.move "a" "Write the plan" "done") (some .cleared)) := by
  shown [view, boardView, cardView, Model.found, known, View.all, View.hasModal]
  exact Or.inl ⟨"a", "done", ["Write the plan"], ⟨⟨"todo", "To do"⟩, by simp [lanes], _, ⟨rfl, rfl⟩, rfl, rfl⟩, ["Done"], ⟨⟨"done", "Done"⟩, by simp [lanes], rfl, rfl⟩, rfl, by decide⟩

/-- Even an app that tries to send a disallowed command (removing Bob's card) is stopped by the Guard's `means` check. -/
example : rules.means known.state "bob" (.remove "a" "Write the plan") = none := by decide

end Checks

/-- info: 'Board.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Board.keeps
/-- info: 'Board.same_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Board.same_effect
/-- info: 'Board.in_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Board.in_order
/-- info: 'Ui.Guard.always_means' depends on axioms: [propext] -/
#guard_msgs in #print axioms Ui.Guard.always_means
/-- info: 'Ui.Guard.same_words_same_effect' depends on axioms: [propext] -/
#guard_msgs in #print axioms Ui.Guard.same_words_same_effect
/-- info: 'Ui.Owner.same_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ui.Owner.same_effect
/-- info: 'Ui.Owner.means_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ui.Owner.means_true

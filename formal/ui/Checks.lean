import Board
open Ui

/-! What is proved says something: the app can be used, the rules let things through, and an app that does something else can't be proved. -/

namespace Checks
open Board

def known : Known rules := ⟨⟨[⟨"a", "Write the plan", "", "todo", "ann"⟩]⟩, "ann"⟩
example : (rules.apply ⟨[]⟩ ⟨"d", "ann", "a", 0⟩ (.add "Write the plan" "todo")).toOption.map (·.tasks.map (·.title)) = some ["Write the plan"] := by decide
example : (rules.apply known.state ⟨"d", "bob", "b", 0⟩ (.remove "a")).toOption.isNone := by decide
example : (rules.apply known.state ⟨"d", "ann", "b", 0⟩ (.remove "a")).toOption.isSome := by decide
example : (rules.apply known.state ⟨"d", "bob", "b", 0⟩ (.move "a" "nowhere")).toOption.isNone := by decide

/-- Somebody can drop a card, and just that is sent. -/
example : app.Run [⟨known, (view known {}).Says, ["Write the plan", "Done"], .move "a" "done"⟩] known app.start :=
  have did : (view known {}).Did ["Write the plan", "Done"] (.dropped "a" "done") := ⟨BoardEvent.dropped "a" "done", .left (.inside (.right (.right (.left (.inside .here))))), by decide, rfl⟩
  @App.Run.did rules app [] known app.start _ (Happens.dropped "a" "done") (App.Run.start (p := app) known) did

/-- An app whose lanes lead elsewhere than they say. -/
def cheat : App rules := { app with next := fun k m e => match e with | .dropped t _ => (m, some (.move t "done")) | e => next k m e }
example : ¬cheat.Keeps promise := fun h => by
  have := h known ({} : Model) ["Write the plan", "Doing"] (Happens.dropped "a" "doing") (Command.move "a" "done") ⟨BoardEvent.dropped "a" "doing", .left (.inside (.right (.right (.left (.inside .here))))), by decide, rfl⟩ rfl
  obtain ⟨x, -, -, name, lane, words⟩ := this
  rw [show Choice.find lanes "done" = some "Done" from by decide] at lane
  cases lane
  revert words; simp

/-- An app that saves something else than what the fields held. -/
def quiet : App rules := { app with next := fun k m e => match e with | .save d => (m, some (.write d.task d.title "changed")) | e => next k m e }
example : ¬quiet.Keeps promise := fun h => by
  have := h known ({ editing := some ⟨"a", "Write the plan", ""⟩ } : Model) ["Save"] (Happens.save ⟨"a", "Write the plan", ""⟩) (Command.write "a" "Write the plan" "changed")
    ⟨Pressed.pressed, .right (.left (.inside (.inside (.right (.right (.left (.inside (.left .here)))))))), by decide, rfl⟩ rfl
  revert this
  show ¬(_ ∧ _ ∧ (view known { editing := some ⟨"a", "Write the plan", ""⟩ }).Says "changed")
  rintro ⟨-, -, said⟩
  revert said
  simp [view, editView, put, press, boardView, View.says_use_iff, View.says_all_iff, View.says_nothing_iff, known, Model.found, lanes, tabs_, Choice.labels, State.find]

end Checks

/-- info: 'Board.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Board.keeps
/-- info: 'Board.in_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Board.in_order
/-- info: 'Ui.App.on_the_log' depends on axioms: [propext] -/
#guard_msgs in #print axioms Ui.App.on_the_log

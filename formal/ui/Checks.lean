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
example : app.Run [⟨known, {}, ["Write the plan", "Done"], .move "a" "done"⟩] known {} :=
  have did : (view known {}).Did ["Write the plan", "Done"] (.dropped "a" "done") := ⟨BoardEvent.dropped "a" "done", .left (.inside (.right (.right (.left (.inside .here))))), by decide, rfl⟩
  @App.Run.did app [] known app.start _ (Happens.dropped "a" "done") (App.Run.start (p := app) known) did

/-- An app whose lanes lead elsewhere than they say. -/
def cheat : App := { app with next := fun k m e => match e with | .dropped t _ => (m, some (.move t "done")) | e => next k m e }
example : ¬cheat.Keeps Meant := fun h => by
  have := h known ({} : Model) ["Write the plan", "Doing"] (Happens.dropped "a" "doing") (Command.move "a" "done") ⟨BoardEvent.dropped "a" "doing", .left (.inside (.right (.right (.left (.inside .here))))), by decide, rfl⟩ rfl
  obtain ⟨x, -, -, name, lane, words⟩ := this
  rw [show Choice.find lanes "done" = some "Done" from by decide] at lane
  cases lane
  revert words; simp

end Checks

/-- info: 'Board.from_gesture_to_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Board.from_gesture_to_log
/-- info: 'Board.in_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Board.in_order

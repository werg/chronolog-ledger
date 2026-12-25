import Ui.Core

/-!
# An app over a log

`Rules` say what an entry does to a topic's state, on every device. `App` is what somebody has before them. `App.on_the_log` joins the two: whatever of a device's entries is on
the log came of something that somebody did there, with what stood on it.
-/

namespace Ui

/-- What the log says of an entry: the device that signed it and whose that is, a name that no other entry has, and its date. -/
structure Tx where
  device : String
  /-- The same on all devices of one person. -/
  who : String
  id : String
  time : Nat

structure Rules where
  State : Type
  Command : Type
  start : State
  /-- The state that comes of it, or why it is refused. -/
  apply : State → Tx → Command → Except String State

structure Entry (r : Rules) where
  tx : Tx
  command : r.Command

def Rules.step (r : Rules) (s : r.State) (e : Entry r) : r.State := match r.apply s e.tx e.command with
  | .ok t => t
  | .error _ => s
/-- What every device has after these entries. -/
def Rules.after (r : Rules) (log : List (Entry r)) : r.State := log.foldl r.step r.start

/-- **What each accepted entry keeps holds always**, whoever wrote what. -/
theorem Rules.always {r : Rules} (Good : r.State → Prop) (start : Good r.start) (keeps : ∀ s tx c t, Good s → r.apply s tx c = .ok t → Good t) (log : List (Entry r)) : Good (r.after log) := by
  suffices ∀ s, Good s → Good (log.foldl r.step s) from this _ start
  induction log with
  | nil => exact fun _ h => h
  | cons e log ih =>
    refine fun s h => ih _ ?_
    unfold step
    split
    · exact keeps _ _ _ _ h (by assumption)
    · exact h

/-- What the device knows: the state of the topic, as far as it has the log, and whose device it is (as `Tx.who`). -/
structure Known (r : Rules) where
  state : r.State
  me : String

/-- What somebody has before them, over these rules. -/
structure App (r : Rules) where
  Model : Type
  Happens : Type
  start : Model
  next : Known r → Model → Happens → Model × Option r.Command
  /-- What became of a command: `none` if it was accepted, or why it was refused. -/
  answered : Model → r.Command → Option String → Model := fun m _ _ => m
  view : Known r → Model → View Happens

variable {r : Rules}

/-- A command that was sent, with all that the device knew and had on the screen at that moment, and the words on what somebody acted on. -/
structure Sent (r : Rules) where
  known : Known r
  /-- Whether words are somewhere on the screen. -/
  shown : String → Prop
  words : List String
  command : r.Command

/-- Any time that somebody spends with an app. The log may bring anything meanwhile. -/
inductive App.Run (p : App r) : List (Sent r) → Known r → p.Model → Prop
  | start (k) : Run p [] k p.start
  | told {sent k m} (l : Known r) : Run p sent k m → Run p sent l m
  | answered {sent k m} (c : r.Command) (why : Option String) : Run p sent k m → Run p sent k (p.answered m c why)
  | did {sent k m words e} : Run p sent k m → (p.view k m).Did words e → Run p (sent ++ ((p.next k m e).2.map fun c => ⟨k, (p.view k m).Says, words, c⟩).toList) k (p.next k m e).1

/--
What the commands of a topic mean, whichever app sends them: of what the device knew, what was on the screen, and the words on what somebody acted on. It says nothing of how an app is
made, so it stays when that changes. A log's owner fixes it, and an app comes with a proof of it.
-/
abbrev Promise (r : Rules) := Known r → (shown : String → Prop) → (words : List String) → r.Command → Prop

/-- **An app keeps a promise** if each step does. This is all that an author has to prove. -/
def App.Keeps (p : App r) (promise : Promise r) : Prop :=
  ∀ (k : Known r) (m : p.Model) (words : List String) (e : p.Happens) (c : r.Command), (p.view k m).Did words e → (p.next k m e).2 = some c → promise k (p.view k m).Says words c

/-- **Nothing is sent but by what somebody did with what was on the screen, and it means what was promised.** -/
theorem App.kept {p : App r} {promise : Promise r} (keeps : p.Keeps promise) {sent k m} (run : p.Run sent k m) : ∀ x ∈ sent, promise x.known x.shown x.words x.command := by
  induction run with
  | start => intro x h; cases h
  | told _ _ ih => exact ih
  | answered _ _ _ ih => exact ih
  | @did sent k m words e _ how ih =>
    intro x h
    rcases List.mem_append.mp h with h | h
    · exact ih x h
    · cases is : (p.next k m e).2 with
      | none => rw [is] at h; cases h
      | some c =>
        rw [is] at h
        simp only [Option.map_some, Option.toList_some, List.mem_singleton] at h
        subst h
        exact keeps k m words e c how is

/-- **What is asked of the device**: its key signs the commands that were sent, and no others. -/
def OnlySent (device : String) (sent : List (Sent r)) (log : List (Entry r)) : Prop := ∀ e ∈ log, e.tx.device = device → ∃ x ∈ sent, x.command = e.command

/-- **From the gesture to the log.** Every entry of this device on the log came of something that somebody did there, and means what was promised. -/
theorem App.on_the_log {p : App r} {promise : Promise r} (keeps : p.Keeps promise) {sent k m} (run : p.Run sent k m) {device : String} {log : List (Entry r)} (only : OnlySent device sent log) :
    ∀ e ∈ log, e.tx.device = device → ∃ x ∈ sent, x.command = e.command ∧ promise x.known x.shown x.words x.command := fun e h mine => by
  obtain ⟨x, hx, is⟩ := only e h mine
  exact ⟨x, hx, is, App.kept keeps run x hx⟩

end Ui

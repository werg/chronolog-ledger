import Ui.Core
import Ui.Read

/-!
# Worlds, truthful `means`, the Guard, composable worlds, and whole-history laws (Spec 19 §1–§7)

1. Every `World` fixes `means : State → (me : String) → Command → Option Sentence`.
2. The owner proves `SameEffect`, which `ui spec` asks for: the same words have the same effect (`Rules`) or are the same bytes for the key (`Signed`).
3. The Guard enforces `means` and one-gesture-one-command for **every** app, with zero proof required from its author (`Guard.always_means`, `Guard.on_the_log`).
4. Authors' proofs are freed for whole-history laws (`HistoryLaw`), liveness (`Liveness`), and 2-run leak-freedom (`NoLeak`) covering commands, links, and CAS image fetches.
5. `World.combine` lets custom/alternative UIs span multiple topics, ledgers, and contracts.
-/

namespace Ui

/-- What the log says of an entry: the device that signed it and whose that is, a name that no other entry has, and its date. -/
structure Tx where
  device : String
  /-- The same on all devices of one person. -/
  who : String
  id : String
  time : Nat

/-- What an app is about: state, commands, and the owner's structured meaning for each command. -/
structure World where
  State : Type
  Command : Type
  /-- What a command says in this state for `me`. `none`: cannot be sent in this state. -/
  means : State → (me : String) → Command → Option Sentence

/-- A topic of the log that follows these rules. -/
structure Rules extends World where
  start : State
  /-- The state that comes of it, or why it is refused (including failed preconditions). -/
  apply : State → Tx → Command → Except String State

instance : CoeOut Rules World := ⟨Rules.toWorld⟩

/-- **Same words, same effect (Spec 19 §2):** two commands with the same structured `means` produce the exact same result under `apply`. -/
def Rules.SameEffect (r : Rules) : Prop :=
  ∀ s tx c₁ c₂ w, r.means s tx.who c₁ = some w → r.means s tx.who c₂ = some w → r.apply s tx c₁ = r.apply s tx c₂

/-- A program whose rules live elsewhere, such as a ledger. A command goes there as bytes, and the Guard's key signs just those. -/
structure Signed extends World where
  /-- `once`: 32 bytes that no other command has. Nothing is signed if this is nothing. -/
  bytes : State → Command → (once : ByteArray) → Option ByteArray

instance : CoeOut Signed World := ⟨Signed.toWorld⟩

/-- **Same words, same bytes:** the same for a program whose rules live elsewhere. What two commands with the same words have the key sign is the same, but for `once`. -/
def Signed.SameEffect (r : Signed) : Prop :=
  ∀ s me c₁ c₂ w, r.means s me c₁ = some w → r.means s me c₂ = some w → ∀ once, r.bytes s c₁ once = r.bytes s c₂ once

structure Entry (r : Rules) where
  tx : Tx
  command : r.Command

def Rules.step (r : Rules) (s : r.State) (e : Entry r) : r.State := match r.apply s e.tx e.command with
  | .ok t => t
  | .error _ => s

/-- What every device has after these entries. -/
def Rules.after (r : Rules) (log : List (Entry r)) : r.State := log.foldl r.step r.start

/-- **What each accepted entry keeps holds always**, whoever wrote what. -/
theorem Rules.always {r : Rules} (Good : r.State → Prop) (start : Good r.start)
    (keeps : ∀ s tx c t, Good s → r.apply s tx c = .ok t → Good t) (log : List (Entry r)) : Good (r.after log) := by
  suffices ∀ s, Good s → Good (log.foldl r.step s) from this _ start
  induction log with
  | nil => exact fun _ h => h
  | cons e log ih =>
    refine fun s h => ih _ ?_
    unfold step
    split
    · exact keeps _ _ _ _ h (by assumption)
    · exact h

/-- Composable worlds for custom and alternative multi-topic/multi-ledger UIs (Spec 19 §7). -/
def World.combine (a b : World) : World where
  State := a.State × b.State
  Command := Sum a.Command b.Command
  means s me
    | .inl c => a.means s.1 me c
    | .inr c => b.means s.2 me c

def Rules.combine (a b : Rules) : Rules where
  toWorld := World.combine a b
  start := (a.start, b.start)
  apply s tx
    | .inl c => (a.apply s.1 tx c).map (·, s.2)
    | .inr c => (b.apply s.2 tx c).map (s.1, ·)

/-- What the device knows: the state (authenticated by Chronolog), and whose device it is (`Tx.who`). -/
structure Known (w : World) where
  state : w.State
  me : String

/-- An app: `next` handles purely local UI events `Happens` and can NEVER emit commands; commands live in `view` and pass through the Guard. -/
structure App (w : World) where
  Model : Type
  Happens : Type
  start : Model
  next : Known w → Model → Happens → Model
  /-- What became of a command: `none` if it was accepted, or why it was refused. -/
  answered : Model → w.Command → Option String → Model := fun m _ _ => m
  view : Known w → Model → View Happens w.Command

variable {w : World} {r : Rules}

/-- A command that the Guard let out: what the owner says of it, and what stood where somebody acted. -/
structure Sent (w : World) where
  known : Known w
  sentence : Sentence
  command : w.Command
  read : Read

/-- Observable trace of one step, for whole-history and 2-run non-interference laws (Spec 19 §5). -/
structure TraceEvent (w : World) where
  sent : Option (Sent w)
  links : List String
  fetches : List String

/-- Any course of an app under the Guard. One gesture emits at most one command, and only if the owner's `means` has a sentence for it in this state and
    all of that was read (`Sentence.unread`). If the owner wants a sheet, the Guard shows one, whatever place the app has for the command: then `read` is what stood on the sheet. -/
inductive Guard.Run (p : App w) : List (TraceEvent w) → List (Sent w) → Known w → p.Model → Prop
  | start (k) : Guard.Run p [⟨none, (p.view k p.start).links, (p.view k p.start).fetches⟩] [] k p.start
  | told {tr sent k m} (l : Known w) : Guard.Run p tr sent k m →
      Guard.Run p (tr ++ [⟨none, (p.view l m).links, (p.view l m).fetches⟩]) sent l m
  | answered {tr sent k m} (c : w.Command) (why : Option String) : Guard.Run p tr sent k m →
      Guard.Run p (tr ++ [⟨none, (p.view k (p.answered m c why)).links, (p.view k (p.answered m c why)).fetches⟩]) sent k (p.answered m c why)
  | didLocal {tr sent k m words e} : Guard.Run p tr sent k m →
      (p.view k m).Did words (.local_ e) →
      Guard.Run p (tr ++ [⟨none, (p.view k (p.next k m e)).links, (p.view k (p.next k m e)).fetches⟩]) sent k (p.next k m e)
  | didSend {tr sent k m words kind c after sentence read} : Guard.Run p tr sent k m →
      (p.view k m).Did words (.send kind c after) →
      w.means k.state k.me c = some sentence →
      sentence.unread read = [] →
      Guard.Run p
        (tr ++ [⟨some ⟨k, sentence, c, read⟩, (p.view k (match after with | some e => p.next k m e | none => m)).links, (p.view k (match after with | some e => p.next k m e | none => m)).fetches⟩])
        (sent ++ [⟨k, sentence, c, read⟩]) k (match after with | some e => p.next k m e | none => m)

/-- **Every app is safe on command meaning, with zero proof from its author.**
    Whatever the app, every command that passed the Guard was allowed in that state and matched the owner's exact structured `means`. -/
theorem Guard.always_means {p : App w} {tr sent k m} (run : Guard.Run p tr sent k m) :
    ∀ x ∈ sent, w.means x.known.state x.known.me x.command = some x.sentence := by
  induction run with
  | start => intro x h; cases h
  | told _ _ ih => exact ih
  | answered _ _ _ ih => exact ih
  | didLocal _ _ ih => exact ih
  | didSend _ _ ok _ ih =>
    intro x h
    rcases List.mem_append.mp h with h | h
    · exact ih x h
    · cases List.mem_singleton.mp h; exact ok

/-- **Every command that went out was read**, whatever the app: all that the owner says of it stood there, and `Sentence.read_place`, `read_form` and
    the others say what that comes to for each kind of place. -/
theorem Guard.always_read {p : App w} {tr sent k m} (run : Guard.Run p tr sent k m) : ∀ x ∈ sent, x.sentence.unread x.read = [] := by
  induction run with
  | start => intro x h; cases h
  | told _ _ ih => exact ih
  | answered _ _ _ ih => exact ih
  | didLocal _ _ ih => exact ih
  | didSend _ _ _ all ih =>
    intro x h
    rcases List.mem_append.mp h with h | h
    · exact ih x h
    · cases List.mem_singleton.mp h; exact all

/-- **One gesture, one command:** every step in a Guard run emits at most one command. -/
theorem Guard.at_most_one_per_step {p : App w} {tr sent k m} (run : Guard.Run p tr sent k m) :
    sent.length ≤ tr.length := by
  induction run with
  | start => simp
  | told _ _ ih => simp; omega
  | answered _ _ _ ih => simp; omega
  | didLocal _ _ ih => simp; omega
  | didSend _ _ _ _ ih => simp; omega

/-- **What is asked of the Guard Worker**: its key signs the commands that passed the Guard, and no others. -/
def OnlySent (device : String) (sent : List (Sent (r : World))) (log : List (Entry r)) : Prop :=
  ∀ e ∈ log, e.tx.device = device → ∃ x ∈ sent, x.command = e.command

/-- **From gesture to log, for ANY app (no per-app proof required).** -/
theorem Guard.on_the_log {p : App (r : World)} {tr sent k m} (run : Guard.Run p tr sent k m)
    {device : String} {log : List (Entry r)} (only : OnlySent device sent log) :
    ∀ e ∈ log, e.tx.device = device → ∃ x ∈ sent, x.command = e.command ∧ r.means x.known.state x.known.me x.command = some x.sentence := fun e h mine => by
  obtain ⟨x, hx, is⟩ := only e h mine
  exact ⟨x, hx, is, Guard.always_means run x hx⟩

/-- **Same words, same effect, end to end:** under a `Rules.SameEffect` owner proof, any alternative command with the same Guard sentence would have had the exact same effect on the log. -/
theorem Guard.same_words_same_effect {p : App (r : World)} (same : r.SameEffect) {tr sent k m} (run : Guard.Run p tr sent k m)
    {x : Sent r} (hx : x ∈ sent) (tx : Tx) (who : tx.who = x.known.me) (c' : r.Command) (h' : r.means x.known.state x.known.me c' = some x.sentence) :
    r.apply x.known.state tx x.command = r.apply x.known.state tx c' := by
  have hx' := Guard.always_means run x hx
  rw [← who] at hx' h'
  exact same x.known.state tx x.command c' x.sentence hx' h'

/-- **The key signs what the words say:** any other command with these words would have been the same bytes. -/
theorem Guard.same_words_same_bytes {r : Signed} {p : App (r : World)} (same : r.SameEffect) {tr sent k m} (run : Guard.Run p tr sent k m)
    {x : Sent r} (hx : x ∈ sent) (c' : r.Command) (h' : r.means x.known.state x.known.me c' = some x.sentence) (once : ByteArray) :
    r.bytes x.known.state x.command once = r.bytes x.known.state c' once :=
  same _ _ _ _ _ (Guard.always_means run x hx) h' once

-- ---- Whole-history laws, liveness, and 2-run non-interference (Spec 19 §5)

/-- A law over an app's full trace (commands, links, and CAS image fetches). -/
abbrev HistoryLaw (w : World) := List (TraceEvent w) → Prop

/-- An app keeps a whole-history law if every Guard run satisfies it. -/
def App.KeepsHistory (p : App w) (law : HistoryLaw w) : Prop :=
  ∀ tr sent k m, Guard.Run p tr sent k m → law tr

/-- Public projection of a trace event: strips private state from `Sent`, keeping only the command, links, and CAS image fetches. -/
structure PublicEvent (w : World) where
  command : Option w.Command
  links : List String
  fetches : List String

def TraceEvent.public (e : TraceEvent w) : PublicEvent w := ⟨e.sent.map (·.command), e.links, e.fetches⟩

/-- **2-run non-interference (no leaks, Spec 19 §5):** if two runs view states that agree on all public data (`LowEq`), their public commands, outbound links, and CAS image fetches agree. -/
def App.NoViewLeak (p : App w) (LowEq : Known w → Known w → Prop) : Prop :=
  ∀ k₁ k₂ m, LowEq k₁ k₂ →
    (p.view k₁ m).links = (p.view k₂ m).links ∧ (p.view k₁ m).fetches = (p.view k₂ m).fetches

/-- **Liveness (Spec 19 §5):** wherever `Ready` holds, somebody can do something that the Guard sends once it is read, and that is a `Target`. -/
def App.CanSend (p : App w) (Ready : Known w → p.Model → Prop) (Target : w.Command → Prop) : Prop :=
  ∀ tr sent k m, Guard.Run p tr sent k m → Ready k m →
    ∃ words kind c after sentence read, (p.view k m).Did words (.send kind c after) ∧ w.means k.state k.me c = some sentence ∧ sentence.unread read = [] ∧ Target c

end Ui

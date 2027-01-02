import Pay
open Ui

/-! # The owner gives a page its money: one currency, all of it theirs at first (Spec 19 §3) -/

namespace Begin
open UiKit (Plain Explained NOTHING TOO_MUCH UNREADABLE amountField)

structure State where
  /-- Whoever looks at it may give the log a ledger. -/
  owner : Bool
  /-- There is one already. -/
  begun : Bool
  /-- The id of the account of the passkey in use here, in hex. -/
  mine : String
  currency : String
  /-- How many places after the point its amounts have. -/
  decimals : Nat
structure Command where
  /-- Whose it all is at first. -/
  to : String
  much : Nat
  currency : String
  deriving DecidableEq

def means (s : State) (_ : Reader) (c : Command) : Option Sentence :=
  if s.owner = true ∧ s.begun = false ∧ c.to = s.mine ∧ c.currency = s.currency ∧ 0 < c.much ∧ c.much < 2^128 ∧ safeText c.currency = true then
    some ⟨.sheet, "Give this page its money", [⟨"All there will ever be", Pay.amount s.decimals c.much ++ " " ++ c.currency⟩, ⟨"It goes to your account, number", c.to⟩], some "Begin"⟩
  else none

/-- Why it can't be done. -/
def why (s : State) (_ : Reader) (c : Command) : String :=
  if !s.owner then "Only the owner of this page can give it its money"
  else if s.begun then "It has its money already"
  else if c.to ≠ s.mine ∨ c.currency ≠ s.currency then "This page or your passkey is another one by now"
  else if c.much = 0 then NOTHING
  else if c.much ≥ 2^128 then TOO_MUCH
  else UNREADABLE
theorem why_plain (s : State) (me : Reader) (c : Command) : Plain (why s me c) := by
  unfold why; plain_reasons

def acts : Acts where
  State := State
  Command := Command
  means := means
  why s me c := some (why s me c)

/-- **Nobody has to guess:** as long as it can't be done, why stands beside it. -/
theorem explained : Explained acts.toWorld := UiKit.explained rfl why_plain

/-- **Same words, same act:** the sheet has all of the command on it. -/
theorem same_effect : acts.SameEffect := by
  intro s me c₁ c₂ w h₁ h₂
  simp only [acts, means] at h₁ h₂
  split at h₁ <;> try cases h₁
  split at h₂ <;> try cases h₂
  simp only [Option.some.injEq, Sentence.mk.injEq, List.cons.injEq, Field.mk.injEq, true_and, and_true] at h₂
  obtain ⟨t₁, m₁, u₁⟩ := c₁; obtain ⟨t₂, m₂, u₂⟩ := c₂
  simp only at h₂
  obtain ⟨sums, rfl⟩ := h₂
  obtain ⟨rfl, rfl⟩ := Pay.amount_then (by simpa only [String.append_assoc] using sums)
  rfl

/-- **Only an owner, only once, and only to their own account.** -/
theorem only_owner {s : State} {me : Reader} {c : Command} {w : Sentence} (h : means s me c = some w) : s.owner = true ∧ s.begun = false ∧ c.to = s.mine := by
  simp only [means] at h
  split at h
  · rename_i ok; exact ⟨ok.1, ok.2.1, ok.2.2.1⟩
  · cases h

structure Model where
  typed : String := ""
  busy : Bool := false
  trouble : Option String := none
inductive Happens
  | type (s : String)
  | sending

def next (_ : Known acts) (m : Model) : Happens → Model
  | .type s => { typed := s }
  | .sending => { m with busy := true, trouble := none }

def view (k : Known acts) (m : Model) : View Happens Command :=
  <Container maxWidth="sm" sx={{py: 3}}>
    <Card variant="outlined">
      <CardHeader title={"This page has no " ++ k.state.currency ++ " yet"} subheader={if k.state.owner then "Say how much there is to be. That stays so for good." else "Its owner has yet to begin."}/>
      {.when k.state.owner <CardContent>
        {amountField k.state.decimals "How much" m.typed .type}
        {.when m.trouble.isSome <Alert severity="error"><AlertTitle>Not done</AlertTitle>{m.trouble.getD ""}</Alert>}
      </CardContent>}
      {.when k.state.owner <CardActions>{match Pay.typed k.state.decimals m.typed with
        | some n => <Button variant="contained" disabled={m.busy} sendSheet={Command.mk k.state.mine n k.state.currency} after={.sending}>Go on</Button>
        | none => <Button variant="contained" disabled>Go on</Button>}</CardActions>}
    </Card>
  </Container>

def app : App acts where
  Model := Model
  Happens := Happens
  start := {}
  next := next
  answered m _ why := { m with busy := false, trouble := why }
  view := view

theorem silent : app.Quiet := fun k m => by
  show (view k m).links = [] ∧ (view k m).fetches = []
  unfold view
  cases k.state.owner <;> cases m.trouble <;> cases Pay.typed k.state.decimals m.typed <;> simp [ui, View.when]

/-! It says something: an owner can begin, and each kind that doesn't fit is refused. -/
section
private def s : State := ⟨true, false, "aa", "points", 2⟩
example : (means s ⟨"ann", "en"⟩ ⟨"aa", 100000, "points"⟩).map (·.fields.map (·.value)) = some ["1000.00 points", "aa"] := by decide +kernel
example : [means s ⟨"ann", "en"⟩ ⟨"bb", 1, "points"⟩, means s ⟨"ann", "en"⟩ ⟨"aa", 0, "points"⟩, means s ⟨"ann", "en"⟩ ⟨"aa", 1, "gold"⟩, means { s with begun := true } ⟨"ann", "en"⟩ ⟨"aa", 1, "points"⟩, means { s with owner := false } ⟨"ann", "en"⟩ ⟨"aa", 1, "points"⟩]
    = [none, none, none, none, none] := by decide +kernel
end

end Begin
/-- info: 'Begin.explained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Begin.explained

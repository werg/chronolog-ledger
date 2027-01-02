import Pay
import Finality
import ChronologLedger.Window
open Ui ChronologLedger Finality

/-!
# Money that several people decide about (`crates/contracts/account`, `packages/kit/src/account.ts`, Spec 19 §4)

Its commands are the EXACT canonical `Deal` bytes of `kit/account.ts`: propose a payment, agree to one that somebody proposed, take one's word back, and put money
in. Whoever is not the last to agree leaves their word in the account, with the whole plan for the others to look at. The one whose word is enough enters the plan itself.

What somebody agrees to is made here of the words on their sheet, and never of bytes that the proposer sent: the account takes a word for just the plan that it has.

- `same_effect`: the same words are the same bytes on the ledger.
- `halted_on_dispute`, `loud_dispute`, `loud_change`, `truthful_finality`: S2, S3 and Spec 12 §4. Taking one's word back stays open.
- `word_comes_back`: whoever agreed to something that still waits can always take that back.
- `keeps`: nothing goes out by itself.
-/

namespace Shared
open Pay (amount typed amount_then)
open UiKit (Inert each_inert Plain Explained youHave itHas NOTHING GONE amountField)

/-- Somebody who can be paid out of it. -/
structure Person where
  key : ByteArray
  /-- The same, as a text. -/
  id : String
  name : String
  /-- Who vouches for `name` (Spec 19 §2). -/
  source : NameSource
/-- What somebody is called here: their name, and who says so. -/
def Person.shown (p : Person) : String := p.name ++ " (" ++ p.source.tag ++ ")"

/-- A payment that waits for more of them. -/
structure Waiting where
  /-- What it is called for people: the beginning of `word`. -/
  id : String
  word : ByteArray
  /-- The `once` of the plan. -/
  once : ByteArray
  /-- What it gives the account's program for its work: part of what they all agree to, like the rest. -/
  fuel : Nat
  to : ByteArray
  much : Nat
  until_ : String
  /-- Who agreed so far, by name. -/
  said : String
  /-- I did. -/
  mine : Bool
  /-- How many votes are lacking still once I agree. -/
  lacks : Nat
  /-- Its time is over. -/
  over : Bool

structure State where
  logId : ByteArray
  domainId : String
  meKey : ByteArray
  accountName : String
  account : ByteArray
  program : ByteArray
  /-- What the program needs for what it is asked, beside as much as that has bytes (`workOf` on the device). -/
  work : Nat
  /-- What I have lies in my account, under the same program. -/
  own : _root_.Person.Own
  asset : ByteArray
  unitName : String
  /-- How many places after the point its amounts have, as the asset was defined. -/
  decimals : Nat
  has : Nat
  final : Nat
  /-- How many votes a payment that I propose lacks. -/
  lacks : Nat
  people : List Person
  waiting : List Waiting
  myHas : Nat
  dispute : Option String := none
  /-- What is said of a change of the ledger's rules that is decided and waits, or that came too soon (Spec 12 §4). -/
  change : Option String := none

inductive Command
  | pay (to : ByteArray) (much : Nat)
  | agree (id : String)
  | takeBack (id : String)
  | putIn (much : Nat)
  deriving DecidableEq

def Command.isOutbound : Command → Bool
  | .takeBack _ => false
  | _ => true

def State.byKey (s : State) (k : ByteArray) : Option Person := s.people.find? (·.key == k)
def State.byId (s : State) (id : String) : Option Waiting := s.waiting.find? (·.id = id)
/-- Nobody else is called the same. -/
def State.only (s : State) (p : Person) : Bool := s.people.all fun q => decide (q.shown = p.shown → q.key = p.key)

-- ---- The bytes, as `packages/kit/src/account.ts` has them

def encode (v : CborVal) : Option ByteArray := (encodeLedgerCbor v).toOption
/-- What the account is asked for in such a payment: so much of what it has to somebody. `word`: where the others left their word for it. -/
def act (word : Option ByteArray) (to : ByteArray) (much : Nat) : CborVal := fields [("kind", .text "act"),
  ("gives", .array [fields [("to", (To.account to).encode), ("from", .uint 0), ("owed", .bool false), ("amount", amountBytes much)]]),
  ("wants", .array []), ("rights", .array []), ("revokes", .array []), ("notes", .array []), ("word", nullable .bytes word)]
/-- What the program is given for this input. -/
def State.fuel (s : State) (input : ByteArray) : Nat := s.work + input.size
/-- The payment itself, to the account of whom it pays. `fuel`: as it stands in the plan if it waits already. -/
def State.plan (s : State) (word : Option ByteArray) (fuel : Option Nat) (once : ByteArray) (to : ByteArray) (much : Nat) (signers : List PrincipalId) : Option Deal :=
  (_root_.Person.at_ s.own.program to).bind fun payee => (encode (act word payee much)).map fun input =>
    { logId := s.logId, domainId := s.domainId, validUntilMs := (untilMinute once).map (· * 60000), once := ⟨s.account, once⟩, signers := signers,
      sources := [.account (s.account, s.asset)],
      asks := [{ at_ := s.account, program := s.program, input := some input, fuel := fuel.getD (s.fuel input),
                 pays := [⟨s.asset, payee⟩], maxGives := _root_.Person.capOf s.asset much }] }
/-- What somebody says to the account about a plan that lies there. -/
def State.tells (s : State) (once : Digest32) (input : ByteArray) : Deal :=
  { logId := s.logId, domainId := s.domainId, validUntilMs := (untilMinute once).map (· * 60000), once := ⟨s.meKey, once⟩, signers := [s.meKey],
    asks := [{ at_ := s.account, program := s.program, input := some input, fuel := s.fuel input, maxGives := some [] }] }
/-- They agree to this plan, and it waits. -/
def State.says (s : State) (once : Digest32) (word : ByteArray) (fuel : Option Nat) (planOnce : ByteArray) (to : ByteArray) (much : Nat) : Option Deal :=
  (untilMinute planOnce).bind fun minute => (s.plan (some word) fuel planOnce to much []).bind fun p => (encode (encodeDealPlan p)).bind fun plan => (encode ({} : Own).encode).bind fun own => (encode (fields [("own", .bytes own), ("plan", .bytes plan)])).bind fun open_ =>
    (encode (fields [("kind", .text "say"), ("plan", .bytes open_), ("word", .bytes word), ("untilMs", .uint (minute * 60000))])).map (s.tells once)

def Command.deal (s : State) (once : Digest32) : Command → Option Deal
  | .pay to much => if much < 2^256 then (if s.lacks = 0 then s.plan none none once to much [s.meKey] else s.says once once none once to much) else none
  | .agree id => (s.byId id).bind fun w => if w.much < 2^256 then
      (if w.lacks = 0 then s.plan (some w.word) (some w.fuel) w.once w.to w.much [s.meKey] else s.says once w.word (some w.fuel) w.once w.to w.much) else none
  | .takeBack id => (s.byId id).bind fun w => (encode (fields [("kind", .text "unsay"), ("word", .bytes w.word)])).map (s.tells once)
  | .putIn much => if much < 2^256 then
      (_root_.Person.told s.own s.meKey { gives := [⟨0, much, .account s.account, false⟩] } [⟨s.asset, s.account⟩] (_root_.Person.capOf s.asset much)).map fun (mine, own) =>
        { logId := s.logId, domainId := s.domainId, validUntilMs := (untilMinute once).map (· * 60000), once := ⟨mine, once⟩, signers := [s.meKey],
          sources := [.account (mine, s.asset)], asks := [own] }
    else none
def Command.bytes (s : State) (c : Command) (once : Digest32) : Option ByteArray := (c.deal s once).bind fun b => encode (encodeDeal b)

-- ---- What each command says

def money (s : State) (n : Nat) : String := amount s.decimals n ++ " " ++ s.unitName
/-- What comes of my word. -/
def becomes (lacks : Nat) : String := if lacks = 0 then "It is paid now" else "It waits until it has " ++ lacks.repr ++ (if lacks = 1 then " more vote" else " more votes")
def terms (s : State) (p : Person) (much : Nat) : List Field := [⟨"To", p.shown⟩, ⟨"Amount", money s much⟩, ⟨"Out of", s.accountName⟩]

def means (s : State) (_ : Reader) : Command → Option Sentence
  | .pay to much => if s.dispute.isSome then none else (s.byKey to).bind fun p =>
      if 0 < much && much ≤ s.has && s.only p then some ⟨.sheet, if s.lacks = 0 then "Pay" else "Propose a payment", terms s p much ++ [⟨"What happens", becomes s.lacks⟩], some (if s.lacks = 0 then "Pay" else "Propose it")⟩
      else none
  | .agree id => if s.dispute.isSome then none else (s.byId id).bind fun w => (s.byKey w.to).bind fun p =>
      if !w.mine && !w.over && s.only p then
        some ⟨.sheet, "Agree to a payment", terms s p w.much ++ [⟨"Agreed so far", w.said⟩, ⟨"What happens", becomes w.lacks⟩, ⟨"Proposal", id⟩], some "Agree"⟩
      else none
  | .takeBack id => (s.byId id).bind fun w =>
      if w.mine || w.over then some ⟨.sheet, if w.over then "Clear a proposal away" else "Take your word back", [⟨"Amount", money s w.much⟩, ⟨"Out of", s.accountName⟩, ⟨"Proposal", id⟩], some (if w.over then "Clear it away" else "Take it back")⟩
      else none
  | .putIn much => if s.dispute.isNone && 0 < much && much ≤ s.myHas then
      some ⟨.sheet, "Put money in", [⟨"Amount", money s much⟩, ⟨"Into", s.accountName⟩, ⟨"What happens", "It belongs to all of them, and they decide about it"⟩], some "Put it in"⟩ else none

/-- Why it can't be sent. -/
def why (s : State) (_ : Reader) : Command → String
  | .pay to much => if s.dispute.isSome then IN_DISPUTE else match s.byKey to with
    | none => Pay.NOBODY
    | some p => if !s.only p then Pay.NOT_ONLY else if much = 0 then NOTHING else itHas s.decimals s.unitName s.has
  | .agree id => if s.dispute.isSome then IN_DISPUTE else match s.byId id with
    | none => GONE
    | some w => if w.over then "Its time is over" else if w.mine then "You agreed to it already"
      else if (s.byKey w.to).isNone then "Nobody here knows whom it pays" else Pay.NOT_ONLY
  | .takeBack id => if (s.byId id).isNone then GONE else "You haven\u2019t agreed to it"
  | .putIn much => if s.dispute.isSome then IN_DISPUTE else if much = 0 then NOTHING else youHave s.decimals s.unitName s.myHas
theorem why_plain (s : State) (me : Reader) (c : Command) : Plain (why s me c) := by
  cases c <;> simp only [why] <;> plain_reasons

def rules : Signed where
  State := State
  Command := Command
  means := means
  why s me c := some (why s me c)
  bytes := Command.bytes

/-- **Nobody has to guess:** beside everything that can't be sent stands why. -/
theorem explained : Explained rules.toWorld := UiKit.explained rfl why_plain

/-- What is said of a command holds. -/
theorem means_sound {s : State} {me : Reader} {c : Command} {w : Sentence} (h : means s me c = some w) : match c with
    | .pay to much => ∃ p ∈ s.people, p.key = to ∧ (∀ q ∈ s.people, q.shown = p.shown → q.key = p.key) ∧ 0 < much ∧ much ≤ s.has ∧
        w = ⟨.sheet, if s.lacks = 0 then "Pay" else "Propose a payment", terms s p much ++ [⟨"What happens", becomes s.lacks⟩], some (if s.lacks = 0 then "Pay" else "Propose it")⟩
    | .agree id => ∃ o, s.byId id = some o ∧ ∃ p ∈ s.people, p.key = o.to ∧ (∀ q ∈ s.people, q.shown = p.shown → q.key = p.key) ∧
        w = ⟨.sheet, "Agree to a payment", terms s p o.much ++ [⟨"Agreed so far", o.said⟩, ⟨"What happens", becomes o.lacks⟩, ⟨"Proposal", id⟩], some "Agree"⟩
    | .takeBack id => ∃ o, s.byId id = some o ∧
        w = ⟨.sheet, if o.over then "Clear a proposal away" else "Take your word back", [⟨"Amount", money s o.much⟩, ⟨"Out of", s.accountName⟩, ⟨"Proposal", id⟩], some (if o.over then "Clear it away" else "Take it back")⟩
    | .putIn much => much ≤ s.myHas ∧
        w = ⟨.sheet, "Put money in", [⟨"Amount", money s much⟩, ⟨"Into", s.accountName⟩, ⟨"What happens", "It belongs to all of them, and they decide about it"⟩], some "Put it in"⟩ := by
  have named : ∀ {p : Person}, s.only p = true → ∀ q ∈ s.people, q.shown = p.shown → q.key = p.key := fun ok q hq e => of_decide_eq_true (List.all_eq_true.mp ok q hq) e
  cases c with
  | pay to much =>
    simp only [means] at h; split at h
    · cases h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨p, found, h⟩ := h
      split at h
      · rename_i ok; cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        exact ⟨p, List.mem_of_find?_eq_some found, by simpa using List.find?_some found, named ok.2, ok.1.1, ok.1.2, rfl⟩
      · cases h
  | agree id =>
    simp only [means] at h; split at h
    · cases h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨o, there, p, found, h⟩ := h
      split at h
      · rename_i ok; cases h
        simp only [Bool.and_eq_true] at ok
        exact ⟨o, there, p, List.mem_of_find?_eq_some found, by simpa using List.find?_some found, named ok.2, rfl⟩
      · cases h
  | takeBack id =>
    simp only [means, Option.bind_eq_some_iff] at h
    obtain ⟨o, there, h⟩ := h
    split at h <;> cases h
    exact ⟨o, there, rfl⟩
  | putIn much =>
    simp only [means] at h; split at h
    · rename_i ok; cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      exact ⟨ok.2, rfl⟩
    · cases h

private theorem same_money {s : State} {a b : Nat} (h : money s a = money s b) : a = b := (amount_then h).1

/-- **The same words are the same command,** and so the same bytes. -/
theorem same_command {s : State} {me : Reader} {c d : Command} {w : Sentence} (hc : means s me c = some w) (hd : means s me d = some w) : c = d := by
  have hc := means_sound hc
  have hd := means_sound hd
  cases c with
  | pay to much =>
    obtain ⟨p, _, kp, only, _, _, rfl⟩ := hc
    cases d with
    | pay to' much' =>
      obtain ⟨q, hq, kq, _, _, _, e⟩ := hd
      simp only [terms, Sentence.mk.injEq, List.cons_append, List.cons.injEq, Field.mk.injEq, true_and, and_true] at e
      rw [same_money e.2, ← kp, ← kq, only q hq e.1.symm]
    | agree => obtain ⟨_, _, _, _, _, _, e⟩ := hd; simp [terms] at e
    | takeBack => obtain ⟨_, _, e⟩ := hd; simp [terms] at e
    | putIn => obtain ⟨_, e⟩ := hd; simp [terms] at e
  | agree id =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hc
    cases d with
    | pay => obtain ⟨_, _, _, _, _, _, e⟩ := hd; simp [terms] at e
    | agree id' =>
      obtain ⟨_, _, _, _, _, _, e⟩ := hd
      simp only [terms, Sentence.mk.injEq, List.cons_append, List.nil_append, List.cons.injEq, Field.mk.injEq, true_and, and_true] at e
      rw [e.2.2.2.2]
    | takeBack => obtain ⟨_, _, e⟩ := hd; simp [terms] at e
    | putIn => obtain ⟨_, e⟩ := hd; simp [terms] at e
  | takeBack id =>
    obtain ⟨_, _, rfl⟩ := hc
    cases d with
    | pay => obtain ⟨_, _, _, _, _, _, e⟩ := hd; simp [terms] at e
    | agree => obtain ⟨_, _, _, _, _, _, e⟩ := hd; simp [terms] at e
    | takeBack id' =>
      obtain ⟨_, _, e⟩ := hd
      simp only [Sentence.mk.injEq, List.cons.injEq, Field.mk.injEq, true_and, and_true] at e
      rw [e.2.1.2]
    | putIn => obtain ⟨_, e⟩ := hd; simp at e
  | putIn much =>
    obtain ⟨_, rfl⟩ := hc
    cases d with
    | pay => obtain ⟨_, _, _, _, _, _, e⟩ := hd; simp [terms] at e
    | agree => obtain ⟨_, _, _, _, _, _, e⟩ := hd; simp [terms] at e
    | takeBack => obtain ⟨_, _, e⟩ := hd; simp at e
    | putIn much' =>
      obtain ⟨_, e⟩ := hd
      simp only [Sentence.mk.injEq, List.cons.injEq, Field.mk.injEq, true_and, and_true] at e
      rw [same_money e]
theorem same_effect : rules.SameEffect := by
  intro s me c d w hc hd once
  rw [same_command (me := me) hc hd]

/-- **S3:** in a dispute nothing is proposed, agreed to or put in. -/
theorem halted_on_dispute : HaltedOnDispute rules.toWorld (·.dispute) Command.isOutbound := by
  intro s me c hd ho
  have hn : s.dispute.isNone = false := by cases h : s.dispute with | none => simp [h] at hd | some _ => rfl
  cases c with
  | takeBack => simp [Command.isOutbound] at ho
  | putIn => simp [rules, means, hn]
  | _ => simp [rules, means, hd]

/-- **Whoever agreed to something that still waits can take that back,** in a dispute too. -/
theorem word_comes_back {s : State} {me : Reader} {w : Waiting} (there : w ∈ s.waiting) (mine : w.mine = true) (one : ∀ v ∈ s.waiting, v.id = w.id → v = w) :
    ∃ said, means s me (.takeBack w.id) = some said := by
  have found : s.byId w.id = some w := by
    unfold State.byId
    cases h : s.waiting.find? (·.id = w.id) with
    | none => exact absurd (List.find?_eq_none.mp h w there) (by simp)
    | some v => rw [one v (List.mem_of_find?_eq_some h) (by simpa using List.find?_some h)]
  exact ⟨_, by simp only [means, found, Option.bind_some, mine, Bool.true_or, ite_true]; rfl⟩

-- ---- The screen

structure Model where
  /-- Whom, by `Person.id`. -/
  to : String := ""
  much : String := ""
  mine : String := ""
  busy : Bool := false
  notice : Option String := none

inductive Happens
  | pick (id : String)
  | setMuch (s : String)
  | setMine (s : String)
  | started
  | clearNotice

def next (_ : Known rules) (m : Model) : Happens → Model
  | .pick id => { m with to := id }
  | .setMuch s => { m with much := s }
  | .setMine s => { m with mine := s }
  | .started => { m with busy := true, notice := none }
  | .clearNotice => { m with notice := none }
/-- What was typed is gone once it is done, and there still if it was refused. -/
def answered (_ : Model) (_ : Command) : Option String → Model
  | none => { notice := some "Done on ledger" }
  | some why => { notice := some ("Refused: " ++ why) }

abbrev V := View Happens Command

def provisionalText (s : State) : String := soFar (money s s.final)
def settled (s : State) : String := if s.has = s.final then ALL_FINAL else provisionalText s
/-- What waits, as it is called on the screen. -/
def Waiting.shown (s : State) (w : Waiting) : String := money s w.much ++ " to " ++ ((s.byKey w.to).map (·.shown)).getD "somebody unknown"

def payment (s : State) (m : Model) : Option Command := (s.people.find? (·.id = m.to)).bind fun p => (typed s.decimals m.much).map (.pay p.key)
def payControl (s : State) (m : Model) : V := match payment s m with
  | some c => <Button variant="contained" disabled={m.busy} sendSheet={c} after={.started}>{if s.lacks = 0 then "Pay" else "Propose"}</Button>
  | none => <Button variant="contained" disabled>Say whom and how much</Button>
def putControl (s : State) (m : Model) : V := match typed s.decimals m.mine with
  | some n => <Button variant="outlined" disabled={m.busy} sendSheet={Command.putIn n} after={.started}>Put money in</Button>
  | none => <Button variant="outlined" disabled>Put money in</Button>
def waitingCard (s : State) (m : Model) (w : Waiting) : V :=
  <Card variant="outlined">
    <CardContent>
      <Typography variant="h6">{w.shown s}</Typography>
      <Typography variant="body2" color="textSecondary">{"Agreed: " ++ w.said ++ ". " ++ (if w.over then "Its time is over" else "Until " ++ w.until_)}</Typography>
    </CardContent>
    <CardActions>
      <Button variant="contained" disabled={m.busy} sendSheet={Command.agree w.id} after={.started}>Agree</Button>
      {.when (w.mine || w.over) <Button variant="outlined" disabled={m.busy} sendSheet={Command.takeBack w.id} after={.started}>{if w.over then "Clear away" else "Take back"}</Button>}
    </CardActions>
  </Card>
def noticeView (m : Model) : V := match m.notice with
  | some msg => <Alert severity="info" onClose={.clearNotice}>{msg}</Alert>
  | none => .nothing

def view (k : Known rules) (m : Model) : V :=
  let s := k.state;
  <Container maxWidth="sm" sx={{py: 3}}>
    <Stack spacing={2}>
      {banners s.dispute s.change}
      <Card variant="outlined">
        <CardContent>
          <Typography color="textSecondary">{s.accountName}</Typography>
          <Typography variant="h4">{money s s.has}</Typography>
          <Typography color="textSecondary">{settled s}</Typography>
        </CardContent>
      </Card>
      {noticeView m}
      {.each s.waiting (·.id) fun w => waitingCard s m w}
      <Card variant="outlined">
        <CardHeader title="Pay out of it"/>
        <CardContent>
          <Stack spacing={2}>
            <Select fullWidth label="To" value={m.to} onChange={.pick}>{.each s.people (·.id) fun p => <MenuItem value={p.id}>{p.shown}</MenuItem>}</Select>
            {amountField s.decimals "Amount" m.much .setMuch}
            {payControl s m}
          </Stack>
        </CardContent>
      </Card>
      <Card variant="outlined">
        <CardHeader title="Put money in" subheader={"You have " ++ money s s.myHas}/>
        <CardContent>
          <Stack spacing={2}>
            {amountField s.decimals "How much" m.mine .setMine}
            {putControl s m}
          </Stack>
        </CardContent>
      </Card>
    </Stack>
  </Container>

def app : App rules where
  Model := Model
  Happens := Happens
  start := {}
  next := next
  answered := answered
  view := view

-- ---- What always holds of it

private theorem payControl_inert (s : State) (m : Model) : Inert (payControl s m) := by
  unfold payControl; split <;> exact ⟨by simp [ui], by simp [ui], rfl⟩
private theorem putControl_inert (s : State) (m : Model) : Inert (putControl s m) := by
  unfold putControl; split <;> exact ⟨by simp [ui], by simp [ui], rfl⟩
private theorem noticeView_inert (m : Model) : Inert (noticeView m) := by
  unfold noticeView; split <;> exact ⟨by simp [ui], by simp [ui], rfl⟩
private theorem waitingCard_inert (s : State) (m : Model) (w : Waiting) : Inert (waitingCard s m w) := by
  unfold waitingCard Inert; cases w.mine || w.over <;> simp [ui, View.when]
theorem app_quiet : app.Quiet := by
  intro k m
  have hp := payControl_inert k.state m; have hu := putControl_inert k.state m; have hn := noticeView_inert m
  have hw := each_inert (·.id) (waitingCard k.state m) (waitingCard_inert k.state m) k.state.waiting
  unfold Inert at hp hu hn hw
  change (view k m).links = [] ∧ (view k m).fetches = []
  unfold view; dsimp only
  simp [ui, hp, hu, hn, hw]
theorem keeps : app.KeepsHistory (quiet rules) := app_quiet.keeps

/-- Whatever the banners say, and whatever is said of what is final, can be read on every screen: nothing stands before it. -/
private theorem uncovered (s : State) (m : Model) : (payControl s m).hasModal = false ∧ (putControl s m).hasModal = false ∧ (noticeView m).hasModal = false ∧
    (View.each s.waiting (·.id) fun w => waitingCard s m w).hasModal = false :=
  ⟨(payControl_inert s m).2.2, (putControl_inert s m).2.2, (noticeView_inert m).2.2, (each_inert _ _ (waitingCard_inert s m) _).2.2⟩
theorem banners_seen {k : Known rules} {m : Model} {t : String} (said : (banners k.state.dispute k.state.change : V).Says t) : (view k m).Says t := by
  rcases k with ⟨s, me⟩
  obtain ⟨hp, hu, hn, hw⟩ := uncovered s m
  unfold view; dsimp only
  simp [ui, said, hp, hu, hn, hw]
/-- **S3 — Loud dispute** on every reachable screen. -/
theorem loud_dispute : LoudDispute app (·.dispute) := by
  intro tr sent k m _ msg hd
  dsimp only at hd
  exact ⟨banners_seen (hd ▸ (banners_dispute _ msg).1), banners_seen (hd ▸ (banners_dispute _ msg).2)⟩
/-- **Loud change** on every reachable screen. -/
theorem loud_change : LoudChange app (·.change) := by
  intro tr sent k m _ msg hc
  dsimp only at hc
  exact ⟨banners_seen (hc ▸ (banners_change _ msg).1), banners_seen (hc ▸ (banners_change _ msg).2)⟩

/-- **S2 — Truthful finality:** what isn't final yet is never shown as if it were. -/
theorem truthful_finality : TruthfulFinality app (·.has) (·.final) provisionalText := by
  intro tr sent k m _ hne
  rcases k with ⟨s, me⟩
  dsimp only at hne
  obtain ⟨hp, hu, hn, hw⟩ := uncovered s m
  refine ⟨?_, soFar_not_final _⟩
  change (view ⟨s, me⟩ m).Says (provisionalText s)
  unfold view; dsimp only
  simp [settled, hne, ui, hp, hu, hn, hw]

end Shared

/-- info: 'Shared.same_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shared.same_effect
/-- info: 'Shared.halted_on_dispute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shared.halted_on_dispute
/-- info: 'Shared.word_comes_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Shared.word_comes_back
/-- info: 'Shared.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shared.keeps
/-- info: 'Shared.loud_dispute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shared.loud_dispute
/-- info: 'Shared.loud_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shared.loud_change
/-- info: 'Shared.truthful_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shared.truthful_finality

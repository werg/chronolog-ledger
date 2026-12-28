import Pay
import Finality
import ChronologLedger.Window
open Ui Ui.Axioms Finality ChronologLedger

/-!
# An app for whoever owns an agent's purse (`crates/contracts/agent`, `packages/kit/src/agent.ts`, Spec 22 and 24)

Its commands are the EXACT canonical `Deal` bytes of `kit/agent.ts`: put money in, set other limits, let the agent pay nothing for now, let it go on, and
stop it and have back all that isn't promised to somebody who works for it. The last four are the owner's alone.

- `same_effect`: the same words are the same bytes on the ledger.
- `no_hidden_terms`: whatever gives the agent money or room says so on a sheet that can be read, with every limit that then holds.
- `halted_on_dispute`, `loud_dispute`, `loud_change`, `truthful_finality`: S2, S3 and Spec 12 §4.
- `always_can_stop`: on every screen an owner can stop the agent, in a dispute and with an empty purse too; `anti_dark_pattern`: so also on each that gives the agent more room.
- `two_run_non_interference`, `keeps`: nothing goes out by itself, whatever is private.
-/

namespace AgentControl
open Pay (amount amount_inj amount_then after typed)

/-- What the owner lets the agent do (`AgentConstitution`). -/
structure Limits where
  epochMs : Nat
  maxPerTx : Nat
  longestTaskMs : Nat
  maxEpochDrawdown : Nat
  minRunwayReserve : Nat
  maxComputePerEpoch : Nat

structure State where
  logId : ByteArray
  domainId : String
  meKey : ByteArray
  /-- I own the purse. -/
  owner : Bool
  agentName : String
  account : ByteArray
  program : ByteArray
  /-- What the program needs for what it is asked, beside as much as that has bytes (`workOf` on the device). -/
  work : Nat
  /-- What I have lies in my account. -/
  own : _root_.Person.Own
  asset : ByteArray
  unitName : String
  frozen : Bool
  has : Nat
  final : Nat
  /-- What is promised to those who work for the agent. -/
  promised : Nat
  /-- What was spent in this period. -/
  spent : Nat
  limits : Limits
  myHas : Nat
  dispute : Option String := none
  /-- What is said of a change of the ledger's rules that is decided and waits, or that came too soon (Spec 12 §4). -/
  change : Option String := none

inductive Command
  /-- Put so much into the purse. -/
  | fund (much : Nat)
  /-- From now on so much for each payment and so much in each period. The other limits stay. -/
  | limits (each period : Nat)
  /-- The agent pays nothing until it is let go on. -/
  | pause
  | resume
  /-- It pays nothing any more, and all that isn't promised comes back to me. -/
  | stop
  deriving DecidableEq, BEq

/-- What gives the agent money or room. -/
def Command.isOutbound : Command → Bool
  | .fund _ | .limits _ _ | .resume => true
  | .pause | .stop => false
/-- What only its owner can do for it, and gives it room. -/
def Command.loosens : Command → Prop
  | .limits _ _ | .resume => True
  | _ => False
def Command.isSensitive : Command → Prop
  | .pause => False
  | _ => True

-- ---- The bytes, as `packages/kit/src/agent.ts` has them

def encodeWish (kind : String) (more : List (String × CborVal)) : Option ByteArray := (encodeLedgerCbor (fields (("kind", .text kind) :: more))).toOption
def encodeLimits (l : Limits) : CborVal := fields [
  ("epochMs", .uint l.epochMs), ("maxPerTx", amountBytes l.maxPerTx), ("longestTaskMs", .uint l.longestTaskMs),
  ("maxEpochDrawdown", amountBytes l.maxEpochDrawdown), ("minRunwayReserve", amountBytes l.minRunwayReserve), ("maxComputePerEpoch", amountBytes l.maxComputePerEpoch)]
def State.with_ (s : State) (each period : Nat) : Limits := { s.limits with maxPerTx := each, maxEpochDrawdown := period }

/-- What the owner says to the purse. It says so itself, so the entry counts once there, whichever of its owners sent it. `paid`: what it gives goes to this account. -/
def ownerSays (s : State) (once : Digest32) (input : ByteArray) (paid : Option PrincipalId) : Deal :=
  { logId := s.logId, domainId := s.domainId, validUntilMs := (untilMinute once).map (· * 60000), once := ⟨s.account, once⟩, signers := [s.meKey],
    sources := if paid.isSome then [.account (s.account, s.asset)] else [],
    asks := [{ at_ := s.account, program := s.program, input := some input, fuel := s.work + input.size,
               pays := (paid.map fun to => [⟨s.asset, to⟩]).getD [] }] }

/-- What my account is told to put money into the purse. -/
def funding (s : State) (much : Nat) : _root_.Person.Act := { gives := [⟨0, much, .account s.account, false⟩] }

def Command.deal (s : State) (once : Digest32) : Command → Option Deal
  | .fund much =>
    if much < 2^256 then
      (encodeWish "fund" [("amount", amountBytes much)]).bind fun input =>
        (_root_.Person.told s.own s.meKey (funding s much) [⟨s.asset, s.account⟩]).map fun (mine, own) =>
          { logId := s.logId, domainId := s.domainId, validUntilMs := (untilMinute once).map (· * 60000), once := ⟨mine, once⟩, signers := [s.meKey],
            -- The purse counts it in: what it then holds has to be there, so its account is named too
            sources := [.account (mine, s.asset), .account (s.account, s.asset)],
            asks := [{ at_ := s.account, program := s.program, input := some input, fuel := s.work + input.size }, own] }
    else none
  -- More than the program can count is no limit that it takes
  | .limits each period => if each < 2^128 ∧ period < 2^128 then (encodeWish "amend" [("constitution", encodeLimits (s.with_ each period))]).map (ownerSays s once · none) else none
  | .pause => (encodeWish "setFrozen" [("frozen", .bool true)]).map (ownerSays s once · none)
  | .resume => (encodeWish "setFrozen" [("frozen", .bool false)]).map (ownerSays s once · none)
  -- Of a purse with nothing to give back nothing can be taken: then it is only stopped
  | .stop => if s.has > s.promised then (_root_.Person.mine s.own s.meKey).bind fun (mine, _) =>
      (encodeWish "killSwitch" [("payee", .bytes mine)]).map (ownerSays s once · (some mine))
    else (encodeWish "setFrozen" [("frozen", .bool true)]).map (ownerSays s once · none)

def Command.bytes (s : State) (c : Command) (once : Digest32) : Option ByteArray :=
  (c.deal s once).bind fun b => (encodeLedgerCbor (encodeDeal b)).toOption

-- ---- Words that can be read

/-- Use `s` if it contains only safe visible text; otherwise fall back to a guaranteed-safe label. -/
def safeOrDefault (s fallback : String) : String :=
  if safeText s then s else fallback
def money (s : State) (n : Nat) : String := amount n ++ " " ++ safeOrDefault s.unitName "units"
def State.agent (s : State) : String := safeOrDefault s.agentName "agent"
def several (n : Nat) (what : String) : String := n.repr ++ " " ++ what ++ (if n = 1 then "" else "s")
/-- How long a period is. -/
def span (ms : Nat) : String :=
  if ms = 0 then "all the time there is"
  else if ms % 86400000 = 0 then several (ms / 86400000) "day"
  else if ms % 3600000 = 0 then several (ms / 3600000) "hour"
  else ms.repr ++ " ms"

private theorem safeChar_of_digit {c : Char} (h : c.isDigit = true) : safeChar c = true := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have hlo : 48 ≤ c.toNat := h.1
  have hhi : c.toNat ≤ 57 := h.2
  simp only [safeChar, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not]
  omega

private theorem safe_of_forall_safeChar {lines : Bool} {s : String}
    (h : ∀ c ∈ s.toList, safeChar c = true) : safe lines s = true := by
  unfold safe
  rw [List.all_eq_true]
  intro p hp
  have hmem : p.1 ∈ s.toList := (List.of_mem_zip hp).1
  simp [safeAfter, h p.1 hmem]

private theorem safeLines_repr (n : Nat) : safeLines n.repr = true := by
  refine safe_of_forall_safeChar fun c hc => ?_
  rw [Nat.toList_repr] at hc
  exact safeChar_of_digit (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)

private theorem safeLines_of_safeText {s : String} (h : safeText s = true) : safeLines s = true := by
  unfold safeText safe at h
  unfold safeLines safe
  rw [List.all_eq_true] at h ⊢
  intro p hp
  have hp' := h p hp
  simp only [safeAfter, Bool.false_and, Bool.or_false, Bool.or_eq_true] at hp'
  simp only [safeAfter, Bool.true_and, Bool.or_eq_true]
  rcases hp' with h1 | h2
  · exact Or.inl (Or.inl h1)
  · exact Or.inr h2

private theorem safeText_safeOrDefault (s fallback : String) (hf : safeText fallback = true) :
    safeText (safeOrDefault s fallback) = true := by
  unfold safeOrDefault
  split
  · assumption
  · exact hf

private theorem zip_all (f : Char × Char → Bool) : ∀ (a b : List Char) (p : Char),
    ((a ++ b).zip (p :: (a ++ b))).all f = ((a.zip (p :: a)).all f && (b.zip ((a.getLast?.getD p) :: b)).all f)
  | [], b, p => by simp
  | c :: a, b, p => by
    have ih := zip_all f a b c
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, ih, Bool.and_assoc]
    cases a <;> simp [List.getLast?_cons]
/-- Two texts that can be read are one that can be read. -/
private theorem safe_append {lines : Bool} {a b : String} (ha : safe lines a = true) (hb : safe lines b = true) : safe lines (a ++ b) = true := by
  unfold safe at *
  rw [String.toList_append, zip_all, ha, Bool.true_and]
  revert hb
  cases b.toList with
  | nil => simp
  | cons c b =>
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    refine fun ⟨h, r⟩ => ⟨?_, r⟩
    simp only [safeAfter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact absurd h.1.2 (by decide)
private theorem safeLines_append {a b : String} (ha : safeLines a = true) (hb : safeLines b = true) : safeLines (a ++ b) = true := safe_append ha hb
private theorem safeLines_money (s : State) (n : Nat) : safeLines (money s n) = true := by
  have hu : safeLines (safeOrDefault s.unitName "units") = true := safeLines_of_safeText (safeText_safeOrDefault _ _ (by simp only [safeText, safeLit]))
  unfold money amount
  exact safeLines_append (safeLines_append (safeLines_append (safeLines_append (safeLines_append (safeLines_repr _) (by simp only [safeLines, safeLit])) (safeLines_repr _)) (safeLines_repr _)) (by simp only [safeLines, safeLit])) hu
private theorem safeLines_span (n : Nat) : safeLines (span n) = true := by
  have h : ∀ n what, safeLines what = true → safeLines (several n what) = true := fun n what w => by
    unfold several; exact safeLines_append (safeLines_append (safeLines_append (safeLines_repr _) (by simp only [safeLines, safeLit])) w) (by split <;> simp only [safeLines, safeLit])
  unfold span
  repeat' split
  · simp only [safeLines, safeLit]
  · exact h _ _ (by simp only [safeLines, safeLit])
  · exact h _ _ (by simp only [safeLines, safeLit])
  · exact safeLines_append (safeLines_repr _) (by simp only [safeLines, safeLit])
private theorem safeLines_agent (s : State) : safeLines s.agent = true := safeLines_of_safeText (safeText_safeOrDefault _ _ (by simp only [safeText, safeLit]))

-- ---- What each command says

/-- The limits, each with its number. -/
def limitFields (s : State) (l : Limits) : List Field :=
  [⟨"Each payment at most", money s l.maxPerTx⟩, ⟨"In each period at most", money s l.maxEpochDrawdown⟩, ⟨"For computing in each period", money s l.maxComputePerEpoch⟩,
   ⟨"Always kept back", money s l.minRunwayReserve⟩, ⟨"A period is", span l.epochMs⟩, ⟨"Longest promise", span l.longestTaskMs⟩]
/-- What has to be said before somebody agrees. -/
def requiredTerms (s : State) (_ : String) : Command → List Field
  | .fund much => ⟨"Agent", s.agent⟩ :: ⟨"Amount", money s much⟩ :: limitFields s s.limits
  | .limits each period => ⟨"Agent", s.agent⟩ :: limitFields s (s.with_ each period)
  | .resume => ⟨"Agent", s.agent⟩ :: limitFields s s.limits
  | .stop => [⟨"Agent", s.agent⟩, ⟨"Comes back to you", money s (s.has - s.promised)⟩, ⟨"Stays promised for work", money s s.promised⟩]
  | .pause => []

def means (s : State) (me : String) : Command → Option Sentence
  | .fund much => if s.dispute.isNone && 0 < much && much ≤ s.myHas then some ⟨.sheet, "Put money in", requiredTerms s me (.fund much), some "Put in", "en"⟩ else none
  | .limits each period => if s.dispute.isNone && s.owner then some ⟨.sheet, "Other limits", requiredTerms s me (.limits each period), some "Set limits", "en"⟩ else none
  | .pause => if s.owner && !s.frozen then some ⟨.action, "Pause agent", [], none, "en"⟩ else none
  | .resume => if s.dispute.isNone && s.owner && s.frozen then some ⟨.sheet, "Let agent go on", requiredTerms s me .resume, some "Let it go on", "en"⟩ else none
  | .stop => if s.owner then some ⟨.sheet, "Stop agent", requiredTerms s me .stop, some "Stop and take back", "en"⟩ else none

def rules : Signed where
  State := State
  Command := Command
  means := means
  bytes := Command.bytes

private theorem money_inj {s : State} {a b : Nat} (h : money s a = money s b) : a = b := (amount_then h).1

/-- **The same words are the same command,** and so the same bytes. -/
theorem same_command {s : State} {me : String} {c₁ c₂ : Command} {w : Sentence} (h₁ : means s me c₁ = some w) (h₂ : means s me c₂ = some w) : c₁ = c₂ := by
  -- The equality is taken as it is: `cases` would compare the sentences letter by letter, in every check of this app
  cases c₁ <;> cases c₂ <;> simp only [means] at h₁ h₂ <;> split at h₁ <;> first
    | exact absurd h₁.symm (Option.some_ne_none _)
    | (split at h₂ <;> first
        | exact absurd h₂.symm (Option.some_ne_none _)
        | replace h₂ := h₂.trans h₁.symm)
  all_goals first
    | rfl
    | (simp only [Option.some.injEq, Sentence.mk.injEq] at h₂; exact absurd h₂.2.1 (by decide))
    | (simp only [Option.some.injEq, Sentence.mk.injEq, requiredTerms, limitFields, State.with_, List.cons.injEq, Field.mk.injEq, true_and, and_true] at h₂
       first
       | rw [money_inj h₂]
       | rw [money_inj h₂.1, money_inj h₂.2])
theorem same_effect : rules.SameEffect := by
  intro s me c₁ c₂ w h₁ h₂ once
  rw [same_command h₁ h₂]

private theorem safe_limits (s : State) (l : Limits) : (limitFields s l).all (fun f => safeText f.label && safeLines f.value) = true := by
  simp only [limitFields, List.all_cons, List.all_nil, safeLines_money, safeLines_span, safeText, safeLit, Bool.and_self]
/-- **Whatever gives the agent money or room says all its limits,** in words that can be read. -/
theorem no_hidden_terms : noHiddenTerms rules.toWorld Command.isSensitive requiredTerms := by
  intro s me c w hs hm
  have hl : ∀ l, (limitFields s l).all (fun f => safe false f.label && safeLines f.value) = true := safe_limits s
  have ha := safeLines_agent s
  have hn : ∀ n, safeLines (money s n) = true := safeLines_money s
  cases c with
  | pause => exact hs.elim
  | _ =>
    simp only [rules, means] at hm
    split at hm <;> first
      | exact absurd hm.symm (Option.some_ne_none _)
      | rw [← Option.some.inj hm]
    refine ⟨?_, fun _ h => h⟩
    simp only [Sentence.safe, requiredTerms, List.all_cons, List.all_nil, hl, ha, hn, safeText, safeLit, Option.toList_some, Bool.and_self]

/-- **S3:** in a dispute nothing gives the agent money or room. Pausing and stopping it go on. -/
theorem halted_on_dispute : HaltedOnDispute rules.toWorld (·.dispute) Command.isOutbound := by
  intro s me c hd ho
  have hn : s.dispute.isNone = false := by cases h : s.dispute with | none => simp [h] at hd | some _ => rfl
  cases c with
  | pause | stop => simp [Command.isOutbound] at ho
  | _ => simp only [rules, means, hn, Bool.false_and, Bool.false_eq_true, ite_false]

-- ---- The screen

structure Model where
  fundInput : String := ""
  eachInput : String := ""
  periodInput : String := ""
  busy : Bool := false
  notice : Option String := none

inductive Happens
  | setFund (s : String)
  | setEach (s : String)
  | setPeriod (s : String)
  | started
  | clearNotice

def next (_ : Known rules) (m : Model) : Happens → Model
  | .setFund s => { m with fundInput := s }
  | .setEach s => { m with eachInput := s }
  | .setPeriod s => { m with periodInput := s }
  | .started => { busy := true }
  | .clearNotice => { m with notice := none }
def answered (m : Model) (_ : Command) : Option String → Model
  | none => { m with busy := false, notice := some "Done on ledger" }
  | some why => { m with busy := false, notice := some ("Refused: " ++ why) }

abbrev V := View Happens Command

def provisionalText (s : State) : String := money s s.final ++ " of it is final so far"
def settled (s : State) : String := if s.has = s.final then ALL_FINAL else provisionalText s

def goControl (s : State) : V :=
  if s.owner && !s.frozen then <Button variant="outlined" color="warning" send={Command.pause} after={.started}>Pause agent</Button>
  else if s.dispute.isNone && s.owner && s.frozen then <Button variant="outlined" sendSheet={Command.resume} after={.started}>Let agent go on</Button>
  else <Button variant="outlined" disabled>Only its owner can pause it</Button>
def stopControl (s : State) : V :=
  if s.owner then <Button variant="contained" color="error" sendSheet={Command.stop} after={.started}>Stop agent</Button>
  else <Button variant="contained" disabled>Only its owner can stop it</Button>
def fundControl (s : State) (m : Model) : V := match typed m.fundInput with
  | some much =>
    if s.dispute.isNone && !m.busy && 0 < much && much ≤ s.myHas then <Button variant="contained" sendSheet={Command.fund much} after={.started}>Put money in</Button>
    else <Button variant="contained" disabled>Put money in</Button>
  | none => <Button variant="contained" disabled>Put money in</Button>
def limitControl (s : State) (m : Model) : V := match typed m.eachInput, typed m.periodInput with
  | some each, some period =>
    if s.dispute.isNone && s.owner && !m.busy then <Button variant="outlined" sendSheet={Command.limits each period} after={.started}>Set limits</Button>
    else <Button variant="outlined" disabled>Set limits</Button>
  | _, _ => <Button variant="outlined" disabled>Set limits</Button>
def limitCard (s : State) (m : Model) : V := .when s.owner (
  <Card variant="outlined">
    <CardHeader title="Limits"/>
    <CardContent>
      <Stack spacing={2}>
        <TextField label={"Each payment at most, now " ++ money s s.limits.maxPerTx} value={m.eachInput} onChange={.setEach}/>
        <TextField label={"In each period at most, now " ++ money s s.limits.maxEpochDrawdown} value={m.periodInput} onChange={.setPeriod}/>
        {limitControl s m}
      </Stack>
    </CardContent>
  </Card>)
def noticeView (m : Model) : V := match m.notice with
  | some msg => <Alert severity="info" onClose={.clearNotice}>{msg}</Alert>
  | none => .nothing

def view (k : Known rules) (m : Model) : V :=
  let s := k.state;
  <Container maxWidth="sm" sx={{py: 3}}>
    <Stack spacing={2}>
      {banners s.dispute s.change}
      <Card variant="outlined">
        <CardHeader title={s.agent} subheader={if s.frozen then "Stopped" else "May pay within its limits"}/>
        <CardContent>
          <Stack spacing={1}>
            <Typography variant="h5">{money s s.has}</Typography>
            <Typography variant="body2" color="textSecondary">{settled s}</Typography>
            <Typography variant="body1">{"Promised for work: " ++ money s s.promised}</Typography>
            <Typography variant="body1">{"Spent in this period: " ++ money s s.spent ++ " of " ++ money s s.limits.maxEpochDrawdown}</Typography>
            <Typography variant="body2" color="textSecondary">{"A period is " ++ span s.limits.epochMs ++ ". Always kept back: " ++ money s s.limits.minRunwayReserve}</Typography>
          </Stack>
        </CardContent>
        <CardActions>
          {goControl s}
          {stopControl s}
        </CardActions>
      </Card>
      {noticeView m}
      <Card variant="outlined">
        <CardHeader title="Put money in" subheader={"You have " ++ money s s.myHas}/>
        <CardContent>
          <Stack spacing={2}>
            <TextField label="Amount" value={m.fundInput} onChange={.setFund}/>
            {fundControl s m}
          </Stack>
        </CardContent>
      </Card>
      {limitCard s m}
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

/-- Nothing goes out by itself, nothing that gives the agent money or room goes out in a dispute, and all that does was said on a sheet and read. -/
def promise : HistoryLaw rules :=
  conjoin (quietLinksAndMedia rules.toWorld) (conjoin (noDisputedOutbound rules.toWorld (·.dispute) Command.isOutbound) (noHiddenTermsTrace rules.toWorld Command.isSensitive requiredTerms))

/-- A part of the screen that covers nothing and fetches nothing. -/
private def Plain (v : V) : Prop := v.links = [] ∧ v.fetches = [] ∧ v.hasModal = false
private theorem goControl_plain (s : State) : Plain (goControl s) := by
  unfold goControl; repeat' split
  all_goals exact ⟨by simp [ui], by simp [ui], rfl⟩
private theorem stopControl_plain (s : State) : Plain (stopControl s) := by
  unfold stopControl; split <;> exact ⟨by simp [ui], by simp [ui], rfl⟩
private theorem fundControl_plain (s : State) (m : Model) : Plain (fundControl s m) := by
  unfold fundControl; split <;> (try split) <;> exact ⟨by simp [ui], by simp [ui], rfl⟩
private theorem limitControl_plain (s : State) (m : Model) : Plain (limitControl s m) := by
  unfold limitControl; split <;> (try split) <;> exact ⟨by simp [ui], by simp [ui], rfl⟩
private theorem limitCard_plain (s : State) (m : Model) : Plain (limitCard s m) := by
  obtain ⟨a, b, c⟩ := limitControl_plain s m
  unfold limitCard Plain; cases s.owner <;> simp [ui, View.when, a, b, c]
private theorem noticeView_plain (m : Model) : Plain (noticeView m) := by
  unfold noticeView; split <;> exact ⟨by simp [ui], by simp [ui], rfl⟩

theorem app_quiet : app.Quiet := by
  intro k m
  have hg := goControl_plain k.state; have hs := stopControl_plain k.state; have hf := fundControl_plain k.state m
  have hl := limitCard_plain k.state m; have hn := noticeView_plain m
  unfold Plain at hg hs hf hl hn
  change (view k m).links = [] ∧ (view k m).fetches = []
  unfold view; dsimp only
  simp [ui, hg, hs, hf, hl, hn]
theorem keeps : app.KeepsHistory promise :=
  conjoin_keeps (quietLinksAndMedia_keeps app_quiet) (conjoin_keeps (noDisputedOutbound_keeps halted_on_dispute) (noHiddenTermsTrace_keeps no_hidden_terms))

/-- Whatever the banners say can be read on every screen: nothing stands before it. -/
theorem banners_seen {k : Known rules} {m : Model} {t : String} (said : (banners k.state.dispute k.state.change : V).Says t) : (view k m).Says t := by
  rcases k with ⟨s, me⟩
  have hg := (goControl_plain s).2.2; have hs := (stopControl_plain s).2.2; have hf := (fundControl_plain s m).2.2
  have hl := (limitCard_plain s m).2.2; have hn := (noticeView_plain m).2.2
  unfold view; dsimp only
  simp [ui, said, hg, hs, hf, hl, hn]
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

private theorem provisionalText_ne_allFinal (s : State) : provisionalText s ≠ ALL_FINAL := by
  intro h
  have l := congrArg (fun t : String => t.toList.getLast?) h
  simp only [provisionalText, ALL_FINAL, String.toList_append] at l
  rw [List.getLast?_append] at l
  exact absurd l (by simp)
/-- **S2 — Truthful finality:** what isn't final yet of the purse is never shown as if it were. -/
theorem truthful_finality : TruthfulFinality app (·.has) (·.final) provisionalText := by
  intro tr sent k m _ hne
  rcases k with ⟨s, me⟩
  dsimp only at hne
  refine ⟨?_, provisionalText_ne_allFinal s⟩
  have hg := (goControl_plain s).2.2; have hs := (stopControl_plain s).2.2; have hf := (fundControl_plain s m).2.2
  have hl := (limitCard_plain s m).2.2; have hn := (noticeView_plain m).2.2
  change (view ⟨s, me⟩ m).Says (provisionalText s)
  unfold view; dsimp only
  simp [settled, hne, ui, hg, hs, hf, hl, hn]

/-- **Whoever owns it can always stop it:** the button is there, and it passes the Guard, on every screen, in a dispute, with an empty purse and while another command is on its way. -/
theorem always_can_stop : exitLiveness app (fun k => k.state.owner = true) (· = .stop) := by
  refine exitLiveness_of_view fun k m own => ?_
  rcases k with ⟨s, me⟩
  dsimp only at own
  let w : Sentence := ⟨.sheet, "Stop agent", requiredTerms s me .stop, some "Stop and take back", "en"⟩
  refine ⟨["Stop agent"], .sheet, .stop, some .started, w, .sheet w.sheet, ?_, by simp [rules, means, own, w], sheet_read_ok rfl, rfl⟩
  have hg := (goControl_plain s).2.2; have hf := (fundControl_plain s m).2.2; have hl := (limitCard_plain s m).2.2; have hn := (noticeView_plain m).2.2
  change (view ⟨s, me⟩ m).Did ["Stop agent"] (.send .sheet .stop (some .started))
  unfold view stopControl; dsimp only
  simp [own, ui, hg, hf, hl, hn]
/-- **No screen offers to give the agent more room without offering to stop it.** -/
theorem anti_dark_pattern : antiDarkPatternParity app Command.loosens (· = .stop) := by
  intro tr sent k m run ⟨_, _, c, _, _, _, _, hm, _, hc⟩
  refine always_can_stop tr sent k m run ?_
  cases c <;> simp only [Command.loosens] at hc <;> simp only [rules, means] at hm <;> split at hm <;> simp_all
/-- **Two runs of the same length reach the net in the same way,** whatever is private in them. -/
theorem two_run_non_interference : twoRunNonInterference app (fun tr₁ tr₂ => tr₁.length = tr₂.length) := twoRunNonInterference_of_quiet app_quiet

end AgentControl

/-- info: 'AgentControl.same_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AgentControl.same_effect
/-- info: 'AgentControl.no_hidden_terms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AgentControl.no_hidden_terms
/-- info: 'AgentControl.halted_on_dispute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AgentControl.halted_on_dispute
/-- info: 'AgentControl.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AgentControl.keeps
/-- info: 'AgentControl.loud_dispute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AgentControl.loud_dispute
/-- info: 'AgentControl.loud_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AgentControl.loud_change
/-- info: 'AgentControl.truthful_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AgentControl.truthful_finality
/-- info: 'AgentControl.always_can_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AgentControl.always_can_stop
/-- info: 'AgentControl.anti_dark_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AgentControl.anti_dark_pattern
/-- info: 'AgentControl.two_run_non_interference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AgentControl.two_run_non_interference

import Ui
import Finality
import Std.Data.String.ToNat
open Ui Ui.Axioms Finality

/-!
# Proved Agent Control UI (`AgentControl`, Spec 24 & Spec 19 §5)

A realistic JSX-in-Lean application for governing an **Autonomous Agent Treasury & Multi-Party
Governance** domain with machine-checked behavioral guarantees:

- **State:** agent status (`active | frozen`), remaining runway reserve, daily/epoch cap,
  amount spent in the current epoch, and certified equivocation dispute status (`none | some msg`).
- **Commands:** `fundAgent`, `setDailyCap`, `pauseAgent`, and unconditional `killSwitch`
  (halts the agent and drains remaining runway to the owner).
- **Proved Theorems (zero `sorry`, Lean's 3 standard axioms only):**
  - `same_effect`: `rules.SameEffect` (same words always produce the exact same state transition).
  - `no_hidden_terms`: `Ui.Axioms.noHiddenTerms` (every sensitive command discloses its terms safely).
  - `halted_on_dispute`: `Finality.HaltedOnDispute` (outbound funding/cap updates stop on dispute).
  - `loud_dispute`, `loud_change`: `Finality.LoudDispute`, `Finality.LoudChange` (the banners are unmasked on every reachable screen).
  - `kill_switch_always_available`: `Ui.Axioms.unconditionalExit` (from ANY state and ANY UI model,
    the `KillSwitch` sending control is visible, enabled, unmasked, and passes the Guard).
  - `anti_dark_pattern`: `Ui.Axioms.antiDarkPatternParity` (every screen offering an outbound action
    also offers the unmasked `KillSwitch`).
  - `two_run_non_interference`: `Ui.Axioms.twoRunNonInterference` (zero side-channel leakage across runs).
  - `keeps`: `app.KeepsHistory promise` via `Ui.Axioms.conjoin` of quietness, dispute halt, and
    mandatory term disclosure.
  - `keeps_constitution`: full conjoined Agent Control Constitution.
-/

namespace AgentControl

-- ---- Domain state and commands

inductive AgentStatus
  | active
  | frozen
  deriving DecidableEq, BEq

structure State where
  agentName : String
  ownerName : String
  status : AgentStatus
  reserve : Nat
  dailyCap : Nat
  spentToday : Nat
  dispute : Option String := none
  /-- What is said of a change of the ledger's rules that is decided and waits, or that came too soon (Spec 12 §4). -/
  change : Option String := none
  deriving DecidableEq, BEq

inductive Command
  /-- Add `amount` base units to the agent's runway reserve. -/
  | fundAgent (amount : Nat)
  /-- Set the agent's per-epoch/daily spending cap. -/
  | setDailyCap (newCap : Nat)
  /-- Pause the autonomous agent without draining its reserve. -/
  | pauseAgent
  /-- Unconditional emergency halt: freeze the agent and drain remaining runway to the owner. -/
  | killSwitch
  deriving DecidableEq, BEq

def Command.isOutbound : Command → Bool
  | .fundAgent _ => true
  | .setDailyCap _ => true
  | .pauseAgent => false
  | .killSwitch => false

def Command.isSensitive : Command → Prop
  | .fundAgent _ => True
  | .setDailyCap _ => True
  | .pauseAgent => False
  | .killSwitch => True

-- ---- Safe text & digit parsing helpers (computable on device)

/-- Use `s` if it contains only safe visible text; otherwise fall back to a guaranteed-safe label. -/
def safeOrDefault (s fallback : String) : String :=
  if safeText s then s else fallback

def parseNatDigit (c : UInt8) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48) else none

def parseNatLoop : List UInt8 → Nat → Option Nat
  | [], acc => some acc
  | b :: bs, acc => (parseNatDigit b).bind fun d => parseNatLoop bs (acc * 10 + d)

/-- Parse a non-empty ASCII decimal whole number (device-computable, without `String.toNat?`). -/
def parseNat (s : String) : Option Nat :=
  match s.toByteArray.data.toList with
  | [] => none
  | bs => parseNatLoop bs 0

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

-- ---- Owner's structured `means`, `rules`, and `same_effect`

/-- Required disclosure fields for sensitive agent treasury commands (`Ui.Axioms.noHiddenTerms`). -/
def requiredTerms (s : State) (_ : String) : Command → List Field
  | .fundAgent amount =>
      [⟨"Amount", amount.repr⟩,
       ⟨"Daily cap", s.dailyCap.repr⟩,
       ⟨"Agent", safeOrDefault s.agentName "agent"⟩]
  | .setDailyCap newCap =>
      [⟨"New daily cap", newCap.repr⟩,
       ⟨"Spent today", s.spentToday.repr⟩]
  | .killSwitch =>
      [⟨"Drain reserve", s.reserve.repr⟩,
       ⟨"Drain recipient", safeOrDefault s.ownerName "owner"⟩]
  | .pauseAgent => []

/-- Owner's truthful, effect-determining `means`.
    Outbound actions (`fundAgent`, `setDailyCap`) halt during any dispute or while frozen;
    `killSwitch` is ALWAYS permitted in every state so funds can never be trapped. -/
def means (s : State) (_ : String) : Command → Option Sentence
  | .fundAgent amount =>
      if s.dispute.isNone && s.status == .active && amount != 0 then
        some ⟨.sheet, "Fund agent treasury",
          [⟨"Amount", amount.repr⟩,
           ⟨"Current reserve", s.reserve.repr⟩,
           ⟨"Daily cap", s.dailyCap.repr⟩,
           ⟨"Agent", safeOrDefault s.agentName "agent"⟩],
          some "Fund agent", "en"⟩
      else none
  | .setDailyCap newCap =>
      if s.dispute.isNone && s.status == .active then
        some ⟨.sheet, "Update agent daily cap",
          [⟨"New daily cap", newCap.repr⟩,
           ⟨"Spent today", s.spentToday.repr⟩,
           ⟨"Current reserve", s.reserve.repr⟩],
          some "Update cap", "en"⟩
      else none
  | .pauseAgent =>
      if s.status == .active then
        some ⟨.action, "Pause agent", [], none, "en"⟩
      else none
  | .killSwitch =>
      some ⟨.sheet, "Emergency kill switch",
        [⟨"Action", "Halt agent and drain runway to owner"⟩,
         ⟨"Drain reserve", s.reserve.repr⟩,
         ⟨"Drain recipient", safeOrDefault s.ownerName "owner"⟩],
        some "Halt and drain", "en"⟩

def rules : Rules where
  State := State
  Command := Command
  means := means
  start := {
    agentName := "Treasury Agent",
    ownerName := "Owner",
    status := .active,
    reserve := 0,
    dailyCap := 0,
    spentToday := 0,
    dispute := none,
  }
  apply s _ c := match c with
    | .fundAgent amount =>
        if s.dispute.isNone && s.status == .active && amount != 0 then
          .ok { s with reserve := s.reserve + amount }
        else .error "Agent cannot be funded right now"
    | .setDailyCap newCap =>
        if s.dispute.isNone && s.status == .active then
          .ok { s with dailyCap := newCap }
        else .error "Daily cap cannot be updated right now"
    | .pauseAgent =>
        if s.status == .active then
          .ok { s with status := .frozen }
        else .error "Agent is already frozen"
    | .killSwitch =>
        .ok { s with status := .frozen, reserve := 0, dailyCap := 0 }

/-- **Same words, same effect (Spec 19 §2):** two commands with the same structured `means`
    are identical and produce the exact same state transition under `rules.apply`. -/
theorem same_effect : rules.SameEffect := by
  intro s tx c₁ c₂ w h₁ h₂
  have hcmd : c₁ = c₂ := by
    cases c₁ <;> cases c₂ <;> simp only [rules, means] at h₁ h₂
    all_goals (try split at h₁) <;> (try cases h₁)
    all_goals (try split at h₂) <;> (try cases h₂)
    all_goals
      first
      | rfl
      | (simp only [Option.some.injEq, Sentence.mk.injEq, List.cons.injEq, Field.mk.injEq] at h₂
         first
         | exact absurd h₂.2.1 (by decide)
         | (have heq := Nat.repr_injective h₂.2.2.1.1.2.symm; subst heq; rfl))
  subst hcmd; rfl

/-- **Mandatory fee/cap/recipient disclosure (`Ui.Axioms.noHiddenTerms`):** every sensitive command
    accepted by `means` has `sentence.safe = true` and explicitly lists every required term. -/
theorem no_hidden_terms : noHiddenTerms rules Command.isSensitive requiredTerms := by
  intro s me c sentence hsens hmeans
  cases c with
  | pauseAgent => exact False.elim hsens
  | fundAgent amount =>
    simp only [rules, means] at hmeans
    split at hmeans <;> try cases hmeans
    have ha : safeText (safeOrDefault s.agentName "agent") = true :=
      safeText_safeOrDefault s.agentName "agent" (by decide)
    refine ⟨?_, ?_⟩
    · simp [Sentence.safe, safeLines_repr, safeLines_of_safeText ha,
            show safeText "Fund agent treasury" = true by decide,
            show safeText "en" = true by decide,
            show safeText "Fund agent" = true by decide,
            show safeText "Amount" = true by decide,
            show safeText "Current reserve" = true by decide,
            show safeText "Daily cap" = true by decide,
            show safeText "Agent" = true by decide]
    · intro req hreq
      simp only [requiredTerms, List.mem_cons, List.not_mem_nil, or_false] at hreq
      rcases hreq with rfl | rfl | rfl <;> simp
  | setDailyCap newCap =>
    simp only [rules, means] at hmeans
    split at hmeans <;> try cases hmeans
    refine ⟨?_, ?_⟩
    · simp [Sentence.safe, safeLines_repr,
            show safeText "Update agent daily cap" = true by decide,
            show safeText "en" = true by decide,
            show safeText "Update cap" = true by decide,
            show safeText "New daily cap" = true by decide,
            show safeText "Spent today" = true by decide,
            show safeText "Current reserve" = true by decide]
    · intro req hreq
      simp only [requiredTerms, List.mem_cons, List.not_mem_nil, or_false] at hreq
      rcases hreq with rfl | rfl <;> simp
  | killSwitch =>
    simp only [rules, means] at hmeans
    cases hmeans
    have ho : safeText (safeOrDefault s.ownerName "owner") = true :=
      safeText_safeOrDefault s.ownerName "owner" (by decide)
    refine ⟨?_, ?_⟩
    · simp [Sentence.safe, safeLines_repr, safeLines_of_safeText ho,
            show safeText "Emergency kill switch" = true by decide,
            show safeText "en" = true by decide,
            show safeText "Halt and drain" = true by decide,
            show safeText "Action" = true by decide,
            show safeLines "Halt agent and drain runway to owner" = true by decide,
            show safeText "Drain reserve" = true by decide,
            show safeText "Drain recipient" = true by decide]
    · intro req hreq
      simp only [requiredTerms, List.mem_cons, List.not_mem_nil, or_false] at hreq
      rcases hreq with rfl | rfl <;> simp

/-- **S3 — Halted on dispute:** while a dispute stands, `means` refuses outbound funding and cap changes,
    while `pauseAgent` and `killSwitch` remain available. -/
theorem halted_on_dispute : HaltedOnDispute rules (·.dispute) Command.isOutbound := by
  intro s me c hdisp hout
  cases c with
  | pauseAgent => simp [Command.isOutbound] at hout
  | killSwitch => simp [Command.isOutbound] at hout
  | fundAgent _ =>
    cases hd : s.dispute with
    | none => simp [hd] at hdisp
    | some _ => simp [rules, means, hd]
  | setDailyCap _ =>
    cases hd : s.dispute with
    | none => simp [hd] at hdisp
    | some _ => simp [rules, means, hd]

-- ---- Local UI model, events, and JSX view

structure Model where
  fundInput : String := ""
  capInput : String := ""
  notice : Option String := none
  deriving DecidableEq, BEq

inductive Happens
  | setFundInput (s : String)
  | setCapInput (s : String)
  | cleared
  | clearNotice
  deriving DecidableEq, BEq

def next (_ : Known rules) (m : Model) : Happens → Model
  | .setFundInput s => { m with fundInput := s }
  | .setCapInput s => { m with capInput := s }
  | .cleared => { m with fundInput := "", capInput := "", notice := none }
  | .clearNotice => { m with notice := none }

def answered (m : Model) (_ : Command) : Option String → Model
  | none => { m with notice := some "Applied to agent treasury" }
  | some why => { m with notice := some ("Refused: " ++ why) }

abbrev V := View Happens Command

def statusLabel : AgentStatus → String
  | .active => "Active"
  | .frozen => "Frozen"

def pauseControl (s : State) : V :=
  match s.status with
  | .active => <Button variant="outlined" color="warning" send={Command.pauseAgent} after={.cleared}>Pause agent</Button>
  | .frozen => <Button variant="outlined" disabled>Agent frozen</Button>

def fundControl (s : State) (m : Model) : V :=
  match parseNat m.fundInput with
  | some amt =>
      if s.dispute.isNone && s.status == .active && amt != 0 then
        <Button variant="contained" sendSheet={Command.fundAgent amt} after={.cleared}>Fund agent treasury</Button>
      else
        <Button variant="contained" disabled>Fund agent treasury</Button>
  | none =>
      <Button variant="contained" disabled>Fund agent treasury</Button>

def capControl (s : State) (m : Model) : V :=
  match parseNat m.capInput with
  | some cap =>
      if s.dispute.isNone && s.status == .active then
        <Button variant="outlined" sendSheet={Command.setDailyCap cap} after={.cleared}>Update agent daily cap</Button>
      else
        <Button variant="outlined" disabled>Update agent daily cap</Button>
  | none =>
      <Button variant="outlined" disabled>Update agent daily cap</Button>

def view (k : Known rules) (m : Model) : V :=
  let s := k.state;
  <Container maxWidth="sm" sx={{py: 3}}>
    <Stack spacing={2}>
      {banners s.dispute s.change}
      <Card variant="outlined">
        <CardHeader title="Autonomous Agent Treasury" subheader={s.agentName}/>
        <CardContent>
          <Stack spacing={1}>
            <Typography variant="body1">{"Status: " ++ statusLabel s.status}</Typography>
            <Typography variant="h5">{"Runway reserve: " ++ s.reserve.repr}</Typography>
            <Typography variant="body2" color="textSecondary">{"Daily cap: " ++ s.dailyCap.repr ++ " (spent: " ++ s.spentToday.repr ++ ")"}</Typography>
            <Typography variant="body2" color="textSecondary">{"Drain owner: " ++ s.ownerName}</Typography>
          </Stack>
        </CardContent>
        <CardActions>
          {pauseControl s}
          <Button variant="contained" color="error" sendSheet={Command.killSwitch} after={.cleared}>Emergency kill switch</Button>
        </CardActions>
      </Card>
      {match m.notice with
        | some msg => <Alert severity="info" onClose={.clearNotice}>{msg}</Alert>
        | none => .nothing}
      <Card variant="outlined">
        <CardHeader title="Runway & Daily Cap Controls"/>
        <CardContent>
          <Stack spacing={2}>
            <OutlinedInput placeholder="Fund amount" value={m.fundInput} onChange={.setFundInput}/>
            {fundControl s m}
            <Divider/>
            <OutlinedInput placeholder="New daily cap" value={m.capInput} onChange={.setCapInput}/>
            {capControl s m}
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

-- ---- Whole-history law (`Ui.Axioms.conjoin`) & behavioral proofs

/-- Composed whole-history law combining:
    1. Leak-freedom (`quietLinksAndMedia`: zero outbound links and zero CAS fetches),
    2. Dispute halt (`noDisputedOutbound`: no outbound funding/cap update ever sent during a dispute),
    3. Mandatory term disclosure (`noHiddenTermsTrace`: every sensitive command disclosed all required
       fields safely and was completely read before sending). -/
def promise : HistoryLaw rules :=
  conjoin
    (quietLinksAndMedia rules)
    (conjoin
      (noDisputedOutbound rules (·.dispute) Command.isOutbound)
      (noHiddenTermsTrace rules Command.isSensitive requiredTerms))

private theorem pauseControl_quiet (s : State) : (pauseControl s).links = [] ∧ (pauseControl s).fetches = [] := by
  unfold pauseControl; cases s.status <;> simp [ui]

private theorem fundControl_quiet (s : State) (m : Model) : (fundControl s m).links = [] ∧ (fundControl s m).fetches = [] := by
  unfold fundControl
  cases parseNat m.fundInput with
  | none => simp [ui]
  | some _ => dsimp only; split <;> simp [ui]

private theorem capControl_quiet (s : State) (m : Model) : (capControl s m).links = [] ∧ (capControl s m).fetches = [] := by
  unfold capControl
  cases parseNat m.capInput with
  | none => simp [ui]
  | some _ => dsimp only; split <;> simp [ui]

private theorem pauseControl_no_modal (s : State) : (pauseControl s).hasModal = false := by
  unfold pauseControl; cases s.status <;> rfl

private theorem fundControl_no_modal (s : State) (m : Model) : (fundControl s m).hasModal = false := by
  unfold fundControl
  cases parseNat m.fundInput with
  | none => rfl
  | some _ => dsimp only; split <;> rfl

private theorem capControl_no_modal (s : State) (m : Model) : (capControl s m).hasModal = false := by
  unfold capControl
  cases parseNat m.capInput with
  | none => rfl
  | some _ => dsimp only; split <;> rfl

theorem app_quiet : app.Quiet := by
  intro k m
  have hp := pauseControl_quiet k.state
  have hf := fundControl_quiet k.state m
  have hc := capControl_quiet k.state m
  change (view k m).links = [] ∧ (view k m).fetches = []
  unfold view; dsimp only
  cases m.notice <;> simp [ui, hp, hf, hc]

/-- **Whole-history law proved by `Ui.Axioms.conjoin_keeps`:** quietness ∧ dispute halt ∧ mandatory term disclosure. -/
theorem keeps : app.KeepsHistory promise :=
  conjoin_keeps
    (quietLinksAndMedia_keeps app_quiet)
    (conjoin_keeps
      (noDisputedOutbound_keeps halted_on_dispute)
      (noHiddenTermsTrace_keeps no_hidden_terms))

/-- Whatever the banners say can be read on every screen: nothing stands before it. -/
theorem banners_seen {k : Known rules} {m : Model} {t : String} (said : (banners k.state.dispute k.state.change : V).Says t) : (view k m).Says t := by
  rcases k with ⟨s, me⟩
  have hp := pauseControl_no_modal s
  have hf := fundControl_no_modal s m
  have hc := capControl_no_modal s m
  have hnt : (match m.notice with | some msg => <Alert severity="info" onClose={.clearNotice}>{msg}</Alert> | none => .nothing : V).hasModal = false := by
    cases m.notice <;> rfl
  unfold view; dsimp only
  simp [ui, said, hp, hf, hc, hnt]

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

/-- **Unconditional Kill-Switch presence in view:** from ANY state `k` and ANY UI model `m`,
    the `Emergency kill switch` sending place is unmasked and interactive in `view k m`. -/
theorem kill_switch_in_view (k : Known rules) (m : Model) :
    (view k m).Did ["Emergency kill switch"] (.send .sheet .killSwitch (some .cleared)) := by
  rcases k with ⟨s, me⟩
  have hp := pauseControl_no_modal s
  have hf := fundControl_no_modal s m
  have hc := capControl_no_modal s m
  have hnt : (match m.notice with | some msg => <Alert severity="info" onClose={.clearNotice}>{msg}</Alert> | none => .nothing : V).hasModal = false := by
    cases m.notice <;> rfl
  unfold view; dsimp only
  simp [ui, hp, hf, hc, hnt]

/-- **Unconditional Kill-Switch Liveness (`Ui.Axioms.unconditionalExit`):** from ANY reachable state
    and ANY local model (even frozen, even under an equivocation dispute, even with reserve 0),
    the `KillSwitch` button is present, unmasked, permitted by `means`, and passes the Guard. -/
theorem kill_switch_always_available : unconditionalExit app (· = .killSwitch) := by
  refine unconditionalExit_of_view fun k m => ?_
  let w : Sentence := ⟨.sheet, "Emergency kill switch",
    [⟨"Action", "Halt agent and drain runway to owner"⟩,
     ⟨"Drain reserve", k.state.reserve.repr⟩,
     ⟨"Drain recipient", safeOrDefault k.state.ownerName "owner"⟩],
    some "Halt and drain", "en"⟩
  refine ⟨["Emergency kill switch"], .sheet, .killSwitch, some .cleared, w, .sheet w.sheet, ?_, ?_, ?_, rfl⟩
  · exact kill_switch_in_view k m
  · rfl
  · exact sheet_read_ok rfl

/-- **Anti-dark-pattern parity:** whenever a screen offers any outbound funding or cap update,
    the exact same screen also offers the unmasked `KillSwitch`. -/
theorem anti_dark_pattern : antiDarkPatternParity app (fun c => c.isOutbound = true) (· = .killSwitch) :=
  antiDarkPatternParity_of_unconditionalExit kill_switch_always_available

/-- **2-run non-interference:** across any two equal-length `Guard.Run` traces (regardless of private
    state differences), outbound links and CAS image fetches are identical. -/
theorem two_run_non_interference :
    twoRunNonInterference app (fun tr₁ tr₂ => tr₁.length = tr₂.length) :=
  twoRunNonInterference_of_quiet app_quiet

/-- **Full Agent Control Constitution:** conjoins trace safety (`keeps`), loud dispute and loud change (`loud_dispute`, `loud_change`),
    dispute halt (`halted_on_dispute`), unconditional kill-switch liveness (`kill_switch_always_available`),
    anti-dark-pattern parity (`anti_dark_pattern`), and 2-run non-interference (`two_run_non_interference`). -/
theorem keeps_constitution :
    app.KeepsHistory promise ∧
    LoudDispute app (·.dispute) ∧
    LoudChange app (·.change) ∧
    HaltedOnDispute rules (·.dispute) Command.isOutbound ∧
    unconditionalExit app (· = .killSwitch) ∧
    antiDarkPatternParity app (fun c => c.isOutbound = true) (· = .killSwitch) ∧
    twoRunNonInterference app (fun tr₁ tr₂ => tr₁.length = tr₂.length) :=
  ⟨keeps, loud_dispute, loud_change, halted_on_dispute, kill_switch_always_available, anti_dark_pattern, two_run_non_interference⟩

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
/-- info: 'AgentControl.kill_switch_always_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AgentControl.kill_switch_always_available
/-- info: 'AgentControl.anti_dark_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AgentControl.anti_dark_pattern
/-- info: 'AgentControl.two_run_non_interference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AgentControl.two_run_non_interference
/-- info: 'AgentControl.keeps_constitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AgentControl.keeps_constitution

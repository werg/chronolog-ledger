import Ui
import UiKit
import Finality
import Pay
import ChronologLedger.Window
open Ui Ui.Axioms UiKit Finality ChronologLedger

/-!
# Coordinated two-ledger deal as one screen act (Spec 19 §7 #1, Spec 21 §5, Spec 28 §8)

A deal across two ledgers (`giveSide` and `getSide`) stays two ledger transactions because no signature
makes two independent logs act as one; each leg uses a timelocked `terms` hold (`bound = true`) that
lets its owner reclaim unconditionally once the deadline passes.

This app presents both legs and both outcomes (settlement or timeout reclaim) as ONE coherent screen:
- `lock give get days`: locks `give` on `giveSide` in a timelocked `terms` account for the counterparty,
  with a Guard sheet stating both ledgers, both amounts, counterparty provenance, and the reclaim deadline.
- `settle`: claims the counterparty's `getHold` on `getSide` into `me`'s account.
- `reclaim`: unconditionally recovers an expired `giveHold` on `giveSide` (remains open even in a dispute).
- `refund`: returns the counterparty's `getHold` on `getSide` back to them (remains open even in a dispute).

Proved over all reachable histories (zero `sorry`, standard 3 axioms only):
- `same_effect`: identical Guard words yield identical canonical `Deal` bytes on the exact same ledger.
- `targets_correct_ledger`: `lock`/`reclaim` bind to `giveSide`, `settle`/`refund` bind to `getSide`.
- `halted_on_dispute`: `lock` halts if EITHER ledger is in dispute, while `reclaim` and `refund` stay open.
- `loud_dispute_give` / `loud_dispute_get` / `loud_change_give` / `loud_change_get`: unmasked on every screen.
- `truthful_finality_give` / `truthful_finality_get`: provisional balances on either ledger are never shown as final.
- `always_can_reclaim`: whenever `giveHold` is mine and expired, on EVERY reachable screen (even during a dispute),
  the `Reclaim expired lock` button is present and passes the Guard.
- `keeps`: whole-history law (zero leaks, zero disputed outbound commands, zero hidden terms).
-/

namespace CrossLedger
open Pay (Currency)
open UiKit (Inert each_inert)

/-- One ledger leg of a two-ledger deal. -/
structure Side where
  label : String
  currency : Currency
  own : _root_.Person.Own
  termsProgram : ByteArray
  termsWork : Nat
  has : Nat
  final : Nat
  dispute : Option String := none
  change : Option String := none

/-- A timelocked `terms` hold standing on one of the two ledgers. -/
structure Hold where
  id : String
  account : ByteArray
  much : Nat
  counterparty : ByteArray
  until_ : String
  expired : Bool
  mine : Bool

structure State where
  meKey : ByteArray
  meName : String
  counterpartyKey : ByteArray
  counterpartyName : String
  counterpartySource : NameSource
  giveSide : Side
  getSide : Side
  giveHold : Option Hold := none
  getHold : Option Hold := none
  today : Nat

inductive Command
  /-- Lock `give` on `giveSide` for `counterparty`, expecting `get` on `getSide`, reclaimable after `days`. -/
  | lock (give get days : Nat)
  /-- Claim the counterparty's `getHold` on `getSide`. -/
  | settle
  /-- Reclaim my expired `giveHold` on `giveSide` (unconditional exit). -/
  | reclaim
  /-- Return the counterparty's `getHold` on `getSide` back to them. -/
  | refund
  deriving DecidableEq, BEq

def Command.isOutbound : Command → Bool
  | .lock _ _ _ => true
  | .settle | .reclaim | .refund => false

def State.anyDispute (s : State) : Option String := s.giveSide.dispute.orElse fun _ => s.getSide.dispute

-- ---- Exact canonical `Deal` bytes matching `@chronolog-ledger/kit` (`terms.hold`, `terms.capture`, `terms.takeAside`, `terms.handBack`)

def DAY_MS : Nat := 86400000
def written (v : CborVal) : Option ByteArray := (encodeLedgerCbor v).toOption

def Side.at_ (side : Side) (me : PrincipalId) : Pay.Where :=
  ⟨side.currency.logId, side.currency.domainId, side.currency.asset, me, side.own⟩

def Side.termsAsk (side : Side) (at_ : PrincipalId) (first : Option Begins) (pays : List Pays) (input : Option ByteArray) : Ask :=
  { at_, first, program := side.termsProgram, input,
    fuel := side.termsWork + (first.map (·.input.size)).getD 0 + (input.map (·.size)).getD 0, pays }

/-- `Terms` of a bound timelocked hold: only `taker` may claim it to `taker`; after `days`, owner reclaims unconditionally. -/
def holdTerms (side : Side) (owner taker : PrincipalId) (much days : Nat) : CborVal := fields [
  ("owner", .bytes owner), ("of", .bytes side.currency.asset), ("amount", amountBytes much),
  ("reference", .null), ("takers", .array [.bytes taker]), ("to", .bytes taker),
  ("price", .null), ("period", .null), ("fromMs", .uint 0),
  ("until", fields [("kind", .text "for"), ("ms", .uint (days * DAY_MS))]), ("bound", .bool true)]

def Command.deal (s : State) (once : Digest32) : Command → Option Deal
  | .lock give _ days =>
      if give < 2^256 ∧ days > 0 then
        (_root_.Person.at_ s.giveSide.own.program s.counterpartyKey).bind fun taker =>
          (_root_.Person.mine s.giveSide.own s.meKey).bind fun (mine, _) =>
            (written (holdTerms s.giveSide mine taker give days)).bind fun terms =>
              let lot := accountId s.giveSide.termsProgram once terms
              (_root_.Person.told s.giveSide.own s.meKey { gives := [⟨0, give, .account lot, false⟩] }
                [⟨s.giveSide.currency.asset, lot⟩] (_root_.Person.capOf s.giveSide.currency.asset give)).map fun (mine, own) =>
                (s.giveSide.at_ s.meKey).entry once mine [.account (mine, s.giveSide.currency.asset)]
                  [s.giveSide.termsAsk lot (some ⟨once, terms⟩) [] none, own]
      else none
  | .settle =>
      s.getHold.bind fun h =>
        (_root_.Person.told s.getSide.own s.meKey {} []).bind fun (mine, own) =>
          (written (fields [("kind", .text "take"),
            ("parts", .array [fields [("to", .bytes mine), ("amount", amountBytes h.much)]]),
            ("taker", .bytes mine)])).map fun input =>
            (s.getSide.at_ s.meKey).entry once mine [.account (h.account, s.getSide.currency.asset)]
              [own, s.getSide.termsAsk h.account none [⟨s.getSide.currency.asset, mine⟩] (some input)]
  | .reclaim =>
      s.giveHold.bind fun h =>
        (_root_.Person.told s.giveSide.own s.meKey {} []).bind fun (mine, own) =>
          (written (fields [("kind", .text "back"), ("amount", amountBytes h.much), ("taker", .bytes mine)])).map fun input =>
            (s.giveSide.at_ s.meKey).entry once mine [.account (h.account, s.giveSide.currency.asset)]
              [own, s.giveSide.termsAsk h.account none [⟨s.giveSide.currency.asset, mine⟩] (some input)]
  | .refund =>
      s.getHold.bind fun h =>
        (_root_.Person.at_ s.getSide.own.program h.counterparty).bind fun ownerAcc =>
          (_root_.Person.told s.getSide.own s.meKey {} []).bind fun (mine, own) =>
            (written (fields [("kind", .text "back"), ("amount", amountBytes h.much), ("taker", .bytes mine)])).map fun input =>
              (s.getSide.at_ s.meKey).entry once mine [.account (h.account, s.getSide.currency.asset)]
                [own, s.getSide.termsAsk h.account none [⟨s.getSide.currency.asset, ownerAcc⟩] (some input)]

def Command.bytes (s : State) (c : Command) (once : Digest32) : Option ByteArray :=
  (c.deal s once).bind fun b => (encodeLedgerCbor (encodeDeal b)).toOption

-- ---- Words on the Guard sheet (all readable, safe, and injective)

def Side.safeLabel (side : Side) : String := safeOrDefault side.label "ledger"
def Side.money (side : Side) (n : Nat) : String := unitMoney side.currency.decimals side.currency.name n
def State.counterpartyShown (s : State) : String :=
  safeOrDefault s.counterpartyName "counterparty" ++ " (" ++ safeOrDefault s.counterpartySource.tag "directory" ++ ")"

def requiredTerms (s : State) (_ : Reader) : Command → List Field
  | .lock give get days =>
      [⟨"With", s.counterpartyShown⟩,
       ⟨"You lock on " ++ s.giveSide.safeLabel, s.giveSide.money give⟩,
       ⟨"In exchange for on " ++ s.getSide.safeLabel, s.getSide.money get⟩,
       ⟨"Reclaimable unconditionally after", days.repr ++ " days"⟩]
  | .settle =>
      match s.getHold with
      | some h => [⟨"Ledger", s.getSide.safeLabel⟩, ⟨"You claim", s.getSide.money h.much⟩, ⟨"From hold", safeOrDefault h.id "hold"⟩]
      | none => []
  | .reclaim =>
      match s.giveHold with
      | some h => [⟨"Ledger", s.giveSide.safeLabel⟩, ⟨"Returns to you", s.giveSide.money h.much⟩, ⟨"Hold", safeOrDefault h.id "hold"⟩]
      | none => []
  | .refund =>
      match s.getHold with
      | some h => [⟨"Ledger", s.getSide.safeLabel⟩, ⟨"Returns to counterparty", s.getSide.money h.much⟩, ⟨"Hold", safeOrDefault h.id "hold"⟩]
      | none => []

def means (s : State) (me : Reader) : Command → Option Sentence
  | .lock give get days =>
      if s.anyDispute.isNone && give > 0 && give ≤ s.giveSide.has && get > 0 && days > 0 && days ≤ 30 && give < 2^128 then
        some ⟨.sheet, "Lock cross-ledger deal", requiredTerms s me (.lock give get days), some "Lock funds"⟩
      else none
  | .settle =>
      match s.getHold with
      | some h => if s.getSide.dispute.isNone && !h.mine && !h.expired && h.much > 0 then
          some ⟨.sheet, "Claim counterparty lock", requiredTerms s me .settle, some "Claim funds"⟩
        else none
      | none => none
  | .reclaim =>
      match s.giveHold with
      | some h => if h.mine && h.expired && h.much > 0 then
          some ⟨.sheet, "Reclaim expired lock", requiredTerms s me .reclaim, some "Reclaim funds"⟩
        else none
      | none => none
  | .refund =>
      match s.getHold with
      | some h => if !h.mine && h.much > 0 then
          some ⟨.sheet, "Return counterparty lock", requiredTerms s me .refund, some "Return funds"⟩
        else none
      | none => none

/-- Why it can't be sent. -/
def why (s : State) (_ : Reader) : Command → String
  | .lock give get days =>
      if s.anyDispute.isSome then "Not while the signers of one of the two ledgers contradict one another"
      else if give = 0 then NOTHING
      else if give > s.giveSide.has then youHave s.giveSide.currency.decimals s.giveSide.currency.name s.giveSide.has
      else if give ≥ 2^128 then TOO_MUCH
      else if get = 0 then "Say how much you get for it"
      else if days = 0 then A_DAY
      else "It can last for 30 days at most"
  | .settle => match s.getHold with
    | none => "Nothing is set aside for you"
    | some h => if h.mine then "It is your own" else if h.expired then "Its time is over" else if h.much = 0 then "There is nothing in it" else IN_DISPUTE
  | .reclaim => match s.giveHold with
    | none => "You have set nothing aside"
    | some h => if !h.mine then "It isn\u2019t yours" else if h.much = 0 then "There is nothing in it" else "You can have it back after " ++ safeOrDefault h.until_ "its time"
  | .refund => match s.getHold with
    | none => "Nothing is set aside for you"
    | some h => if h.mine then "It is your own" else "There is nothing in it"
theorem why_plain (s : State) (me : Reader) (c : Command) : Plain (why s me c) := by
  cases c <;> simp only [why] <;> (repeat' split) <;>
    first | infer_instance | plain | exact Plain.then_ (by plain) (safe_orDefault _ _ (by simp only [safeText, safeLit]))

def rules : Signed where
  State := State
  Command := Command
  means := means
  why s me c := some (why s me c)
  bytes := Command.bytes

/-- **Nobody has to guess:** beside everything that can't be sent stands why. -/
theorem explained : Explained rules.toWorld := UiKit.explained rfl why_plain

-- ---- Safety & injectivity proofs (concise thanks to `UiKit`)

private theorem safeLines_sideMoney (side : Side) (n : Nat) : safeLines (side.money n) = true := safe_unitMoney _ _ n

private theorem safeText_sideLabel (side : Side) : safeText side.safeLabel = true :=
  safeText_safeOrDefault _ _ (by simp only [safeText, safeLit])

private theorem safeLines_sideLabel (side : Side) : safeLines side.safeLabel = true :=
  safeLines_of_safeText (safeText_sideLabel side)

private theorem safeText_append {a b : String} (ha : safeText a = true) (hb : safeText b = true) : safeText (a ++ b) = true :=
  safe_append ha hb

private theorem safeLines_cp (s : State) : safeLines s.counterpartyShown = true := by
  have h1 := safeLines_of_safeText (safeText_safeOrDefault s.counterpartyName "counterparty" (by simp only [safeText, safeLit]))
  have h2 := safeLines_of_safeText (safeText_safeOrDefault s.counterpartySource.tag "directory" (by simp only [safeText, safeLit]))
  unfold State.counterpartyShown
  exact safe_append (safe_append (safe_append h1 (by simp only [safeLit])) h2) (by simp only [safeLit])

private theorem means_title {s : State} {me : Reader} {c : Command} {w : Sentence} (h : means s me c = some w) :
    w.title = match c with
      | .lock _ _ _ => "Lock cross-ledger deal"
      | .settle => "Claim counterparty lock"
      | .reclaim => "Reclaim expired lock"
      | .refund => "Return counterparty lock" := by
  cases c with
  | lock g r d =>
      simp only [means] at h
      split at h <;> cases h; rfl
  | settle =>
      simp only [means] at h
      cases hg : s.getHold with
      | none => simp [hg] at h
      | some hd => simp only [hg] at h; split at h <;> cases h; rfl
  | reclaim =>
      simp only [means] at h
      cases hg : s.giveHold with
      | none => simp [hg] at h
      | some hd => simp only [hg] at h; split at h <;> cases h; rfl
  | refund =>
      simp only [means] at h
      cases hg : s.getHold with
      | none => simp [hg] at h
      | some hd => simp only [hg] at h; split at h <;> cases h; rfl

/-- **Same words, same command** (and therefore exact same signed ledger bytes). -/
theorem same_command {s : State} {me : Reader} {c₁ c₂ : Command} {w : Sentence}
    (h₁ : means s me c₁ = some w) (h₂ : means s me c₂ = some w) : c₁ = c₂ := by
  have ht := (means_title h₁).symm.trans (means_title h₂)
  cases c₁ <;> cases c₂
  · simp only [means] at h₁ h₂
    split at h₁
    · split at h₂
      · have eq := h₁.trans h₂.symm
        simp only [Option.some.injEq, Sentence.mk.injEq, requiredTerms, List.cons.injEq, Field.mk.injEq, true_and, and_true] at eq
        have hg := (amount_then (by simpa only [Side.money, unitMoney, String.append_assoc] using eq.1)).1
        have hr := (amount_then (by simpa only [Side.money, unitMoney, String.append_assoc] using eq.2.1)).1
        have hd := by
          have hl := congrArg String.toList eq.2.2
          simp only [String.toList_append] at hl
          obtain ⟨hd', _⟩ := List.append_inj' hl rfl
          exact Nat.repr_injective (String.toList_injective hd')
        rw [hg, hr, hd]
      · cases h₂
    · cases h₁
  all_goals first | rfl | (dsimp only at ht; exact absurd ht (by decide))

theorem same_effect : rules.SameEffect := fun _ me _ _ _ h₁ h₂ _ => by rw [same_command (me := me) h₁ h₂]

/-- **Correct ledger binding:** `lock` and `reclaim` bind strictly to `giveSide`, `settle` and `refund` strictly to `getSide`. -/
theorem targets_correct_ledger {s : State} {c : Command} {once : Digest32} {b : Deal} (h : c.deal s once = some b) :
    match c with
    | .lock _ _ _ | .reclaim => b.logId = s.giveSide.currency.logId ∧ b.domainId = s.giveSide.currency.domainId
    | .settle | .refund => b.logId = s.getSide.currency.logId ∧ b.domainId = s.getSide.currency.domainId := by
  cases c with
  | lock give get days =>
      simp only [Command.deal] at h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h
        exact ⟨rfl, rfl⟩
      · cases h
  | settle =>
      simp only [Command.deal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, rfl⟩ := h
      exact ⟨rfl, rfl⟩
  | reclaim =>
      simp only [Command.deal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, rfl⟩ := h
      exact ⟨rfl, rfl⟩
  | refund =>
      simp only [Command.deal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h
      exact ⟨rfl, rfl⟩

/-- **S3 — Halted on dispute:** if EITHER ledger has an active equivocation dispute, `lock` is refused while `reclaim` and `refund` remain open. -/
theorem halted_on_dispute : HaltedOnDispute rules.toWorld State.anyDispute Command.isOutbound := by
  intro s me c hd hout
  have hn : s.anyDispute.isNone = false := by cases h : s.anyDispute with | none => simp [h] at hd | some _ => rfl
  cases c with
  | lock _ _ _ => simp only [rules, means, hn, Bool.false_and, Bool.false_eq_true, ite_false]
  | settle | reclaim | refund => simp [Command.isOutbound] at hout

/-- **Every command stands on a Guard sheet with all its terms readable.** -/
theorem no_hidden_terms : noHiddenTerms rules.toWorld (fun _ => True) requiredTerms := by
  intro s me c w _ hm
  have hcp := safeLines_cp s
  have hgm := safeLines_sideMoney s.giveSide
  have hrm := safeLines_sideMoney s.getSide
  have hgl := safeLines_sideLabel s.giveSide
  have hrl := safeLines_sideLabel s.getSide
  have hglt : safe false ("You lock on " ++ s.giveSide.safeLabel) = true :=
    safeText_append (by simp only [safeText, safeLit]) (safeText_sideLabel s.giveSide)
  have hrlt : safe false ("In exchange for on " ++ s.getSide.safeLabel) = true :=
    safeText_append (by simp only [safeText, safeLit]) (safeText_sideLabel s.getSide)
  cases c with
  | lock give get days =>
      simp only [rules, means] at hm
      split at hm <;> try exact absurd hm.symm (Option.some_ne_none _)
      rw [← Option.some.inj hm]
      refine ⟨?_, fun _ h => h⟩
      have hdays : safeLines (days.repr ++ " days") = true := safe_append (safe_repr days) (by simp only [safeLit])
      simp only [Sentence.safe, requiredTerms, List.all_cons, List.all_nil, hcp, hgm, hrm, hglt, hrlt, hdays, safeText, safeLit, Option.toList_some, Bool.and_self]
  | settle =>
      simp only [rules, means] at hm
      cases hg : s.getHold with
      | none => simp [hg] at hm
      | some h =>
          simp only [hg] at hm
          split at hm <;> try exact absurd hm.symm (Option.some_ne_none _)
          rw [← Option.some.inj hm]
          refine ⟨?_, fun _ hf => hf⟩
          have hid : safeLines (safeOrDefault h.id "hold") = true :=
            safe_orDefault _ _ (by simp only [safeText, safeLit])
          simp only [Sentence.safe, requiredTerms, hg, List.all_cons, List.all_nil, hrl, hrm, hid, safeText, safeLit, Option.toList_some, Bool.and_self]
  | reclaim =>
      simp only [rules, means] at hm
      cases hg : s.giveHold with
      | none => simp [hg] at hm
      | some h =>
          simp only [hg] at hm
          split at hm <;> try exact absurd hm.symm (Option.some_ne_none _)
          rw [← Option.some.inj hm]
          refine ⟨?_, fun _ hf => hf⟩
          have hid : safeLines (safeOrDefault h.id "hold") = true :=
            safe_orDefault _ _ (by simp only [safeText, safeLit])
          simp only [Sentence.safe, requiredTerms, hg, List.all_cons, List.all_nil, hgl, hgm, hid, safeText, safeLit, Option.toList_some, Bool.and_self]
  | refund =>
      simp only [rules, means] at hm
      cases hg : s.getHold with
      | none => simp [hg] at hm
      | some h =>
          simp only [hg] at hm
          split at hm <;> try exact absurd hm.symm (Option.some_ne_none _)
          rw [← Option.some.inj hm]
          refine ⟨?_, fun _ hf => hf⟩
          have hid : safeLines (safeOrDefault h.id "hold") = true :=
            safe_orDefault _ _ (by simp only [safeText, safeLit])
          simp only [Sentence.safe, requiredTerms, hg, List.all_cons, List.all_nil, hrl, hrm, hid, safeText, safeLit, Option.toList_some, Bool.and_self]

-- ---- The UI: one unified screen for both legs and both outcomes

structure Model where
  giveTyped : String := ""
  getTyped : String := ""
  daysTyped : String := "1"
  notice : Option String := none

inductive Happens
  | setGive (v : String)
  | setGet (v : String)
  | setDays (v : String)
  | started
  | clear

abbrev V := View Happens Command

def provisionalSide (side : Side) : String :=
  soFar (side.money side.final) ++ (" on " ++ side.safeLabel)

def settledSide (side : Side) : String :=
  if side.has = side.final then ALL_FINAL else provisionalSide side

def lockControl (s : State) (m : Model) : V :=
  match typed s.giveSide.currency.decimals m.giveTyped, typed s.getSide.currency.decimals m.getTyped, typed 0 m.daysTyped with
  | some g, some r, some d => <Button variant="contained" sendSheet={Command.lock g r d} after={.started}>Lock cross-ledger deal</Button>
  | _, _, _ => <Button variant="contained" disabled>Enter both amounts and the days</Button>

def settleControl (s : State) : V :=
  match s.getHold with
  | some h =>
      if !h.mine then
        <Button variant="contained" color="success" sendSheet={Command.settle} after={.started}>Claim counterparty lock</Button>
      else .nothing
  | none => .nothing

def reclaimControl (s : State) : V :=
  match s.giveHold with
  | some h =>
      if h.mine then
        <Button variant="outlined" color="warning" sendSheet={Command.reclaim} after={.started}>Reclaim expired lock</Button>
      else .nothing
  | none => .nothing

def refundControl (s : State) : V :=
  match s.getHold with
  | some h =>
      if !h.mine then
        <Button variant="outlined" sendSheet={Command.refund} after={.started}>Return counterparty lock</Button>
      else .nothing
  | none => .nothing

def noticeView (m : Model) : V :=
  match m.notice with
  | some msg => <Alert severity="info" onClose={.clear}>{msg}</Alert>
  | none => .nothing

def view (k : Known rules) (m : Model) : V :=
  let s := k.state;
  <Container maxWidth="sm" sx={{py: 3}}>
    <Stack spacing={2}>
      {banners s.giveSide.dispute s.giveSide.change}
      {banners s.getSide.dispute s.getSide.change}
      <Typography variant="h5">Cross-ledger deal with {s.counterpartyShown}</Typography>
      {noticeView m}
      <Card variant="outlined">
        <CardHeader title={"Give leg · " ++ s.giveSide.safeLabel} subheader={settledSide s.giveSide}/>
        <CardContent>
          <Stack spacing={1.5}>
            <Typography variant="h6">{s.giveSide.money s.giveSide.has}</Typography>
            {amountField s.giveSide.currency.decimals ("Amount to lock (" ++ safeOrDefault s.giveSide.currency.name "units" ++ ")") m.giveTyped .setGive}
            {amountField s.getSide.currency.decimals ("Expected in return (" ++ safeOrDefault s.getSide.currency.name "units" ++ ")") m.getTyped .setGet}
            {amountField 0 "Reclaim timeout (days)" m.daysTyped .setDays}
            <Stack direction="row" spacing={1}>
              {lockControl s m}
              {reclaimControl s}
            </Stack>
          </Stack>
        </CardContent>
      </Card>
      <Card variant="outlined">
        <CardHeader title={"Receive leg · " ++ s.getSide.safeLabel} subheader={settledSide s.getSide}/>
        <CardContent>
          <Stack spacing={1.5}>
            <Typography variant="h6">{s.getSide.money s.getSide.has}</Typography>
            <Stack direction="row" spacing={1}>
              {settleControl s}
              {refundControl s}
            </Stack>
          </Stack>
        </CardContent>
      </Card>
    </Stack>
  </Container>

def next (_ : Known rules) (m : Model) : Happens → Model
  | .setGive v => { m with giveTyped := v }
  | .setGet v => { m with getTyped := v }
  | .setDays v => { m with daysTyped := v }
  | .started => { m with notice := some "Sending to ledger…" }
  | .clear => { m with notice := none }

def answered (m : Model) (_ : Command) : Option String → Model
  | none => { m with giveTyped := "", getTyped := "", notice := some "Confirmed on ledger" }
  | some why => { m with notice := some ("Refused: " ++ why) }

def app : App rules where
  Model := Model
  Happens := Happens
  start := {}
  next := next
  answered := answered
  view := view

-- ---- Whole-history, finality, dispute, and unconditional exit liveness proofs

def promise : HistoryLaw rules :=
  conjoin (quietLinksAndMedia rules.toWorld)
    (conjoin (noDisputedOutbound rules.toWorld State.anyDispute Command.isOutbound)
      (noHiddenTermsTrace rules.toWorld (fun _ => True) requiredTerms))

private theorem lockControl_inert (s : State) (m : Model) : Inert (lockControl s m) := by
  unfold lockControl; repeat' split
  all_goals exact ⟨by simp [ui], by simp [ui], rfl⟩
private theorem settleControl_inert (s : State) : Inert (settleControl s) := by
  unfold settleControl; repeat' split
  all_goals exact ⟨by simp [ui], by simp [ui], rfl⟩
private theorem reclaimControl_inert (s : State) : Inert (reclaimControl s) := by
  unfold reclaimControl; repeat' split
  all_goals exact ⟨by simp [ui], by simp [ui], rfl⟩
private theorem refundControl_inert (s : State) : Inert (refundControl s) := by
  unfold refundControl; repeat' split
  all_goals exact ⟨by simp [ui], by simp [ui], rfl⟩
private theorem noticeView_inert (m : Model) : Inert (noticeView m) := by
  unfold noticeView; split <;> exact ⟨by simp [ui], by simp [ui], rfl⟩

theorem app_quiet : app.Quiet := by
  intro k m
  have hl := lockControl_inert k.state m; have hs := settleControl_inert k.state
  have hr := reclaimControl_inert k.state; have hf := refundControl_inert k.state
  have hn := noticeView_inert m
  unfold Inert at hl hs hr hf hn
  change (view k m).links = [] ∧ (view k m).fetches = []
  unfold view; dsimp only
  simp [ui, hl, hs, hr, hf, hn]

theorem keeps : app.KeepsHistory promise :=
  conjoin_keeps (quietLinksAndMedia_keeps app_quiet)
    (conjoin_keeps (noDisputedOutbound_keeps halted_on_dispute) (noHiddenTermsTrace_keeps no_hidden_terms))

private theorem give_banners_seen {k : Known rules} {m : Model} {t : String}
    (said : (banners k.state.giveSide.dispute k.state.giveSide.change : V).Says t) : (view k m).Says t := by
  rcases k with ⟨s, me⟩
  have hl := (lockControl_inert s m).2.2; have hs := (settleControl_inert s).2.2
  have hr := (reclaimControl_inert s).2.2; have hf := (refundControl_inert s).2.2
  have hn := (noticeView_inert m).2.2
  unfold view; dsimp only
  simp [ui, said, hl, hs, hr, hf, hn]

private theorem get_banners_seen {k : Known rules} {m : Model} {t : String}
    (said : (banners k.state.getSide.dispute k.state.getSide.change : V).Says t) : (view k m).Says t := by
  rcases k with ⟨s, me⟩
  have hl := (lockControl_inert s m).2.2; have hs := (settleControl_inert s).2.2
  have hr := (reclaimControl_inert s).2.2; have hf := (refundControl_inert s).2.2
  have hn := (noticeView_inert m).2.2
  unfold view; dsimp only
  simp [ui, said, hl, hs, hr, hf, hn]

theorem loud_dispute_give : LoudDispute app (·.giveSide.dispute) := by
  intro tr sent k m _ msg hd
  dsimp only at hd
  exact ⟨give_banners_seen (hd ▸ (banners_dispute _ msg).1), give_banners_seen (hd ▸ (banners_dispute _ msg).2)⟩

theorem loud_dispute_get : LoudDispute app (·.getSide.dispute) := by
  intro tr sent k m _ msg hd
  dsimp only at hd
  exact ⟨get_banners_seen (hd ▸ (banners_dispute _ msg).1), get_banners_seen (hd ▸ (banners_dispute _ msg).2)⟩

theorem loud_change_give : LoudChange app (·.giveSide.change) := by
  intro tr sent k m _ msg hc
  dsimp only at hc
  exact ⟨give_banners_seen (hc ▸ (banners_change _ msg).1), give_banners_seen (hc ▸ (banners_change _ msg).2)⟩

theorem loud_change_get : LoudChange app (·.getSide.change) := by
  intro tr sent k m _ msg hc
  dsimp only at hc
  exact ⟨get_banners_seen (hc ▸ (banners_change _ msg).1), get_banners_seen (hc ▸ (banners_change _ msg).2)⟩

theorem truthful_finality_give : TruthfulFinality app (·.giveSide.has) (·.giveSide.final) (fun s => provisionalSide s.giveSide) := by
  intro tr sent k m _ hne
  rcases k with ⟨s, me⟩
  dsimp only at hne
  refine ⟨?_, soFar_then_not_final _ _⟩
  have hl := (lockControl_inert s m).2.2; have hs := (settleControl_inert s).2.2
  have hr := (reclaimControl_inert s).2.2; have hf := (refundControl_inert s).2.2
  have hn := (noticeView_inert m).2.2
  change (view ⟨s, me⟩ m).Says (provisionalSide s.giveSide)
  unfold view; dsimp only
  simp [settledSide, hne, ui, hl, hs, hr, hf, hn]

theorem truthful_finality_get : TruthfulFinality app (·.getSide.has) (·.getSide.final) (fun s => provisionalSide s.getSide) := by
  intro tr sent k m _ hne
  rcases k with ⟨s, me⟩
  dsimp only at hne
  refine ⟨?_, soFar_then_not_final _ _⟩
  have hl := (lockControl_inert s m).2.2; have hs := (settleControl_inert s).2.2
  have hr := (reclaimControl_inert s).2.2; have hf := (refundControl_inert s).2.2
  have hn := (noticeView_inert m).2.2
  change (view ⟨s, me⟩ m).Says (provisionalSide s.getSide)
  unfold view; dsimp only
  simp [settledSide, hne, ui, hl, hs, hr, hf, hn]

/-- **Unconditional cross-ledger exit liveness (Spec 19 §7 #1):** whenever the user has an expired lock on `giveSide`,
    on EVERY reachable screen — even during an equivocation dispute on either ledger or while another action is pending —
    the `Reclaim expired lock` button is present and passes the Guard. -/
theorem always_can_reclaim :
    exitLiveness app (fun k => match k.state.giveHold with | some h => h.mine = true ∧ h.expired = true ∧ 0 < h.much | none => False) (· = .reclaim) := by
  refine exitLiveness_of_view fun k m hex => ?_
  rcases k with ⟨s, me⟩
  dsimp only at hex
  cases hg : s.giveHold with
  | none => rw [hg] at hex; exact hex.elim
  | some h =>
      rw [hg] at hex
      obtain ⟨hmine, hexp, hpos⟩ := hex
      let w : Sentence := ⟨.sheet, "Reclaim expired lock", requiredTerms s me .reclaim, some "Reclaim funds"⟩
      refine ⟨["Reclaim expired lock"], .sheet, .reclaim, some .started, w, .sheet w.sheet, ?_, by simp [rules, means, hg, hmine, hexp, hpos, w], sheet_read_ok rfl, rfl⟩
      have hl := (lockControl_inert s m).2.2; have hs := (settleControl_inert s).2.2
      have hf := (refundControl_inert s).2.2; have hn := (noticeView_inert m).2.2
      change (view ⟨s, me⟩ m).Did ["Reclaim expired lock"] (.send .sheet .reclaim (some .started))
      unfold view reclaimControl; dsimp only
      simp [hg, hmine, ui, hl, hs, hf, hn]

/-- **2-run non-interference:** across any two runs of the same length, outbound links and CAS fetches never leak private state. -/
theorem two_run_non_interference : twoRunNonInterference app (fun tr₁ tr₂ => tr₁.length = tr₂.length) :=
  twoRunNonInterference_of_quiet app_quiet

end CrossLedger

/-- info: 'CrossLedger.same_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CrossLedger.same_effect
/-- info: 'CrossLedger.targets_correct_ledger' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CrossLedger.targets_correct_ledger
/-- info: 'CrossLedger.halted_on_dispute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CrossLedger.halted_on_dispute
/-- info: 'CrossLedger.no_hidden_terms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CrossLedger.no_hidden_terms
/-- info: 'CrossLedger.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CrossLedger.keeps
/-- info: 'CrossLedger.loud_dispute_give' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CrossLedger.loud_dispute_give
/-- info: 'CrossLedger.loud_dispute_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CrossLedger.loud_dispute_get
/-- info: 'CrossLedger.loud_change_give' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CrossLedger.loud_change_give
/-- info: 'CrossLedger.loud_change_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CrossLedger.loud_change_get
/-- info: 'CrossLedger.truthful_finality_give' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CrossLedger.truthful_finality_give
/-- info: 'CrossLedger.truthful_finality_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CrossLedger.truthful_finality_get
/-- info: 'CrossLedger.always_can_reclaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CrossLedger.always_can_reclaim
/-- info: 'CrossLedger.two_run_non_interference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CrossLedger.two_run_non_interference
/-- info: 'CrossLedger.explained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CrossLedger.explained

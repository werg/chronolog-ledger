import Pay
import Finality
import ChronologLedger.Window
open Ui ChronologLedger Finality

/-!
# Flagship Pool App (`crates/contracts/market`, `packages/kit/src/market.ts`, Spec 19 §4–§5)

Three commands producing the EXACT canonical `Deal` CBOR bytes of `kit/market.ts`:
- `swap side brings least`: trade `brings` of one pool asset for at least `least` of the other (`MarketWish.swap` + `Want`).
- `leave shares`: burn `shares` for a proportional part of every pool reserve (`MarketWish.leave`, the unconditional way out). Where the
  pool lets only so much go in a day (Spec 17 §9), it waits under the entry's own name, and the sheet says for how long at the most.
- `collect`: what has waited and is through by now (`MarketWish.collect`).

Security & Liveness theorems (zero `sorry`, standard 3 axioms only):
- `same_effect`: same words imply the exact same signed ledger bytes (`Signed.SameEffect`).
- `halted_on_dispute`: `swap` is refused by `means` during an equivocation dispute (S3), while `leave` remains open.
- `always_can_leave`: from ANY reachable UI state with `myShares > 0` — even during an equivocation dispute, or while
  another action is busy — the `Leave pool` button can be pressed and passes the Guard (`Ui.App.CanSend`).
- `keeps`: whole-history law proving zero leaks (`links = []`, `fetches = []`), `TruthfulFinality` (S2), and `LoudDispute` (S3).
-/

namespace Pool
open UiKit (Plain Explained youHave NOTHING UNREADABLE amountField)
open Pay (Currency amount amount_inj amount_then amount_ends after)

/-- Fixed ledger key where `market.wasm` stores its `PoolBook` (`utf8("book")`). -/

structure PoolAsset where
  name : String
  asset : ByteArray
  /-- How many places after the point its amounts have, as the asset was defined. -/
  decimals : Nat
  poolHas : Nat
  myHas : Nat
  myFinal : Nat

/-- What somebody has coming who left a pool that lets only so much go in a day. -/
structure Waiting where
  ticket : ByteArray
  getsA : Nat
  getsB : Nat
  /-- When all of it is through at the latest. -/
  by_ : String
  /-- Some of it is through by now. -/
  ready : Bool

structure State where
  logId : ByteArray
  domainId : String
  meKey : ByteArray
  meName : String
  poolId : ByteArray
  poolProgram : ByteArray
  /-- What the program needs for what it is asked, beside as much as that has bytes (`workOf` on the device). -/
  work : Nat
  /-- What I have lies in my account. -/
  own : _root_.Person.Own
  assetA : PoolAsset
  assetB : PoolAsset
  shareAsset : ByteArray
  totalShares : Nat
  myShares : Nat
  myFinalShares : Nat
  /-- Certified equivocation dispute from `LedgerSession.dispute()`, if any (Spec 18 S3). -/
  dispute : Option String
  /-- What is said of a change of the ledger's rules that is decided and waits, or that came too soon (Spec 12 §4). -/
  change : Option String := none
  /-- For how many days somebody waits at the most who leaves. None: not at all. -/
  waitDays : Option Nat := none
  /-- What I have coming: what is through, or else what is through next. -/
  waiting : Option Waiting := none

inductive Command
  /-- Trade `brings` of side `0` (assetA → assetB) or `1` (assetB → assetA) for at least `least`. -/
  | swap (side brings least : Nat)
  /-- Burn `shares` for proportional part of both pool assets (`can_leave`). -/
  | leave (shares : Nat)
  /-- Have what is through. -/
  | collect
  deriving DecidableEq, BEq

def Command.isOutbound : Command → Bool
  | .swap _ _ _ => true
  | .leave _ => false
  | .collect => false

-- ---- Exact CBOR encoding of `MarketWish` matching `packages/kit/src/market.ts`

def encodeSwapWish (payee : PrincipalId) (side brings least : Nat) : Option ByteArray :=
  (encodeLedgerCbor (fields [
    ("brings", .uint brings),
    ("kind", .text "swap"),
    ("least", .uint least),
    ("payee", .bytes payee),
    ("side", .uint side)
  ])).toOption

def encodeLeaveWish (payee : PrincipalId) (shares : Nat) (ticket : Option ByteArray) : Option ByteArray :=
  (encodeLedgerCbor (fields [
    ("kind", .text "leave"),
    ("payee", .bytes payee),
    ("shares", .uint shares),
    ("ticket", ticket.elim .null .bytes)
  ])).toOption

def encodeCollectWish (ticket : ByteArray) : Option ByteArray :=
  (encodeLedgerCbor (fields [
    ("kind", .text "collect"),
    ("ticket", .bytes ticket)
  ])).toOption

/-- What the pool is asked, on nobody's word: what it pays, it pays to my account. -/
def poolAsk (s : State) (input : ByteArray) (pays : List Pays) : Ask :=
  { at_ := s.poolId, program := s.poolProgram, input := some input, fuel := s.work + input.size, pays, forSigners := some [] }
/-- One entry that my key signs. `by_`: whose word carries it out once. -/
def entry (s : State) (once : Digest32) (by_ : PrincipalId) (sources : List Source) (asks : List Ask) : Deal :=
  { logId := s.logId, domainId := s.domainId, validUntilMs := (untilMinute once).map (· * 60000), once := ⟨by_, once⟩, signers := [s.meKey], sources, asks }

/-- What my account is told to bring a pool: so much of an asset, and what has to come back to it. -/
def bringing (much : Nat) (to : To) (wants : List _root_.Person.Wanted := []) : _root_.Person.Act := { gives := [⟨0, much, to, false⟩], wants }

/-- Build the exact `Deal` matching `@chronolog-ledger/kit`'s `drawUp(..., trade(...))` and `drawUp(..., leavePool(...))`. -/
def Command.deal (s : State) (once : Digest32) : Command → Option Deal
  | .swap side brings least =>
    if (side = 0 ∨ side = 1) ∧ brings < 2^256 ∧ least < 2^256 then
      let given := if side = 0 then s.assetA.asset else s.assetB.asset
      let got := if side = 0 then s.assetB.asset else s.assetA.asset
      (_root_.Person.mine s.own s.meKey).bind fun (mine, _) => (encodeSwapWish mine side brings least).bind fun input =>
        (_root_.Person.told s.own s.meKey (bringing brings (.account s.poolId) [⟨got, mine, least⟩]) [⟨given, s.poolId⟩] (_root_.Person.capOf given brings)).map fun (mine, own) =>
          entry s once mine [.account (mine, given), .account (s.poolId, got)] [poolAsk s input [⟨got, mine⟩], own]
    else none
  | .leave shares =>
    if shares < 2^256 then
      let ticket := s.waitDays.map fun _ => once
      (_root_.Person.mine s.own s.meKey).bind fun (mine, _) => (encodeLeaveWish mine shares ticket).bind fun input =>
        (_root_.Person.told s.own s.meKey (bringing shares (.supply ⟨s.shareAsset, none⟩)) [] (_root_.Person.capOf s.shareAsset shares)).map fun (mine, own) =>
          entry s once mine [.account (mine, s.shareAsset), .account (s.poolId, s.assetA.asset), .account (s.poolId, s.assetB.asset), .supply ⟨s.shareAsset, none⟩]
            [poolAsk s input [⟨s.assetA.asset, mine⟩, ⟨s.assetB.asset, mine⟩], own]
    else none
  -- Nothing of mine goes into it, so my account says nothing
  | .collect =>
    s.waiting.bind fun w => (_root_.Person.mine s.own s.meKey).bind fun (mine, _) => (encodeCollectWish w.ticket).map fun input =>
      entry s once s.meKey [.account (s.poolId, s.assetA.asset), .account (s.poolId, s.assetB.asset)]
        [poolAsk s input [⟨s.assetA.asset, mine⟩, ⟨s.assetB.asset, mine⟩]]

def Command.bytes (s : State) (c : Command) (once : Digest32) : Option ByteArray :=
  (c.deal s once).bind fun b => (encodeLedgerCbor (encodeDeal b)).toOption

-- ---- Truthful, effect-determining `means` (with dispute halting for `swap` and unconditional `leave`)

def PoolAsset.money (a : PoolAsset) (n : Nat) : String := amount a.decimals n ++ " " ++ a.name

/-- When it is paid, if not at once. -/
def paidOut (s : State) : List Field := match s.waitDays with
  | none => []
  | some d => [⟨"Paid out", "in turn, within " ++ d.repr ++ " days"⟩]

def means (s : State) (_ : Reader) : Command → Option Sentence
  | .swap side brings least =>
    if s.dispute.isNone && (side == 0 || side == 1) && 0 < brings && 0 < least &&
       safeText s.assetA.name && safeText s.assetB.name && s.assetA.name != s.assetB.name then
      let (fromA, toA) := if side == 0 then (s.assetA, s.assetB) else (s.assetB, s.assetA)
      if brings ≤ fromA.myHas then
        some ⟨.sheet, "Swap in pool",
          [⟨"Direction", fromA.name ++ " -> " ++ toA.name⟩,
           ⟨"Bring", fromA.money brings⟩,
           ⟨"Minimum received", toA.money least⟩],
          some "Swap"⟩
      else none
    else none
  | .leave shares =>
    if 0 < shares && shares ≤ s.myShares && 0 < s.totalShares && safeText s.assetA.name && safeText s.assetB.name then
      let estA := shares * s.assetA.poolHas / s.totalShares
      let estB := shares * s.assetB.poolHas / s.totalShares
      some ⟨.sheet, "Leave pool",
        [⟨"Burn shares", shares.repr ++ " of " ++ s.totalShares.repr⟩,
         ⟨"Proportional " ++ s.assetA.name, s.assetA.money estA⟩,
         ⟨"Proportional " ++ s.assetB.name, s.assetB.money estB⟩] ++ paidOut s,
        some "Leave pool"⟩
    else none
  | .collect => match s.waiting with
    | none => none
    | some w =>
      if w.ready && safeText s.assetA.name && safeText s.assetB.name then
        some ⟨.sheet, "Collect from pool",
          [⟨"What is through of", s.assetA.money w.getsA ++ " and " ++ s.assetB.money w.getsB⟩],
          some "Collect"⟩
      else none

/-- Why it can't be sent. -/
def why (s : State) (_ : Reader) : Command → String
  | .swap side brings least =>
    let from_ := if side = 0 then s.assetA else s.assetB
    if s.dispute.isSome then IN_DISPUTE
    else if !(safeText s.assetA.name && safeText s.assetB.name) then UNREADABLE
    else if s.assetA.name = s.assetB.name then "Both sides of this pool are called the same, so nobody could tell which is which"
    else if brings = 0 then NOTHING
    else if brings > from_.myHas then youHave from_.decimals from_.name from_.myHas
    else if least = 0 then "Say the least that you take for it"
    else "This pool has no such side"
  | .leave shares =>
    if s.myShares = 0 || s.totalShares = 0 then "You have no shares in it"
    else if shares = 0 then NOTHING
    else if shares > s.myShares then "You have no more than " ++ s.myShares.repr ++ " shares"
    else UNREADABLE
  | .collect => match s.waiting with
    | none => "Nothing is coming to you"
    | some w => if w.ready then UNREADABLE else "Nothing of it is through yet"
theorem why_plain (s : State) (me : Reader) (c : Command) : Plain (why s me c) := by
  cases c <;> simp only [why] <;> (repeat' split) <;>
    first | infer_instance | plain | exact Plain.then_ (Plain.then_ (by plain) (UiKit.safe_repr _)) (by simp only [safeText, safeLit])

def rules : Signed where
  State := State
  Command := Command
  means := means
  why s me c := some (why s me c)
  bytes := Command.bytes

/-- **Nobody has to guess:** beside everything that can't be sent stands why. -/
theorem explained : Explained rules.toWorld := UiKit.explained rfl why_plain

/-- **S3 — Halted on dispute:** no outbound swap can pass the Guard while finality is disputed (`leave` remains open). -/
theorem halted_on_dispute : HaltedOnDispute rules.toWorld (·.dispute) Command.isOutbound := by
  intro s me c hdisp hout
  cases c with
  | leave _ => simp [Command.isOutbound] at hout
  | collect => simp [Command.isOutbound] at hout
  | swap side brings least =>
    cases hd : s.dispute with
    | none => simp [hd] at hdisp
    | some _ => simp [rules, means, hd]

/-- What `Pool.means` guarantees whenever it accepts a command. -/
theorem means_sound {s : State} {me : Reader} {c : Command} {w : Sentence} (h : means s me c = some w) :
    match c with
    | .swap side brings least =>
      (side = 0 ∨ side = 1) ∧ s.assetA.name ≠ s.assetB.name ∧
      let fromA := if side = 0 then s.assetA else s.assetB
      let toA := if side = 0 then s.assetB else s.assetA
      w = ⟨.sheet, "Swap in pool",
        [⟨"Direction", fromA.name ++ " -> " ++ toA.name⟩,
         ⟨"Bring", fromA.money brings⟩,
         ⟨"Minimum received", toA.money least⟩],
        some "Swap"⟩
    | .leave shares =>
      0 < shares ∧ shares ≤ s.myShares ∧ 0 < s.totalShares ∧
      w = ⟨.sheet, "Leave pool",
        [⟨"Burn shares", shares.repr ++ " of " ++ s.totalShares.repr⟩,
         ⟨"Proportional " ++ s.assetA.name, s.assetA.money (shares * s.assetA.poolHas / s.totalShares)⟩,
         ⟨"Proportional " ++ s.assetB.name, s.assetB.money (shares * s.assetB.poolHas / s.totalShares)⟩] ++ paidOut s,
        some "Leave pool"⟩
    | .collect => w.title = "Collect from pool" := by
  cases c with
  | swap side brings least =>
    simp only [means] at h
    split at h
    · rename_i ok
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at ok
      have hside : side = 0 ∨ side = 1 := ok.1.1.1.1.1.2
      have hneq : s.assetA.name ≠ s.assetB.name := ok.2
      rcases hside with rfl | rfl
      · simp only [BEq.rfl, ↓reduceIte] at h; split at h
        · cases h; exact ⟨Or.inl rfl, hneq, rfl⟩
        · cases h
      · simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h; split at h
        · cases h; exact ⟨Or.inr rfl, hneq, rfl⟩
        · cases h
    · cases h
  | leave shares =>
    simp only [means] at h
    split at h
    · rename_i ok; cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      exact ⟨ok.1.1.1.1, ok.1.1.1.2, ok.1.1.2, rfl⟩
    · cases h
  | collect =>
    simp only [means] at h
    split at h
    · cases h
    · split at h
      · cases h; rfl
      · cases h

/-- **Same words, same ledger bytes:** `Pool.means` uniquely determines every swap and leave transaction. -/
theorem same_effect : rules.SameEffect := by
  intro s me c₁ c₂ w h₁ h₂ once
  suffices c₁ = c₂ by rw [this]
  have s₁ := means_sound (me := me) h₁
  have s₂ := means_sound (me := me) h₂
  cases c₁ with
  | swap side₁ brings₁ least₁ =>
    obtain ⟨hs₁, hneq, w₁⟩ := s₁
    cases c₂ with
    | swap side₂ brings₂ least₂ =>
      obtain ⟨hs₂, _, w₂⟩ := s₂
      have e := w₁.symm.trans w₂
      simp only [Sentence.mk.injEq, List.cons.injEq, Field.mk.injEq, true_and, and_true] at e
      have hbr := e.2.1; have hls := e.2.2
      have hside : side₁ = side₂ := by
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
        · rfl
        · simp only [↓reduceIte, PoolAsset.money] at hbr
          exact absurd (amount_ends hbr) hneq
        · simp only [↓reduceIte, PoolAsset.money] at hbr
          exact absurd (amount_ends hbr).symm hneq
        · rfl
      subst hside
      simp only [PoolAsset.money] at hbr hls
      rw [(amount_then hbr).1, (amount_then hls).1]
    | leave _ =>
      obtain ⟨_, _, _, w₂⟩ := s₂
      have e := w₁.symm.trans w₂
      simp only [Sentence.mk.injEq] at e
      exact absurd e.2.1 (by decide)
    | collect =>
      have t : w.title = "Collect from pool" := s₂
      rw [w₁] at t; exact absurd (show "Swap in pool" = "Collect from pool" from t) (by decide)
  | leave sh₁ =>
    obtain ⟨_, _, _, w₁⟩ := s₁
    cases c₂ with
    | swap _ _ _ =>
      obtain ⟨_, _, w₂⟩ := s₂
      have e := w₁.symm.trans w₂
      simp only [Sentence.mk.injEq] at e
      exact absurd e.2.1 (by decide)
    | leave sh₂ =>
      obtain ⟨_, _, _, w₂⟩ := s₂
      have e := w₁.symm.trans w₂
      simp only [Sentence.mk.injEq, List.cons_append, List.cons.injEq, Field.mk.injEq, true_and, and_true] at e
      have hsh : sh₁.repr ++ " " ++ ("of " ++ s.totalShares.repr) = sh₂.repr ++ " " ++ ("of " ++ s.totalShares.repr) := by
        simpa [String.append_assoc] using e.1
      rw [(UiKit.amount_then (decimals := 0) hsh).1]
    | collect =>
      have t : w.title = "Collect from pool" := s₂
      rw [w₁] at t; exact absurd (show "Leave pool" = "Collect from pool" from t) (by decide)
  | collect =>
    cases c₂ with
    | swap _ _ _ =>
      obtain ⟨_, _, w₂⟩ := s₂
      have t : w.title = "Collect from pool" := s₁
      rw [w₂] at t; exact absurd (show "Swap in pool" = "Collect from pool" from t) (by decide)
    | leave _ =>
      obtain ⟨_, _, _, w₂⟩ := s₂
      have t : w.title = "Collect from pool" := s₁
      rw [w₂] at t; exact absurd (show "Leave pool" = "Collect from pool" from t) (by decide)
    | collect => rfl

-- ---- UI Model and View (with loud dispute alert, provisional vs. final distinction, and unconditional Leave button)

structure Model where
  side : Nat := 0
  typedBrings : String := ""
  typedLeast : String := ""
  busy : Option String := none
  notice : Option String := none

inductive Happens
  | flip
  | setBrings (s : String)
  | setLeast (s : String)
  | started (what : String)
  | clearNotice

abbrev V := View Happens Command

def provisionalShares (s : State) : String := s.myFinalShares.repr ++ " shares final so far"
def settledShares (s : State) : String :=
  if s.myShares = s.myFinalShares then ALL_FINAL else provisionalShares s

def swapCard (s : State) (m : Model) : V :=
  let fromA := if m.side == 0 then s.assetA else s.assetB
  let toA := if m.side == 0 then s.assetB else s.assetA
  let b? := Pay.typed fromA.decimals m.typedBrings
  let l? := Pay.typed toA.decimals m.typedLeast;
  <Card variant="outlined">
    <CardHeader title={"Swap " ++ fromA.name ++ " for " ++ toA.name} subheader={"Available: " ++ fromA.money fromA.myHas}/>
    <CardContent>
      <Stack spacing={2}>
        <Button variant="outlined" onClick={.flip}>Switch direction</Button>
        {amountField fromA.decimals ("Bring (" ++ fromA.name ++ ")") m.typedBrings .setBrings}
        {amountField toA.decimals ("Minimum (" ++ toA.name ++ ")") m.typedLeast .setLeast}
        {match b?, l? with
          | some bv, some lv => <Button variant="contained" disabled={m.busy.isSome} sendSheet={Command.swap (if m.side == 0 then 0 else 1) bv lv} after={.started "Swapping"}>Swap</Button>
          | _, _ => <Button variant="contained" disabled>Enter swap amounts</Button>}
      </Stack>
    </CardContent>
  </Card>

def leaveButton (s : State) : V :=
  <Button variant="outlined" color="error" sendSheet={Command.leave s.myShares} after={.started "Leaving pool"}>Leave pool</Button>

/-- What I have coming from it. -/
def waitingCard (s : State) : V := match s.waiting with
  | none => .nothing
  | some w =>
    <Card variant="outlined">
      <CardContent>
        <Typography variant="overline" color="textSecondary">Coming to you</Typography>
        <Typography variant="h6">{s.assetA.money w.getsA ++ " and " ++ s.assetB.money w.getsB}</Typography>
        <Typography variant="body2" color="textSecondary">{"All of it is through by " ++ w.by_ ++ " at the latest"}</Typography>
      </CardContent>
      <CardActions><Button variant="contained" sendSheet={Command.collect} after={.started "Collecting"}>Collect</Button></CardActions>
    </Card>

def view (k : Known rules) (m : Model) : V :=
  let s := k.state;
  <Container maxWidth="sm" sx={{py: 3}}>
    <Stack spacing={2}>
      {banners s.dispute s.change}
      <Card variant="outlined">
        <CardContent>
          <Typography variant="overline" color="textSecondary">Liquidity pool</Typography>
          <Typography variant="h5">{s.assetA.money s.assetA.poolHas ++ " / " ++ s.assetB.money s.assetB.poolHas}</Typography>
          <Typography variant="body2" color="textSecondary">{"Your shares: " ++ s.myShares.repr ++ " of " ++ s.totalShares.repr}</Typography>
          <Typography variant="body2" color="textSecondary">{settledShares s}</Typography>
        </CardContent>
        <CardActions>{leaveButton s}</CardActions>
      </Card>
      {waitingCard s}
      {match m.notice with
        | some msg => <Alert severity="info" onClose={.clearNotice}>{msg}</Alert>
        | none => .nothing}
      {swapCard s m}
    </Stack>
  </Container>

def next (_ : Known rules) (m : Model) : Happens → Model
  | .flip => { m with side := if m.side == 0 then 1 else 0 }
  | .setBrings s => { m with typedBrings := s }
  | .setLeast s => { m with typedLeast := s }
  | .started what => { m with busy := some what, notice := none }
  | .clearNotice => { m with notice := none }

def answered (m : Model) (_ : Command) : Option String → Model
  | none => { m with busy := none, notice := some "Done on ledger" }
  | some why => { m with busy := none, notice := some ("Refused: " ++ why) }

def app : App rules where
  Model := Model
  Happens := Happens
  start := {}
  next := next
  answered := answered
  view := view

-- ---- Whole-history laws: Zero Leaks + TruthfulFinality (S2) + LoudDispute (S3)

/-- Whole-history law for `Pool`: zero leaks (links/fetches); finality, dispute, and the liveness of leaving hold via `truthful_finality`, `loud_dispute`, `halted_on_dispute`, and `always_can_leave`. -/
def promise : HistoryLaw rules := quiet rules

private theorem provisionalShares_ne_allFinal (s : State) : provisionalShares s ≠ ALL_FINAL := longer_not_final (by
  have : (" shares final so far").length = 20 := by decide
  simp only [provisionalShares, String.length_append]; omega)

private theorem swapCard_quiet (s : State) (m : Model) : (swapCard s m).links = [] ∧ (swapCard s m).fetches = [] := by
  unfold swapCard; dsimp only
  cases Pay.typed _ m.typedBrings <;> cases Pay.typed _ m.typedLeast <;> repeat' split
  all_goals simp [ui]

private theorem leaveButton_quiet (s : State) : (leaveButton s).links = [] ∧ (leaveButton s).fetches = [] := by
  unfold leaveButton; simp [ui]

private theorem waitingCard_quiet (s : State) : (waitingCard s).links = [] ∧ (waitingCard s).fetches = [] := by
  unfold waitingCard; split <;> simp [ui]

private theorem waitingCard_no_modal (s : State) : (waitingCard s).hasModal = false := by
  unfold waitingCard; split <;> rfl

private theorem leaveButton_no_modal (s : State) : (leaveButton s).hasModal = false := by
  rfl

theorem silent : app.Quiet := by
  intro k m
  change (view k m).links = [] ∧ (view k m).fetches = []
  have hs := swapCard_quiet k.state m
  have hb := leaveButton_quiet k.state
  have hw := waitingCard_quiet k.state
  unfold view; dsimp only
  cases m.notice <;> simp [ui, hs, hb, hw]

private theorem swapCard_no_modal (s : State) (m : Model) : (swapCard s m).hasModal = false := by
  unfold swapCard; dsimp only
  cases Pay.typed _ m.typedBrings <;> cases Pay.typed _ m.typedLeast <;> dsimp only <;> repeat' split
  all_goals rfl

/-- **S2 — Truthful finality on every reachable screen of `Pool`.** -/
theorem truthful_finality : TruthfulFinality app (·.myShares) (·.myFinalShares) provisionalShares := by
  intro tr sent k m _ hne
  rcases k with ⟨s, me⟩
  dsimp only at hne
  refine ⟨?_, provisionalShares_ne_allFinal s⟩
  have hnt : (match m.notice with | some msg => <Alert severity="info" onClose={.clearNotice}>{msg}</Alert> | none => .nothing : V).hasModal = false := by cases m.notice <;> rfl
  have hbtn : (leaveButton s).hasModal = false := leaveButton_no_modal s
  have hwt : (waitingCard s).hasModal = false := waitingCard_no_modal s
  have hsc : (swapCard s m).hasModal = false := swapCard_no_modal s m
  change (view ⟨s, me⟩ m).Says (provisionalShares s)
  unfold view; dsimp only
  simp [settledShares, hne, ui, hnt, hbtn, hwt, hsc]

/-- Whatever the banners say can be read on every screen: nothing stands before it. -/
theorem banners_seen {k : Known rules} {m : Model} {t : String} (said : (banners k.state.dispute k.state.change : V).Says t) : (view k m).Says t := by
  rcases k with ⟨s, me⟩
  have hnt : (match m.notice with | some msg => <Alert severity="info" onClose={.clearNotice}>{msg}</Alert> | none => .nothing : V).hasModal = false := by cases m.notice <;> rfl
  have hbtn : (leaveButton s).hasModal = false := leaveButton_no_modal s
  have hwt : (waitingCard s).hasModal = false := waitingCard_no_modal s
  have hsc : (swapCard s m).hasModal = false := swapCard_no_modal s m
  unfold view; dsimp only
  simp [ui, said, hnt, hbtn, hwt, hsc]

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

/-- **The Pool app keeps its whole-history law.** -/
theorem keeps : app.KeepsHistory promise := silent.keeps

/-- **Liveness / Leaving is unconditional (`always_can_leave`):** from ANY reachable UI state where the user holds
    shares (`0 < myShares`, `0 < totalShares`, safe asset names) — EVEN under an equivocation dispute or a
    pending UI action — the `Leave pool` button is enabled and passes the Guard (`Ui.App.CanSend`). -/
theorem always_can_leave :
    app.CanSend
      (fun k _ => 0 < k.state.myShares ∧ 0 < k.state.totalShares ∧ safeText k.state.assetA.name = true ∧ safeText k.state.assetB.name = true)
      (fun c => match c with | .leave n => 0 < n | .swap _ _ _ => False | .collect => False) := by
  intro tr sent k m _ ⟨hsh, htot, hsA, hsB⟩
  rcases k with ⟨s, me⟩
  dsimp only at hsh htot hsA hsB
  let estA := s.myShares * s.assetA.poolHas / s.totalShares
  let estB := s.myShares * s.assetB.poolHas / s.totalShares
  let w : Sentence := ⟨.sheet, "Leave pool",
    [⟨"Burn shares", s.myShares.repr ++ " of " ++ s.totalShares.repr⟩,
     ⟨"Proportional " ++ s.assetA.name, s.assetA.money estA⟩,
     ⟨"Proportional " ++ s.assetB.name, s.assetB.money estB⟩] ++ paidOut s,
    some "Leave pool"⟩
  refine ⟨["Leave pool"], .sheet, .leave s.myShares, some (.started "Leaving pool"), w, .sheet w.sheet, ?_, ?_, ?_, hsh⟩
  · have hnt : (match m.notice with | some msg => <Alert severity="info" onClose={.clearNotice}>{msg}</Alert> | none => .nothing : V).hasModal = false := by cases m.notice <;> rfl
    have hsc : (swapCard s m).hasModal = false := swapCard_no_modal s m
    have hwt : (waitingCard s).hasModal = false := waitingCard_no_modal s
    change (view ⟨s, me⟩ m).Did ["Leave pool"] (.send .sheet (.leave s.myShares) (some (.started "Leaving pool")))
    unfold view leaveButton; dsimp only
    simp [ui, hnt, hwt, hsc]
  · simp [rules, means, hsh, htot, hsA, hsB, w, estA, estB]
  · cases h : s.waitDays <;> simp [Sentence.unread, w, paidOut, h]

end Pool

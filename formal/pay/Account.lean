import Pay
import Finality
open Ui ChronologLedger Finality

/-!
# Somebody's money, what they set aside of it, and paying others (Spec 19 §4)

Four commands, each just what `@chronolog-ledger/kit` makes: pay somebody, offer some for a price (`sale`), let somebody take some (`purse`), and take either back
(`takeAside`). What is set aside lies in an account of its own, under terms that its first words say (`crates/contracts/terms`).

A payment up to `everyday` goes out with a press on the button that says it. All else stands on a sheet of the Guard's first, wherever an app has it.
-/

namespace Account
open Pay (Person Currency amount)

/-- What somebody set aside: up for a price, or for somebody to take. -/
inductive Use
  | offer (least : Nat)
  | allowance (who : String)
/-- An account of something set aside of theirs that they can have back whenever they like. -/
structure Aside where
  /-- `account`, as a text. -/
  id : String
  account : ByteArray
  much : Nat
  use : Use
  /-- The day on which it ends. -/
  until_ : String

structure State where
  me : Person
  others : List Person
  currency : Currency
  /-- What offers are priced in. -/
  quoteCurrency : Currency
  /-- Payments up to this need no sheet. -/
  everyday : Nat
  asides : List Aside
  /-- Certified equivocation dispute from `LedgerSession.dispute()`, if any (Spec 18 S3). -/
  dispute : Option String := none
  /-- What is said of a change of the ledger's rules that is decided and waits, or that came too soon (Spec 12 §4). -/
  change : Option String := none
  /-- The program of accounts for something set aside. -/
  termsProgram : ByteArray
  /-- What it needs for what it is asked, beside as much as that has bytes (`workOf` on the device). -/
  work : Nat

inductive Command
  | pay (to : ByteArray) (much : Nat)
  | offer (give least days : Nat)
  | allow (to : ByteArray) (much days : Nat)
  | takeBack (id : String)

/-- Everyone but the one whose it is, as the payment app has them. -/
def State.payers (s : State) : Pay.State := ⟨s.me, s.others, s.currency, s.dispute, s.change⟩
def State.byKey (s : State) (k : ByteArray) : Option Person := s.others.find? (·.key == k)
def State.byId (s : State) (id : String) : Option Aside := s.asides.find? (·.id = id)

-- ---- What it is on the ledger

def DAY_MS : Nat := 86400000
def written (v : CborVal) : Option ByteArray := (encodeLedgerCbor v).toOption
/-- The first words of an account for something set aside (`Terms` of `@chronolog-ledger/kit`): it is theirs, `much` of this money, anybody's for so much of the
    other money, or `taker`'s alone, for so many days. -/
def termsOf (s : State) (much : Nat) (taker : Option PrincipalId) (price : Option Nat) (days : Nat) : CborVal := fields [
  ("owner", .bytes s.me.key), ("of", .bytes s.currency.asset), ("amount", amountBytes much), ("reference", .null),
  ("takers", match taker with | some t => .array [.bytes t] | none => .null), ("to", .null),
  ("price", match price with | some least => fields [("of", .bytes s.quoteCurrency.asset), ("least", amountBytes least), ("per", .null), ("as", .null)] | none => .null),
  ("period", .null), ("fromMs", .uint 0), ("until", fields [("kind", .text "for"), ("ms", .uint (days * DAY_MS))]), ("bound", .bool false)]
/-- What the account of something set aside is asked, or the beginning of it. -/
def asideAsk (s : State) (at_ : PrincipalId) (first : Option Begins) (pays : List Pays) (input : Option ByteArray) : Ask :=
  { at_, first, program := s.termsProgram, input, fuel := s.work + (first.map (·.input.size)).getD 0 + (input.map (·.size)).getD 0, pays }
/-- One entry of `me`'s. -/
def entry (s : State) (once : Digest32) (sources : List Source) (gives : List Give) (asks : List Ask) : Deal :=
  { logId := s.currency.logId, domainId := s.currency.domainId, validUntilMs := (untilMinute once).map (· * 60000), once := ⟨s.me.key, once⟩, signers := [s.me.key],
    sources, gives, asks }
/-- So much of theirs, to somebody or something. -/
def fromMine (s : State) (once : Digest32) (much : U256) (to : PrincipalId) (asks : List Ask) : Deal :=
  entry s once [.account (s.me.key, s.currency.asset)] [⟨.account to, 0, false, much⟩] asks
/-- Set aside: an account begins with these words, named by what was signed, and all of it goes in. -/
def setAside (s : State) (once : Digest32) (much : U256) (terms : CborVal) : Option Deal := (written terms).map fun input =>
  let at_ := accountId s.termsProgram once input
  fromMine s once much at_ [asideAsk s at_ (some ⟨once, input⟩) [] none]
/-- All that lies in such an account, back to them, on their own word (`TermsAsk`). -/
def backIn (s : State) (a : Aside) : CborVal := fields [("kind", .text "take"),
  ("parts", .array [fields [("to", .bytes s.me.key), ("amount", amountBytes a.much)]]), ("taker", .bytes s.me.key)]

def Command.deal (s : State) (once : Digest32) : Command → Option Deal
  | .pay to much => if h : much < 2^256 then some (fromMine s once ⟨much, h⟩ to []) else none
  | .offer give least days => if h : give < 2^256 ∧ least < 2^256 then setAside s once ⟨give, h.1⟩ (termsOf s give none (some least) days) else none
  | .allow to much days => if h : much < 2^256 then setAside s once ⟨much, h⟩ (termsOf s much (some to) none days) else none
  | .takeBack id => (s.byId id).bind fun a => (written (backIn s a)).map fun input =>
      entry s once [.account (a.account, s.currency.asset)] [] [asideAsk s a.account none [⟨s.currency.asset, s.me.key⟩] (some input)]

def Command.bytes (s : State) (c : Command) (once : Digest32) : Option ByteArray := (c.deal s once).bind fun b => (encodeLedgerCbor (encodeDeal b)).toOption

-- ---- What the owner says of it

def money (n : Nat) (c : Currency) : String := amount n ++ " " ++ c.name
def Aside.shown (s : State) (a : Aside) : String := money a.much s.currency ++ (match a.use with
  | .offer least => ", offered for " ++ money least s.quoteCurrency
  | .allowance who => ", for " ++ who) ++ ", until " ++ a.until_
/-- Whether nothing else that is set aside reads the same. -/
def State.plain (s : State) (a : Aside) : Bool := s.asides.all fun b => decide (b.shown s = a.shown s → b.id = a.id)

def Command.isOutbound : Command → Bool
  | .pay _ _ | .offer _ _ _ | .allow _ _ _ => true
  | .takeBack _ => false

def means (s : State) (_ : String) : Command → Option Sentence
  | .pay to much => if s.dispute.isSome then none else (s.byKey to).bind fun p =>
      if much > 0 && much ≤ s.me.has && s.payers.only p then
        some (if much ≤ s.everyday then ⟨.action, Pay.labelOf s.payers p much, [], none, "en"⟩ else ⟨.sheet, Pay.labelOf s.payers p much, [], some "Pay", "en"⟩)
      else none
  | .offer give least days =>
      if s.dispute.isNone && give > 0 && give ≤ s.me.has && least > 0 && days > 0 then
        some ⟨.sheet, "Offer money", [⟨"Set aside", money give s.currency⟩, ⟨"For at least", money least s.quoteCurrency⟩, ⟨"Days", days.repr⟩], some "Offer it", "en"⟩
      else none
  | .allow to much days => if s.dispute.isSome then none else (s.byKey to).bind fun p =>
      if much > 0 && much ≤ s.me.has && days > 0 && s.payers.only p then
        some ⟨.sheet, "Let somebody take money", [⟨"Who", p.shown⟩, ⟨"Up to", money much s.currency⟩, ⟨"Days", days.repr⟩], some "Allow it", "en"⟩
      else none
  | .takeBack id => (s.byId id).map fun a =>
      if s.plain a then ⟨.action, "Take back " ++ a.shown s, [], none, "en"⟩ else ⟨.sheet, "Take back money", [⟨"What", a.shown s⟩, ⟨"Its number", a.id⟩], some "Take it back", "en"⟩

def rules : Signed where
  State := State
  Command := Command
  means := means
  bytes := Command.bytes

/-- **S3 — Halted on dispute:** no outbound payment, offer, or allowance passes the Guard during a dispute, while `takeBack` stays open. -/
theorem halted_on_dispute : HaltedOnDispute rules.toWorld (·.dispute) Command.isOutbound := by
  intro s me c hd hout
  cases c with
  | takeBack _ => simp [Command.isOutbound] at hout
  | pay _ _ => simp [rules, means, hd]
  | offer _ _ _ => cases h : s.dispute with | none => simp [h] at hd | some _ => simp [rules, means, h]
  | allow _ _ _ => simp [rules, means, hd]

/-- What is said of a command holds: there is such a person or thing, and enough money. -/
theorem means_sound {s : State} {me : String} {c : Command} {w : Sentence} (h : means s me c = some w) :
    match c with
    | .pay to much => ∃ p ∈ s.others, p.key = to ∧ 0 < much ∧ much ≤ s.me.has ∧ (∀ q ∈ s.others, q.shown = p.shown → q.key = p.key) ∧
        w.title = Pay.labelOf s.payers p much ∧ (much ≤ s.everyday ∨ w.kind = .sheet)
    | .offer give least days => 0 < give ∧ give ≤ s.me.has ∧ 0 < least ∧
        w = ⟨.sheet, "Offer money", [⟨"Set aside", money give s.currency⟩, ⟨"For at least", money least s.quoteCurrency⟩, ⟨"Days", days.repr⟩], some "Offer it", "en"⟩
    | .allow to much days => ∃ p ∈ s.others, p.key = to ∧ 0 < much ∧ much ≤ s.me.has ∧ (∀ q ∈ s.others, q.shown = p.shown → q.key = p.key) ∧
        w = ⟨.sheet, "Let somebody take money", [⟨"Who", p.shown⟩, ⟨"Up to", money much s.currency⟩, ⟨"Days", days.repr⟩], some "Allow it", "en"⟩
    | .takeBack id => ∃ a ∈ s.asides, a.id = id ∧
        w = if s.plain a then ⟨.action, "Take back " ++ a.shown s, [], none, "en"⟩ else ⟨.sheet, "Take back money", [⟨"What", a.shown s⟩, ⟨"Its number", a.id⟩], some "Take it back", "en"⟩ := by
  cases c with
  | pay to much =>
    simp only [means] at h
    split at h
    · cases h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨p, found, h⟩ := h
      split at h
      · rename_i ok; cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        refine ⟨p, List.mem_of_find?_eq_some found, by simpa using List.find?_some found, ok.1.1, ok.1.2, fun q hq e => of_decide_eq_true (List.all_eq_true.mp ok.2 q hq) e, ?_⟩
        split <;> simp [*]
      · cases h
  | offer give least days =>
    simp only [means] at h
    split at h
    · rename_i ok; cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      exact ⟨ok.1.1.1.2, ok.1.1.2, ok.1.2, rfl⟩
    · cases h
  | allow to much days =>
    simp only [means] at h
    split at h
    · cases h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨p, found, h⟩ := h
      split at h
      · rename_i ok; cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        exact ⟨p, List.mem_of_find?_eq_some found, by simpa using List.find?_some found, ok.1.1.1, ok.1.1.2, fun q hq e => of_decide_eq_true (List.all_eq_true.mp ok.2 q hq) e, rfl⟩
      · cases h
  | takeBack id =>
    simp only [means, Option.map_eq_some_iff] at h
    obtain ⟨a, found, h⟩ := h
    exact ⟨a, List.mem_of_find?_eq_some found, by simpa using List.find?_some found, h.symm⟩

private theorem same_money {a b : Nat} {c : Currency} (h : money a c = money b c) : a = b := (Pay.amount_then h).1

/-- **Same words, same bytes**, for all four, and for any two of them. -/
theorem same_effect : rules.SameEffect := by
  intro s me c d w hc hd once
  suffices c = d by rw [this]
  have hc := means_sound (me := me) hc
  have hd := means_sound (me := me) hd
  cases c with
  | pay to much =>
    obtain ⟨p, _, kp, _, _, only, title, _⟩ := hc
    cases d with
    | pay to' much' =>
      obtain ⟨q, hq, kq, _, _, _, title', _⟩ := hd
      have ⟨e, rest⟩ := Pay.amount_then (Pay.after (title.symm.trans title'))
      rw [e, ← kp, ← kq, only q hq (Pay.after (Pay.after rest)).symm]
    | offer => obtain ⟨_, _, _, rfl⟩ := hd; exact absurd (congrArg (·.toList.head?) title) (by simp [Pay.labelOf])
    | allow => obtain ⟨_, _, _, _, _, _, rfl⟩ := hd; exact absurd (congrArg (·.toList.head?) title) (by simp [Pay.labelOf])
    | takeBack => obtain ⟨_, _, _, rfl⟩ := hd; split at title <;> exact absurd (congrArg (·.toList.head?) title) (by simp [Pay.labelOf])
  | offer g l n =>
    obtain ⟨_, _, _, rfl⟩ := hc
    cases d with
    | pay => obtain ⟨_, _, _, _, _, _, title, _⟩ := hd; exact absurd (congrArg (·.toList.head?) title) (by simp [Pay.labelOf])
    | offer g' l' n' =>
      obtain ⟨_, _, _, e⟩ := hd
      simp only [Sentence.mk.injEq, List.cons.injEq, Field.mk.injEq, true_and, and_true] at e
      rw [same_money e.1, same_money e.2.1, Nat.repr_injective e.2.2]
    | allow => obtain ⟨_, _, _, _, _, _, e⟩ := hd; simp at e
    | takeBack => obtain ⟨_, _, _, e⟩ := hd; split at e <;> simp at e
  | allow to much n =>
    obtain ⟨p, _, kp, _, _, only, rfl⟩ := hc
    cases d with
    | pay => obtain ⟨_, _, _, _, _, _, title, _⟩ := hd; exact absurd (congrArg (·.toList.head?) title) (by simp [Pay.labelOf])
    | offer => obtain ⟨_, _, _, e⟩ := hd; simp at e
    | allow to' much' n' =>
      obtain ⟨q, hq, kq, _, _, _, e⟩ := hd
      simp only [Sentence.mk.injEq, List.cons.injEq, Field.mk.injEq, true_and, and_true] at e
      rw [same_money e.2.1, Nat.repr_injective e.2.2, ← kp, ← kq, only q hq e.1.symm]
    | takeBack => obtain ⟨_, _, _, e⟩ := hd; split at e <;> simp at e
  | takeBack id =>
    obtain ⟨a, _, ka, wa⟩ := hc
    cases d with
    | pay => obtain ⟨_, _, _, _, _, _, title, _⟩ := hd; subst wa; split at title <;> exact absurd (congrArg (·.toList.head?) title) (by simp [Pay.labelOf])
    | offer => obtain ⟨_, _, _, e⟩ := hd; subst wa; split at e <;> simp at e
    | allow => obtain ⟨_, _, _, _, _, _, e⟩ := hd; subst wa; split at e <;> simp at e
    | takeBack id' =>
      obtain ⟨b, hb, kb, wb⟩ := hd
      rw [← ka, ← kb]
      rw [wa] at wb
      split at wb <;> split at wb <;> simp only [Sentence.mk.injEq, List.cons.injEq, Field.mk.injEq, reduceCtorEq, false_and, true_and, and_true] at wb
      · rename_i plain _
        rw [of_decide_eq_true (List.all_eq_true.mp plain b hb) (Pay.after wb).symm]
      · rw [wb.2]

/-- **Only a payment gives money away.** Whatever else is signed here puts money of theirs into an account that begins right there with words that say it is theirs,
    or asks such an account to let go: to nobody but them. -/
theorem stays_mine {s : State} {c : Command} {once : Digest32} {b : Deal} (h : c.deal s once = some b) :
    b.signers = [s.me.key] ∧ (∀ a ∈ b.asks, ∀ p ∈ a.pays, p.to_ = s.me.key) ∧ ∀ g ∈ b.gives, b.sources[g.from_]? = some (.account (s.me.key, s.currency.asset)) ∧
      ((∃ to, c = .pay to g.amount.val ∧ g.to_ = .account to ∧ b.asks = []) ∨
       ∃ a ∈ b.asks, g.to_ = .account a.at_ ∧ a.program = s.termsProgram ∧ ∃ first, a.first = some first ∧ a.at_ = accountId s.termsProgram first.salt first.input ∧
         ∃ taker price days, written (termsOf s g.amount.val taker price days) = some first.input) := by
  have aside (much : U256) (taker : Option PrincipalId) (price : Option Nat) (days : Nat) {b : Deal} (h : setAside s once much (termsOf s much.val taker price days) = some b) :
      b.signers = [s.me.key] ∧ (∀ a ∈ b.asks, ∀ p ∈ a.pays, p.to_ = s.me.key) ∧ ∀ g ∈ b.gives, b.sources[g.from_]? = some (.account (s.me.key, s.currency.asset)) ∧
        ∃ a ∈ b.asks, g.to_ = .account a.at_ ∧ a.program = s.termsProgram ∧ ∃ first, a.first = some first ∧ a.at_ = accountId s.termsProgram first.salt first.input ∧
          ∃ taker price days, written (termsOf s g.amount.val taker price days) = some first.input := by
    simp only [setAside, Option.map_eq_some_iff] at h
    obtain ⟨input, is, rfl⟩ := h
    refine ⟨rfl, by simp [fromMine, entry, asideAsk], fun g hg => ?_⟩
    simp only [fromMine, entry, List.mem_singleton] at hg ⊢
    subst hg
    exact ⟨rfl, _, rfl, rfl, rfl, _, rfl, rfl, taker, price, days, is⟩
  cases c with
  | pay to much =>
    simp only [Command.deal] at h
    split at h <;> cases h
    refine ⟨rfl, by simp [fromMine, entry], fun g hg => ?_⟩
    simp only [fromMine, entry, List.mem_singleton] at hg
    subst hg
    exact ⟨rfl, .inl ⟨to, rfl, rfl, rfl⟩⟩
  | offer give least days =>
    simp only [Command.deal] at h
    split at h
    · obtain ⟨signed, pays, gives⟩ := aside _ _ _ _ h
      exact ⟨signed, pays, fun g hg => ⟨(gives g hg).1, .inr (gives g hg).2⟩⟩
    · cases h
  | allow to much days =>
    simp only [Command.deal] at h
    split at h
    · obtain ⟨signed, pays, gives⟩ := aside _ _ _ _ h
      exact ⟨signed, pays, fun g hg => ⟨(gives g hg).1, .inr (gives g hg).2⟩⟩
    · cases h
  | takeBack id =>
    simp only [Command.deal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, _, input, _, rfl⟩ := h
    exact ⟨rfl, by simp [entry, asideAsk], by simp [entry]⟩

-- ---- What somebody has before them

inductive Tab | send | aside deriving DecidableEq
def Tab.key : Tab → String | .send => "send" | .aside => "aside"
def Tab.of (k : String) : Tab := if k = "aside" then .aside else .send
/-- What to set money aside for. -/
inductive Why | offer | allowance deriving DecidableEq
def Why.key : Why → String | .offer => "offer" | .allowance => "allowance"
def Why.of (k : String) : Why := if k = "allowance" then .allowance else .offer

inductive Became | done | refused (why : String)
structure Model where
  tab : Tab := .send
  why : Why := .offer
  /-- Whom, by `Person.id`. -/
  to : String := ""
  much : String := ""
  price : String := ""
  days : String := "7"
  busy : Bool := false
  last : Option Became := none
inductive Happens
  | tab (t : Tab)
  | why (w : Why)
  | pick (id : String)
  | much (s : String)
  | price (s : String)
  | days (s : String)
  | started
  | clear

/-- A whole number that somebody typed. 46 is the point. -/
def count (s : String) : Option Nat := if s.toByteArray.data.toList.contains 46 then none else (Pay.typed s).map (· / 100)
def State.pick (s : State) (id : String) : Option Person := s.others.find? (·.id = id)

abbrev V := View Happens Command
/-- What the typed amounts and the chosen person come to. -/
def Model.payment (s : State) (m : Model) : Option Command := (s.pick m.to).bind fun p => (Pay.typed m.much).map (.pay p.key)
def Model.aside (s : State) (m : Model) : Option Command := (Pay.typed m.much).bind fun n => (count m.days).bind fun d => match m.why with
  | .offer => (Pay.typed m.price).map (.offer n · d)
  | .allowance => (s.pick m.to).map (.allow ·.key n d)

def people (s : State) (m : Model) (label : String) : V :=
  <Select fullWidth label={label} value={m.to} onChange={.pick}>{.each s.others (·.id) fun p => <MenuItem value={p.id}>{p.shown}</MenuItem>}</Select>
def sendTab (s : State) (m : Model) : V :=
  <Stack spacing={2} sx={{alignItems: "flex-start"}}>
    {people s m "To"}
    <TextField fullWidth label={"Amount in " ++ s.currency.name} value={m.much} onChange={.much}/>
    {match m.payment s with
      | some c => <Button variant="contained" disabled={m.busy} send={c} after={.started}>Pay</Button>
      | none => <Button variant="contained" disabled>Say whom and how much</Button>}
  </Stack>
def asideTab (s : State) (m : Model) : V :=
  <Stack spacing={2} sx={{alignItems: "flex-start"}}>
    <ToggleButtonGroup exclusive size="small" aria-label="What for" value={m.why.key} onChange={fun k => .why (.of k)}><ToggleButton value="offer">To sell</ToggleButton><ToggleButton value="allowance">For somebody to take</ToggleButton></ToggleButtonGroup>
    <TextField fullWidth label={"Amount in " ++ s.currency.name} value={m.much} onChange={.much}/>
    {match m.why with
      | .offer => <TextField fullWidth label={"Price in " ++ s.quoteCurrency.name} value={m.price} onChange={.price}/>
      | .allowance => people s m "Who"}
    <TextField label="Days" value={m.days} onChange={.days}/>
    {match m.aside s with
      | some c => <Button variant="contained" disabled={m.busy} sendSheet={c} after={.started}>Set aside</Button>
      | none => <Button variant="contained" disabled>Say how much and for what</Button>}
    {.each s.asides (·.id) fun a => <Button variant="outlined" disabled={m.busy} send={Command.takeBack a.id} after={.started}>{"Take back " ++ a.shown s}</Button>}
  </Stack>

def view (k : Known rules) (m : Model) : V :=
  <Container maxWidth="sm" sx={{py: 3}}>
    <Stack spacing={2}>
      {banners k.state.dispute k.state.change}
      <Card variant="outlined"><CardContent>
        <Typography color="textSecondary">Money of {k.state.me.name}</Typography>
        <Typography variant="h4">{money k.state.me.has k.state.currency}</Typography>
        <Typography color="textSecondary">{Pay.settled k.state.payers}</Typography>
      </CardContent></Card>
      {match m.last with
        | some .done => <Alert severity="success" onClose={.clear}>Done</Alert>
        | some (.refused why) => <Alert severity="error" onClose={.clear}><AlertTitle>Not done</AlertTitle>{why}</Alert>
        | none => .nothing}
      <Tabs aria-label="What to do" value={m.tab.key} onChange={fun t => .tab (.of t)}><Tab value="send" label="Pay"/><Tab value="aside" label="Set aside"/></Tabs>
      {match m.tab with
        | .send => sendTab k.state m
        | .aside => asideTab k.state m}
    </Stack>
  </Container>

def next (_ : Known rules) (m : Model) : Happens → Model
  | .tab t => { m with tab := t }
  | .why w => { m with why := w }
  | .pick id => { m with to := id }
  | .much s => { m with much := s }
  | .price s => { m with price := s }
  | .days s => { m with days := s }
  | .started => { m with busy := true, last := none }
  | .clear => { m with last := none }
/-- What was typed is gone once it is done, and there still if it was refused. -/
def answered (m : Model) (_ : Command) : Option String → Model
  | none => { m with busy := false, last := some .done, much := "", price := "" }
  | some why => { m with busy := false, last := some (.refused why) }

def app : App rules where
  Model := Model
  Happens := Happens
  start := {}
  next := next
  answered := answered
  view := view

/-- Whole-history law: nothing on the screen fetches or leads anywhere; finality and dispute laws hold via `truthful_finality`, `loud_dispute`, `halted_on_dispute`. -/
def promise : HistoryLaw rules := quiet rules

theorem silent : app.Quiet := by
  intro k m
  change (view k m).links = [] ∧ (view k m).fetches = []
  have send : (sendTab k.state m).links = [] ∧ (sendTab k.state m).fetches = [] := by
    unfold sendTab people; cases m.payment k.state <;> simp [ui]
  have aside : (asideTab k.state m).links = [] ∧ (asideTab k.state m).fetches = [] := by
    unfold asideTab people; cases m.why <;> cases m.aside k.state <;> simp [ui, View.each]
  unfold view
  rcases m.last with _ | (_ | _) <;> cases m.tab <;> simp [ui, send, aside]

private theorem tab_no_modal (s : State) (m : Model) :
    (match m.tab with | .send => sendTab s m | .aside => asideTab s m).hasModal = false := by
  have hp : ∀ lbl, (people s m lbl).hasModal = false := fun lbl => by
    unfold people
    simp [View.hasModal]
  cases m.tab with
  | send => unfold sendTab; cases m.payment s <;> simp [View.hasModal, hp]
  | aside =>
    unfold asideTab
    have ha : (View.each s.asides (·.id) fun a => (<Button variant="outlined" disabled={m.busy} send={Command.takeBack a.id} after={.started}>{"Take back " ++ a.shown s}</Button> : V)).hasModal = false := by
      induction s.asides with | nil => rfl | cons x xs ih => simpa [View.each, View.all, View.hasModal] using ih
    cases m.why <;> cases m.aside s <;> simp [View.hasModal, hp, ha]

private theorem last_no_modal (l : Option Became) :
    (match l with
      | some .done => <Alert severity="success" onClose={.clear}>Done</Alert>
      | some (.refused why) => <Alert severity="error" onClose={.clear}><AlertTitle>Not done</AlertTitle>{why}</Alert>
      | none => .nothing : V).hasModal = false := by
  rcases l with _ | (_ | _) <;> rfl

/-- **S2 — Truthful finality on every reachable screen of `Account`.** -/
theorem truthful_finality : TruthfulFinality app (·.me.has) (·.me.final) (fun s => Pay.provisionalText s.payers) := by
  intro tr sent k m _ hne
  dsimp only at hne
  refine ⟨?_, Pay.provisionalText_ne_allFinal k.state.payers⟩
  simp only [app]; unfold view
  simp [Pay.settled, State.payers, hne, ui]
  exact Or.inr ⟨Or.inl ⟨last_no_modal m.last, tab_no_modal k.state m⟩, Or.inl (banners_hasModal _ _)⟩

/-- Whatever the banners say can be read on every screen: nothing stands before it. -/
theorem banners_seen {k : Known rules} {m : Model} {t : String} (said : (banners k.state.dispute k.state.change : V).Says t) : (view k m).Says t := by
  unfold view; simp [ui, said]; exact Or.inl ⟨last_no_modal m.last, tab_no_modal k.state m⟩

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

theorem keeps : app.KeepsHistory promise := silent.keeps

/-- info: 'Account.same_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms same_effect
/-- info: 'Account.stays_mine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stays_mine
/-- info: 'Account.halted_on_dispute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms halted_on_dispute
/-- info: 'Account.truthful_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms truthful_finality
/-- info: 'Account.loud_dispute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loud_dispute
/-- info: 'Account.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms keeps

end Account

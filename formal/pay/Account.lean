import Pay
import Finality
open Ui ChronologLedger Finality
open UiKit (Plain Explained youHave NOTHING A_DAY GONE amountField)

/-!
# Somebody's money, what they set aside of it, and paying others (Spec 19 §4)

Four commands, each just what `@chronolog-ledger/kit` makes: pay somebody, offer some for a price (`sale`), let somebody take some (`right`), and take either back.
What somebody has lies in their account (`Person.lean`), and every command is their word to it. What is offered lies in an account of its own, under terms that its
first words say (`crates/contracts/terms`). What somebody may take stays where it is: they have a right in the account.

A payment up to `everyday` goes out with a press on the button that says it. All else stands on a sheet of the Guard's first, wherever an app has it.
-/

namespace Account
open Pay (Person Currency)

/-- What somebody set aside: up for a price, or for somebody to take. -/
inductive Use
  | offer (least : Nat)
  | allowance (who : String)
/-- Something of theirs that others may have, and that they can end whenever they like. -/
structure Aside where
  /-- `account`, as a text. -/
  id : String
  /-- Of an offer: the account that it lies in. Of an allowance: the right's id. -/
  account : ByteArray
  /-- What is left of it. -/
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
  own : _root_.Person.Own
  /-- The days since 1970 that are over. -/
  today : Nat

inductive Command
  | pay (to : ByteArray) (much : Nat)
  | offer (give least days : Nat)
  | allow (to : ByteArray) (much days : Nat)
  | takeBack (id : String)

/-- Everyone but the one whose it is, as the payment app has them. -/
def State.payers (s : State) : Pay.State := ⟨s.me, s.others, s.currency, s.own, s.dispute, s.change⟩
def State.byKey (s : State) (k : ByteArray) : Option Person := s.others.find? (·.key == k)
def State.byId (s : State) (id : String) : Option Aside := s.asides.find? (·.id = id)

-- ---- What it is on the ledger

def DAY_MS : Nat := 86400000
def written (v : CborVal) : Option ByteArray := (encodeLedgerCbor v).toOption
/-- The first words of an account for something offered (`Terms` of `@chronolog-ledger/kit`): it is `mine`, `much` of this money, anybody's for so much of the
    other money, for so many days. -/
def termsOf (s : State) (mine : PrincipalId) (much price days : Nat) : CborVal := fields [
  ("owner", .bytes mine), ("of", .bytes s.currency.asset), ("amount", amountBytes much), ("reference", .null), ("takers", .null), ("to", .null),
  ("price", fields [("of", .bytes s.quoteCurrency.asset), ("least", amountBytes price), ("per", .null), ("as", .null)]),
  ("period", .null), ("fromMs", .uint 0), ("until", fields [("kind", .text "for"), ("ms", .uint (days * DAY_MS))]), ("bound", .bool false)]
/-- A right in their account: `holder` may take so much of this money in all, and pay with it, until so many days are over. -/
def rightOf (s : State) (id : ByteArray) (holder : PrincipalId) (much days : Nat) : CborVal := fields [("id", .bytes id), ("terms", fields [
  ("of", .bytes s.currency.asset), ("holder", .bytes holder), ("to", .null), ("mints", .bool false), ("total", amountBytes much), ("once", .null), ("period", .null),
  ("fromMs", .uint 0), ("untilMs", .uint ((s.today + days) * DAY_MS)), ("depth", .uint 0), ("buys", .bool true), ("holds", .null)])]
/-- What the account of something offered is asked, or the beginning of it. -/
def asideAsk (s : State) (at_ : PrincipalId) (first : Option Begins) (pays : List Pays) (input : Option ByteArray) : Ask :=
  { at_, first, program := s.termsProgram, input, fuel := s.work + (first.map (·.input.size)).getD 0 + (input.map (·.size)).getD 0, pays }

abbrev told (s : State) (w : _root_.Person.Act) (pays : List Pays) (maxGives : Option (List GivesCap) := some []) := _root_.Person.told s.own s.me.key w pays maxGives
def entry (s : State) (once : Digest32) (mine : PrincipalId) (sources : List Source) (asks : List Ask) : Deal := s.payers.at_.entry once mine sources asks

def Command.deal (s : State) (once : Digest32) : Command → Option Deal
  | .pay to much => if h : much < 2^256 then Pay.Payment.deal s.payers.at_ to ⟨much, h⟩ once else none
  | .offer give least days => if give < 2^256 ∧ least < 2^256 then (_root_.Person.mine s.own s.me.key).bind fun (mine, _) =>
      (written (termsOf s mine give least days)).bind fun terms =>
        let lot := accountId s.termsProgram once terms
        (told s { gives := [⟨0, give, .account lot, false⟩] } [⟨s.currency.asset, lot⟩] (_root_.Person.capOf s.currency.asset give)).map fun (mine, own) =>
          entry s once mine [.account (mine, s.currency.asset)] [asideAsk s lot (some ⟨once, terms⟩) [] none, own]
    else none
  | .allow to much days => if much < 2^256 then (_root_.Person.at_ s.own.program to).bind fun holder =>
      (told s { rights := [rightOf s once holder much days] } []).map fun (mine, own) => entry s once mine [] [own]
    else none
  | .takeBack id => (s.byId id).bind fun a => match a.use with
    | .allowance _ => (told s { ends := [a.account] } []).map fun (mine, own) => entry s once mine [] [own]
    -- On their account's word, all that lies in it goes back to that (`TermsAsk`)
    | .offer _ => (told s {} []).bind fun (mine, own) => (written (fields [("kind", .text "take"),
          ("parts", .array [fields [("to", .bytes mine), ("amount", amountBytes a.much)]]), ("taker", .bytes mine)])).map fun input =>
        entry s once mine [.account (a.account, s.currency.asset)] [own, asideAsk s a.account none [⟨s.currency.asset, mine⟩] (some input)]

def Command.bytes (s : State) (c : Command) (once : Digest32) : Option ByteArray := (c.deal s once).bind fun b => (encodeLedgerCbor (encodeDeal b)).toOption

-- ---- What the owner says of it

def money (n : Nat) (c : Currency) : String := c.money n
def Aside.shown (s : State) (a : Aside) : String := money a.much s.currency ++ (match a.use with
  | .offer least => ", offered for " ++ money least s.quoteCurrency
  | .allowance who => ", for " ++ who) ++ ", until " ++ a.until_
/-- Whether nothing else that is set aside reads the same. -/
def State.plain (s : State) (a : Aside) : Bool := s.asides.all fun b => decide (b.shown s = a.shown s → b.id = a.id)

def Command.isOutbound : Command → Bool
  | .pay _ _ | .offer _ _ _ | .allow _ _ _ => true
  | .takeBack _ => false

def means (s : State) (_ : Reader) : Command → Option Sentence
  | .pay to much => if s.dispute.isSome then none else (s.byKey to).bind fun p =>
      if much > 0 && much ≤ s.me.has && s.payers.only p then
        some (if much ≤ s.everyday then ⟨.action, Pay.labelOf s.payers p much, [], none⟩ else ⟨.sheet, Pay.labelOf s.payers p much, [], some "Pay"⟩)
      else none
  | .offer give least days =>
      if s.dispute.isNone && give > 0 && give ≤ s.me.has && least > 0 && days > 0 then
        some ⟨.sheet, "Offer money", [⟨"Set aside", money give s.currency⟩, ⟨"For at least", money least s.quoteCurrency⟩, ⟨"Days", days.repr⟩], some "Offer it"⟩
      else none
  | .allow to much days => if s.dispute.isSome then none else (s.byKey to).bind fun p =>
      if much > 0 && much ≤ s.me.has && days > 0 && s.payers.only p then
        some ⟨.sheet, "Let somebody take money", [⟨"Who", p.shown⟩, ⟨"Up to", money much s.currency⟩, ⟨"Days", days.repr⟩], some "Allow it"⟩
      else none
  | .takeBack id => (s.byId id).map fun a =>
      if s.plain a then ⟨.action, "Take back " ++ a.shown s, [], none⟩ else ⟨.sheet, "Take back money", [⟨"What", a.shown s⟩, ⟨"Its number", a.id⟩], some "Take it back"⟩

/-- Why it can't be sent. -/
def why (s : State) (_ : Reader) : Command → String
  | .pay to much => if s.dispute.isSome then IN_DISPUTE else match s.byKey to with
    | none => Pay.NOBODY
    | some p => if !s.payers.only p then Pay.NOT_ONLY else if much = 0 then NOTHING else youHave s.currency.decimals s.currency.name s.me.has
  | .offer give least _ => if s.dispute.isSome then IN_DISPUTE else if give = 0 then NOTHING
    else if give > s.me.has then youHave s.currency.decimals s.currency.name s.me.has
    else if least = 0 then "Ask for more than nothing in return"
    else A_DAY
  | .allow to much _ => if s.dispute.isSome then IN_DISPUTE else match s.byKey to with
    | none => Pay.NOBODY
    | some p => if !s.payers.only p then Pay.NOT_ONLY else if much = 0 then NOTHING
      else if much > s.me.has then youHave s.currency.decimals s.currency.name s.me.has
      else A_DAY
  | .takeBack _ => GONE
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

/-- **S3 — Halted on dispute:** no outbound payment, offer, or allowance passes the Guard during a dispute, while `takeBack` stays open. -/
theorem halted_on_dispute : HaltedOnDispute rules.toWorld (·.dispute) Command.isOutbound := by
  intro s me c hd hout
  cases c with
  | takeBack _ => simp [Command.isOutbound] at hout
  | pay _ _ => simp [rules, means, hd]
  | offer _ _ _ => cases h : s.dispute with | none => simp [h] at hd | some _ => simp [rules, means, h]
  | allow _ _ _ => simp [rules, means, hd]

/-- What is said of a command holds: there is such a person or thing, and enough money. -/
theorem means_sound {s : State} {me : Reader} {c : Command} {w : Sentence} (h : means s me c = some w) :
    match c with
    | .pay to much => ∃ p ∈ s.others, p.key = to ∧ 0 < much ∧ much ≤ s.me.has ∧ (∀ q ∈ s.others, q.shown = p.shown → q.key = p.key) ∧
        w.title = Pay.labelOf s.payers p much ∧ (much ≤ s.everyday ∨ w.kind = .sheet)
    | .offer give least days => 0 < give ∧ give ≤ s.me.has ∧ 0 < least ∧
        w = ⟨.sheet, "Offer money", [⟨"Set aside", money give s.currency⟩, ⟨"For at least", money least s.quoteCurrency⟩, ⟨"Days", days.repr⟩], some "Offer it"⟩
    | .allow to much days => ∃ p ∈ s.others, p.key = to ∧ 0 < much ∧ much ≤ s.me.has ∧ (∀ q ∈ s.others, q.shown = p.shown → q.key = p.key) ∧
        w = ⟨.sheet, "Let somebody take money", [⟨"Who", p.shown⟩, ⟨"Up to", money much s.currency⟩, ⟨"Days", days.repr⟩], some "Allow it"⟩
    | .takeBack id => ∃ a ∈ s.asides, a.id = id ∧
        w = if s.plain a then ⟨.action, "Take back " ++ a.shown s, [], none⟩ else ⟨.sheet, "Take back money", [⟨"What", a.shown s⟩, ⟨"Its number", a.id⟩], some "Take it back"⟩ := by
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

/-- What each command tells their account. Only a payment has money leave them: an offer lays it in an account that begins right there with words that say it is
    theirs, an allowance moves nothing and lets just that person take, and taking back ends a right or says nothing but their yes. -/
def Tells (s : State) (once : Digest32) : Command → _root_.Person.Act → Prop
  | .pay to much, w => ∃ payee, _root_.Person.at_ s.own.program to = some payee ∧ w = Pay.paying much payee
  | .offer give least days, w => ∃ mine first terms, _root_.Person.mine s.own s.me.key = some (mine, first) ∧ written (termsOf s mine give least days) = some terms ∧
      w = { gives := [⟨0, give, .account (accountId s.termsProgram once terms), false⟩] }
  | .allow to much days, w => ∃ holder, _root_.Person.at_ s.own.program to = some holder ∧ w = { rights := [rightOf s once holder much days] }
  | .takeBack id, w => w = {} ∨ ∃ a, s.byId id = some a ∧ w = { ends := [a.account] }

/-- **Their account is told just that, and nothing else in the entry is theirs.** One key signs, the entry carries out once on the account's word, the deal itself
    gives nothing, their account is asked what `Tells` says, and whatever else is asked is an account of something offered. -/
theorem tells_its_account {s : State} {c : Command} {once : Digest32} {b : Deal} (h : c.deal s once = some b) :
    b.signers = [s.me.key] ∧ b.gives = [] ∧ ∃ mine first pays maxGives w input, _root_.Person.mine s.own s.me.key = some (mine, first) ∧ b.once.at_ = mine ∧ Tells s once c w ∧
      _root_.Person.written w.value = some input ∧ _root_.Person.ask s.own mine first pays input maxGives ∈ b.asks ∧
      ∀ a ∈ b.asks, a = _root_.Person.ask s.own mine first pays input maxGives ∨ a.program = s.termsProgram := by
  -- All four come to this
  have done {w : _root_.Person.Act} {pays : List Pays} {maxGives : Option (List GivesCap)} {r : PrincipalId × Ask} (is : told s w pays maxGives = some r) (says : Tells s once c w) {sources : List Source} {asks : List Ask}
      (b_is : b = entry s once r.1 sources asks) (mem : r.2 ∈ asks) (rest : ∀ a ∈ asks, a = r.2 ∨ a.program = s.termsProgram) :
      b.signers = [s.me.key] ∧ b.gives = [] ∧ ∃ mine first pays maxGives w input, _root_.Person.mine s.own s.me.key = some (mine, first) ∧ b.once.at_ = mine ∧ Tells s once c w ∧
        _root_.Person.written w.value = some input ∧ _root_.Person.ask s.own mine first pays input maxGives ∈ b.asks ∧
        ∀ a ∈ b.asks, a = _root_.Person.ask s.own mine first pays input maxGives ∨ a.program = s.termsProgram := by
    obtain ⟨first, input, mine_, written_, e⟩ := _root_.Person.told_ok is
    subst b_is
    exact ⟨rfl, rfl, r.1, first, pays, maxGives, w, input, mine_, rfl, says, written_, e ▸ mem, e ▸ rest⟩
  cases c with
  | pay to much =>
    simp only [Command.deal] at h
    split at h
    · simp only [Pay.Payment.deal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨payee, payee_, ⟨mine, own⟩, is, rfl⟩ := h
      exact done is ⟨payee, payee_, rfl⟩ rfl (by simp) (by simp)
    · cases h
  | offer give least days =>
    simp only [Command.deal] at h
    split at h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨mine, first⟩, mine_, terms, terms_, ⟨mine', own⟩, is, rfl⟩ := h
      exact done is ⟨mine, first, terms, mine_, terms_, rfl⟩ rfl (by simp) (by simp [asideAsk])
    · cases h
  | allow to much days =>
    simp only [Command.deal] at h
    split at h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨holder, holder_, ⟨mine, own⟩, is, rfl⟩ := h
      exact done is ⟨holder, holder_, rfl⟩ rfl (by simp) (by simp)
    · cases h
  | takeBack id =>
    simp only [Command.deal, Option.bind_eq_some_iff] at h
    obtain ⟨a, found, h⟩ := h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨mine, own⟩, is, rfl⟩ := h
      exact done is (.inr ⟨a, found, rfl⟩) rfl (by simp) (by simp)
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨mine, own⟩, is, input, _, rfl⟩ := h
      exact done is (.inl rfl) rfl (by simp) (by simp [asideAsk])

/-- Every command is on the ledger of its money. -/
theorem deal_on {s : State} {c : Command} {once : Digest32} {b : Deal} (h : c.deal s once = some b) : b.logId = s.currency.logId ∧ b.domainId = s.currency.domainId := by
  cases c with
  | pay to much =>
    simp only [Command.deal] at h
    split at h
    · obtain ⟨_, _, _, _, _, rfl⟩ := Pay.deal_parts h; exact ⟨rfl, rfl⟩
    · cases h
  | offer give least days =>
    simp only [Command.deal] at h
    split at h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact ⟨rfl, rfl⟩
    · cases h
  | allow to much days =>
    simp only [Command.deal] at h
    split at h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, _, _, _, rfl⟩ := h; exact ⟨rfl, rfl⟩
    · cases h
  | takeBack id =>
    simp only [Command.deal, Option.bind_eq_some_iff] at h
    obtain ⟨a, _, h⟩ := h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h; exact ⟨rfl, rfl⟩
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, _, _, _, rfl⟩ := h; exact ⟨rfl, rfl⟩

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

/-- A whole number that somebody typed. -/
def count (s : String) : Option Nat := Pay.typed 0 s
def State.pick (s : State) (id : String) : Option Person := s.others.find? (·.id = id)

abbrev V := View Happens Command
/-- What the typed amounts and the chosen person come to. -/
def Model.payment (s : State) (m : Model) : Option Command := (s.pick m.to).bind fun p => (Pay.typed s.currency.decimals m.much).map (.pay p.key)
def Model.aside (s : State) (m : Model) : Option Command := (Pay.typed s.currency.decimals m.much).bind fun n => (count m.days).bind fun d => match m.why with
  | .offer => (Pay.typed s.quoteCurrency.decimals m.price).map (.offer n · d)
  | .allowance => (s.pick m.to).map (.allow ·.key n d)

def people (s : State) (m : Model) (label : String) : V :=
  <Select fullWidth label={label} value={m.to} onChange={.pick}>{.each s.others (·.id) fun p => <MenuItem value={p.id}>{p.shown}</MenuItem>}</Select>
def sendTab (s : State) (m : Model) : V :=
  <Stack spacing={2} sx={{alignItems: "flex-start"}}>
    {people s m "To"}
    {amountField s.currency.decimals ("Amount in " ++ s.currency.name) m.much .much}
    {match m.payment s with
      | some c => <Button variant="contained" disabled={m.busy} send={c} after={.started}>Pay</Button>
      | none => <Button variant="contained" disabled>Say whom and how much</Button>}
  </Stack>
def asideTab (s : State) (m : Model) : V :=
  <Stack spacing={2} sx={{alignItems: "flex-start"}}>
    <ToggleButtonGroup exclusive size="small" aria-label="What for" value={m.why.key} onChange={fun k => .why (.of k)}><ToggleButton value="offer">To sell</ToggleButton><ToggleButton value="allowance">For somebody to take</ToggleButton></ToggleButtonGroup>
    {amountField s.currency.decimals ("Amount in " ++ s.currency.name) m.much .much}
    {match m.why with
      | .offer => amountField s.quoteCurrency.decimals ("Price in " ++ s.quoteCurrency.name) m.price .price
      | .allowance => people s m "Who"}
    {amountField 0 "Days" m.days .days}
    {match m.aside s with
      | some c => <Button variant="contained" disabled={m.busy} sendSheet={c} after={.started}>{match m.why with | .offer => "Set aside" | .allowance => "Allow"}</Button>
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
      exact UiKit.hasModal_each_false _ _ _ fun _ _ => rfl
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
/-- info: 'Account.tells_its_account' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tells_its_account
/-- info: 'Account.halted_on_dispute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms halted_on_dispute
/-- info: 'Account.truthful_finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms truthful_finality
/-- info: 'Account.loud_dispute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loud_dispute
/-- info: 'Account.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms keeps

end Account

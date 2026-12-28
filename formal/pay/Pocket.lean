import Pay
open Ui

/-!
# Paying small amounts at once, up to so much a day (Spec 19 §3)

Somebody's money is their passkey's, and each payment of it is signed in the approval window. Some of it they can put into an account of theirs (`crates/contracts/account`), of which
the passkey is the only member, and let a device pay out of that up to so much a day, for some days. A payment that fits is signed with the device's own key; every other goes on in
the window. The limit is no word of this app: the account's program lets no more go in a day, whatever the device signs (`never_more_in_a_period`, `crates/contracts/rights/proof`).
From any device with the passkey they can end that or take the money back, such as when one is lost.
-/

namespace Pocket
open ChronologLedger

/-- That a device may pay out of the purse, as it stands on the ledger. -/
structure Right where
  /-- `key`, as a text. -/
  id : String
  key : ByteArray
  /-- How much a day. A day ends at midnight UTC. -/
  each : Nat
  /-- What of that is left today. -/
  left : Nat
  /-- For the device that shows this. -/
  here : Bool
  /-- It has begun and is not over. -/
  live : Bool
  /-- The day on which it ends. -/
  until_ : String
/-- The account. It is the passkey's alone, and every right in it was given by that. Its id follows from the passkey and the log (`purseId`), so it can hold money
before its program has begun. -/
structure Purse where
  /-- Its program has begun. Not yet: then money waits there, and there is no right. -/
  begun : Bool
  has : Nat
  rights : List Right
structure State where
  /-- The passkey's money, and whom it can pay. -/
  pay : Pay.State
  /-- Who this device is on the ledger. -/
  device : ByteArray
  /-- The program of such accounts. -/
  program : ByteArray
  /-- What the program needs for what it is asked, beside as much as that has bytes (`workOf` on the device). -/
  work : Nat
  /-- The days since 1970 that are over. -/
  today : Nat
  /-- None: nothing is there yet. -/
  purse : Option Purse

inductive Command
  | pay (p : Pay.Payment)
  /-- Let this device pay `each` a day for so many days, in place of what it may now, and put in `much` for that. -/
  | allow (much each days : Nat)
  /-- A device may pay no more. -/
  | stop (id : String)
  /-- All that is in it goes back, and no device may pay. -/
  | back

/-- What a payment goes by without the passkey, if it fits. -/
def State.fits (s : State) (much : Nat) : Option (Purse × Right) := s.purse.bind fun u =>
  if much ≤ u.has then (u.rights.find? fun r => r.here && r.live && much ≤ r.left).map (u, ·) else none
/-- What there is for a payment of so much. -/
def State.source (s : State) (much : Nat) : Pay.State := match s.fits much with
  | some (u, _) => { s.pay with me := { s.pay.me with has := max u.has s.pay.me.has } }
  | none => s.pay
def State.inPurse (s : State) : Nat := (s.purse.map (·.has)).getD 0
def State.begun (s : State) : Bool := (s.purse.map (·.begun)).getD false
def State.right (s : State) (id : String) : Option (Purse × Right) := s.purse.bind fun u => (u.rights.find? (·.id = id)).map (u, ·)

-- ---- What it is on the ledger: just what `@chronolog-ledger/kit` makes (`packages/kit/src/account.ts`, and `purseOf` in `packages/page/src/app.ts`)

def DAY_MS : Nat := 86400000
def none_ : CborVal := .array []

def newRight (s : State) (id : ByteArray) (each days : Nat) : CborVal := fields [("id", .bytes id), ("terms", fields [
  ("of", .bytes s.pay.currency.asset), ("holder", .bytes s.device), ("to", .null), ("mints", .bool false), ("total", .null), ("once", .null),
  ("period", fields [("ms", .uint DAY_MS), ("amount", amountBytes each)]), ("fromMs", .uint 0), ("untilMs", .uint ((s.today + days) * DAY_MS)), ("depth", .uint 0), ("buys", .bool false)])]
/-- `owed`: it pays for nothing that is asked for whoever gets it, as whatever goes by a right that may not buy. -/
def give (much : Nat) (to : PrincipalId) (owed : Bool) : CborVal := fields [("row", .uint 0), ("amount", amountBytes much), ("to", (Goes.one to).encode), ("laid", .null), ("owed", .bool owed)]
/-- On the word of the passkey, its only member. -/
def acts (gives rights : List CborVal) (ends : List ByteArray) : CborVal :=
  fields [("kind", .text "act"), ("gives", .array gives), ("wants", none_), ("rights", .array rights), ("revokes", byteStrings ends), ("notes", none_), ("word", .null)]
/-- On the word of the device, by its right. -/
def takes (s : State) (r : Right) (much : Nat) (to : PrincipalId) : CborVal :=
  fields [("kind", .text "take"), ("asset", .bytes s.pay.currency.asset), ("right", .bytes r.key), ("uses", amountBytes 0), ("gives", .array [give much to true])]

def written (v : CborVal) : Option ByteArray := (encodeLedgerCbor v).toOption
/-- What the account begins with: the passkey as its only member, and nothing else. So nobody has to look for it, and nobody else can have written anything into it. -/
def begins (s : State) : Option Begins := (written (fields [("rules", fields [
    ("own", fields [("members", .array [fields [("who", .bytes s.pay.me.key), ("weight", .uint 1)]]), ("threshold", .uint 1)]), ("waitMs", .uint 0), ("helpers", .null)]),
    ("rights", none_), ("notes", none_)])).map fun input => ⟨sha256 ("chronolog-ledger/purse".toUTF8 ++ s.pay.currency.logId ++ s.pay.me.key), input⟩
def purseId (s : State) : Option PrincipalId := (begins s).map fun b => accountId s.program b.salt b.input
/-- What is asked of the account. `first`: it begins here. -/
def ask (s : State) (at_ : PrincipalId) (first : Option Begins) (pays : List Pays) (input : ByteArray) : Ask :=
  { at_, first, program := s.program, input := some input, fuel := s.work + (first.map (·.input.size)).getD 0 + input.size, pays }
def entry (s : State) (once : Once) (who : PrincipalId) (sources : List RowSource) (takes : List RowTake) (a : Ask) : Deal :=
  { logId := s.pay.currency.logId, domainId := s.pay.currency.domainId, validUntilMs := (untilMinute once.id).map (· * 60000), once, signers := [who], sources, takes, asks := [a] }

/-- What the device's own key signs: that so much goes out of the purse, by its right. -/
def draw (s : State) (once : Digest32) (at_ to : PrincipalId) (input : ByteArray) : Deal :=
  entry s ⟨s.device, once⟩ s.device [.balance (at_, s.pay.currency.asset)] [] (ask s at_ none [⟨s.pay.currency.asset, some to⟩] input)

def Command.deal (s : State) (once : Digest32) : Command → Option Deal
  | .pay p => if h : p.much < 2^256 then (match s.fits p.much with
      | some (_, r) => (purseId s).bind fun at_ => (written (takes s r p.much p.to)).map (draw s once at_ p.to)
      | none => some (Pay.Payment.deal s.pay.at_ p.to ⟨p.much, h⟩ once)) else none
  | .allow much each days => if h : much < 2^256 then (begins s).bind fun b =>
      let at_ := accountId s.program b.salt b.input
      -- What it lets this device pay now ends
      let old := (((s.purse.map (·.rights)).getD []).filter (·.here)).map (·.key)
      (written (acts [] [newRight s once each days] old)).map fun input =>
        entry s ⟨at_, once⟩ s.pay.me.key (if much = 0 then [] else [.balance (s.pay.me.key, s.pay.currency.asset)])
          (if much = 0 then [] else [⟨0, ⟨much, h⟩, s.pay.me.key, .one at_, none, false⟩]) (ask s at_ (if s.begun then none else some b) [] input)
    else none
  | .stop id => (s.right id).bind fun (_, r) => (purseId s).bind fun at_ => (written (acts [] [] [r.key])).map fun input =>
      entry s ⟨at_, once⟩ s.pay.me.key [] [] (ask s at_ none [] input)
  | .back => s.purse.bind fun u => (begins s).bind fun b =>
      let at_ := accountId s.program b.salt b.input
      let all := u.rights.map (·.key)
      (written (acts (if u.has = 0 then [] else [give u.has s.pay.me.key false]) [] all)).map fun input =>
        entry s ⟨at_, once⟩ s.pay.me.key (if u.has = 0 then [] else [.balance (at_, s.pay.currency.asset)]) []
          (ask s at_ (if u.begun then none else some b) (if u.has = 0 then [] else [⟨s.pay.currency.asset, some s.pay.me.key⟩]) input)
def Command.bytes (s : State) (c : Command) (once : Digest32) : Option ByteArray := (c.deal s once).bind fun b => (encodeLedgerCbor (encodeDeal b)).toOption

-- ---- What the owner says of it

def Right.whose (r : Right) : String := if r.here then "This device" else "Another device"
/-- More a day than there is in it would only look like a limit. -/
def State.sane (s : State) (much each days : Nat) : Bool :=
  s.pay.dispute.isNone && much ≤ s.pay.me.has && 0 < each && each ≤ s.inPurse + much && each < 2^128 && 0 < days && safeText s.pay.currency.name
def means (s : State) (me : String) : Command → Option Sentence
  | .pay p => Pay.means (s.source p.much) me p
  | .allow much each days =>
      if s.sane much each days then
        some ⟨.sheet, "Pay without your passkey, up to a limit", [⟨"This device can pay each day", s.pay.money each⟩, ⟨"You put in for that", s.pay.money much⟩, ⟨"For so many days", days.repr⟩], some "Allow it", "en"⟩
      else none
  | .stop id => (s.right id).map fun (_, r) =>
      ⟨.sheet, "End paying without your passkey", [⟨"Who can pay now", r.whose⟩, ⟨"Each day", s.pay.money r.each⟩, ⟨"Its number", r.id⟩], some "End it", "en"⟩
  | .back => s.purse.map fun u =>
      ⟨.sheet, "Take back what you put in", [⟨"How much", s.pay.money u.has⟩, ⟨"What ends", "No device can pay without your passkey any more"⟩], some "Take it back", "en"⟩

def rules : Signed where
  State := State
  Command := Command
  means := means
  bytes := Command.bytes

private theorem money_inj {s : Pay.State} {a b : Nat} (h : s.money a = s.money b) : a = b :=
  (Pay.amount_then (by simpa only [Pay.State.money, String.append_assoc] using h)).1

/-- **Same words, same bytes.** -/
theorem same_effect : rules.SameEffect := by
  intro s me c d w hc hd once
  suffices c = d by rw [this]
  cases c with
  | pay p =>
    cases d with
    | pay q =>
      obtain ⟨a, _, _, wa, _⟩ := Pay.means_sound (me := me) hc
      obtain ⟨b, _, _, wb, _⟩ := Pay.means_sound (me := me) hd
      have title := Pay.after ((Sentence.mk.injEq .. ▸ wa.symm.trans wb).2.1)
      have much := (Pay.amount_then title).1
      have hd : Pay.means (s.source q.much) me q = some w := hd
      rw [← much] at hd
      rw [Pay.same_payment (me := me) hc hd]
    | allow | stop | back =>
      obtain ⟨_, _, _, rfl, _⟩ := Pay.means_sound (me := me) hc
      simp only [rules, means] at hd
      first | (split at hd <;> simp at hd) | simp at hd
  | allow n e k =>
    simp only [rules, means] at hc
    split at hc <;> cases hc
    cases d with
    | pay q => obtain ⟨_, _, _, e, _⟩ := Pay.means_sound (me := me) hd; simp at e
    | allow n' e' k' =>
      simp only [rules, means] at hd
      split at hd <;> simp at hd
      rw [money_inj hd.1, money_inj hd.2.1, hd.2.2]
    | stop | back => simp [rules, means] at hd
  | stop i =>
    simp only [rules, means, Option.map_eq_some_iff] at hc
    obtain ⟨⟨u, r⟩, hr, rfl⟩ := hc
    cases d with
    | pay q => obtain ⟨_, _, _, e, _⟩ := Pay.means_sound (me := me) hd; simp at e
    | allow => simp only [rules, means] at hd; split at hd <;> simp at hd
    | back => simp [rules, means] at hd
    | stop j =>
      simp only [rules, means, Option.map_eq_some_iff, Sentence.mk.injEq, List.cons.injEq, Field.mk.injEq, true_and, and_true] at hd
      obtain ⟨⟨u', r'⟩, hr', _, _, e⟩ := hd
      have named {i : String} {x : Purse × Right} (h : s.right i = some x) : x.2.id = i := by
        simp only [State.right, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨_, _, _, found, rfl⟩ := h
        simpa using List.find?_some found
      rw [← named hr, ← named hr', e]
  | back =>
    simp only [rules, means, Option.map_eq_some_iff] at hc
    obtain ⟨u, _, rfl⟩ := hc
    cases d with
    | pay q => obtain ⟨_, _, _, e, _⟩ := Pay.means_sound (me := me) hd; simp at e
    | allow => simp only [rules, means] at hd; split at hd <;> simp at hd
    | stop => simp [rules, means] at hd
    | back => rfl

theorem fits_ok {s : State} {n : Nat} {u : Purse} {r : Right} (h : s.fits n = some (u, r)) :
    s.purse = some u ∧ r ∈ u.rights ∧ r.here = true ∧ r.live = true ∧ n ≤ r.left ∧ n ≤ u.has := by
  simp only [State.fits, Option.bind_eq_some_iff] at h
  obtain ⟨v, there, h⟩ := h
  split at h
  · rename_i enough
    obtain ⟨x, found, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    have ok := List.find?_some found
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨there, List.mem_of_find?_eq_some found, ok.1.1, ok.1.2, ok.2, enough⟩
  · cases h

/-- **What the device's own key can do:** pay out of the purse, by a right that it has there, and no more than that has left today. All else is the passkey's to sign. -/
theorem device_reaches {s : State} {c : Command} {once : Digest32} {b : Deal} (h : c.deal s once = some b) :
    b.signers = [s.pay.me.key] ∨ ∃ u r much to at_ input, s.purse = some u ∧ r ∈ u.rights ∧ r.here = true ∧ r.live = true ∧ much ≤ r.left ∧ much ≤ u.has ∧
      purseId s = some at_ ∧ written (takes s r much to) = some input ∧ b = draw s once at_ to input := by
  cases c with
  | pay p =>
    simp only [Command.deal] at h
    split at h
    · split at h
      · rename_i u r found
        obtain ⟨at_, id, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨input, is, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨there, mem, here, live, left, enough⟩ := fits_ok found
        exact .inr ⟨u, r, p.much, p.to, at_, input, there, mem, here, live, left, enough, id, is, rfl⟩
      · cases h; exact .inl rfl
    · cases h
  | allow =>
    simp only [Command.deal] at h
    split at h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact .inl rfl
    · cases h
  | stop =>
    simp only [Command.deal, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact .inl rfl
  | back =>
    simp only [Command.deal, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact .inl rfl

/-- **Nothing that the device signs takes from the passkey's own balance**, or from anybody else's: it has no take of its own in it, only what the account's program lets go. -/
theorem device_takes_nothing {s : State} {once : Digest32} {at_ to : PrincipalId} {input : ByteArray} :
    (draw s once at_ to input).takes = [] ∧ (draw s once at_ to input).signers = [s.device] := ⟨rfl, rfl⟩

/-- **There is enough for each payment** that has words, wherever it comes from. -/
theorem covered {s : State} {me : String} {p : Pay.Payment} {w : Sentence} (h : means s me (.pay p) = some w) :
    (∃ u r, s.fits p.much = some (u, r) ∧ p.much ≤ r.left ∧ p.much ≤ u.has) ∨ (s.fits p.much = none ∧ p.much ≤ s.pay.me.has) := by
  obtain ⟨_, _, _, _, _, enough, _⟩ := Pay.means_sound (me := me) h
  cases found : s.fits p.much with
  | some x => have ok := fits_ok (u := x.1) (r := x.2) found; exact .inl ⟨x.1, x.2, rfl, ok.2.2.2.2.1, ok.2.2.2.2.2⟩
  | none => exact .inr ⟨rfl, by simpa [State.source, found] using enough⟩

/-- **They can always end it and have their money back**, whatever else goes on, also while the ledger's signers are in dispute. -/
theorem always_back {s : State} {me : String} : (s.purse.isSome → (means s me .back).isSome) ∧ ∀ u r, s.right r = some u → (means s me (.stop r)).isSome := by
  refine ⟨fun h => by simpa [means] using h, fun u r h => by simp [means, h]⟩

-- ---- What somebody has before them

/-- What they typed: how much a day, and how much to put in for that. -/
structure Limit where
  day : String := ""
  put : String := ""
structure Model where
  pay : Pay.Model := {}
  /-- `none`: they aren't setting one. -/
  limit : Option Limit := none
inductive Happens
  | pay (e : Pay.Happens)
  | limit (is : Option Limit)
abbrev V := View Happens Command
def DAYS : Nat := 30

/-- What the screen for payments goes by: on the one that asks how much, whatever that would come out of. -/
def State.seen (s : State) (m : Pay.Model) : Pay.State := match m.step with
  | .much _ => s.source ((Pay.typed m.typed).getD 0)
  | _ => s.pay

/-- Nothing typed to put in is nothing, once there is a purse. -/
def Limit.command (s : State) (l : Limit) : Option Command :=
  (Pay.typed l.day).bind fun each => (if l.put = "" then some 0 else Pay.typed l.put).bind fun much => if s.sane much each DAYS then some (.allow much each DAYS) else none
def limitView (s : State) (l : Limit) : V :=
  <Card variant="outlined">
    <CardHeader title="Pay without your passkey, up to a limit" subheader={"This device can then pay up to that much a day, for " ++ DAYS.repr ++ " days. A day ends at midnight UTC. What you put in stays yours, and you can take it back."}/>
    <CardContent><Stack spacing={2}>
      <TextField fullWidth label="A day" value={l.day} onChange={fun t => .limit (some { l with day := t })}/>
      <TextField fullWidth label="Put in" value={l.put} onChange={fun t => .limit (some { l with put := t })} helperText={"In it now: " ++ s.pay.money s.inPurse}/>
    </Stack></CardContent>
    <CardActions>
      <Button onClick={.limit none}>Back</Button>
      {match l.command s with
        | some c => <Button variant="contained" sendSheet={c} after={.pay (.sending "Pay without your passkey")}>Go on</Button>
        | none => <Button variant="contained" disabled>Go on</Button>}
    </CardActions>
  </Card>
def rightView (s : State) (r : Right) : V :=
  <ListItem><ListItemText primary={r.whose ++ ": " ++ s.pay.money r.each ++ " a day"} secondary={if r.live then s.pay.money r.left ++ " left today, until " ++ r.until_ else "Over since " ++ r.until_}/>
    <Button size="small" sendSheet={Command.stop r.id} after={.pay (.sending "End paying without your passkey")}>End</Button></ListItem>
def purseView (s : State) : V := match s.purse with
  | none => <Card variant="outlined">
      <CardHeader title="Without your passkey" subheader="Each payment asks for your passkey. You can let this device make small ones by itself."/>
      <CardActions><Button onClick={.limit (some {})}>Set a daily limit</Button></CardActions>
    </Card>
  | some u => <Card variant="outlined">
      <CardHeader title={"Without your passkey: " ++ s.pay.money u.has} subheader={if u.rights.isEmpty then "Each payment asks for your passkey." else "Payments that fit go out at once."}/>
      <List>{.each u.rights (·.id) (rightView s)}</List>
      <CardActions>
        <Button onClick={.limit (some {})}>Set a daily limit</Button>
        <Button disabled={u.has == 0 && u.rights.isEmpty} sendSheet={Command.back} after={.pay (.sending "Take back what you put in")}>Take back</Button>
      </CardActions>
    </Card>
/-- What belongs below the screen for payments. -/
def below (s : State) (m : Model) : V := match m.pay.last, m.pay.step with
  | none, .home => <Container maxWidth="sm">{match m.limit with | some l => limitView s l | none => purseView s}</Container>
  | none, .much _ => match Pay.typed m.pay.typed with
    | some n => <Container maxWidth="sm"><Typography color="textSecondary">{if (s.fits n).isSome then "This goes out at once." else "Your passkey is asked for this."}</Typography></Container>
    | none => .nothing
  | _, _ => .nothing

def view (k : Known rules) (m : Model) : V :=
  .both ((Pay.view ⟨k.state.seen m.pay, k.me⟩ m.pay).map .pay .pay) (below k.state m)
def next (k : Known rules) (m : Model) : Happens → Model
  | .pay e => { pay := Pay.next ⟨k.state.pay, k.me⟩ m.pay e }
  | .limit is => { m with limit := is }

def app : App rules where
  Model := Model
  Happens := Happens
  start := {}
  next := next
  answered m _ why := { m with pay := Pay.app.answered m.pay ⟨.empty, 0⟩ why }
  view := view

theorem silent : app.Quiet := fun k m => by
  have p := Pay.silent ⟨k.state.seen m.pay, k.me⟩ m.pay
  have b : (below k.state m).links = [] ∧ (below k.state m).fetches = [] := by
    unfold below
    split
    · cases m.limit with
      | some l => dsimp only; unfold limitView; cases l.command k.state <;> simp [ui]
      | none => dsimp only; unfold purseView; cases k.state.purse <;> simp [ui, View.each, rightView]
    · cases Pay.typed m.pay.typed <;> simp [ui]
    · simp [ui]
  exact ⟨List.append_eq_nil_iff.mpr ⟨(View.map_links _).trans p.1, b.1⟩, List.append_eq_nil_iff.mpr ⟨(View.map_fetches _).trans p.2, b.2⟩⟩
def promise : HistoryLaw rules := quiet rules
theorem keeps : app.KeepsHistory promise := silent.keeps

/-- **Pressing twice pays once**, and allows once. -/
theorem no_second {k : Known rules} {m : Model} {words : List String} {kind : PlaceKind} {c : Command} {after : Option Happens}
    (was : m.pay.last ≠ none) (did : (view k m).Did words (.send kind c after)) : False := by
  rcases did with ⟨did, _⟩ | ⟨did, _⟩
  · obtain ⟨o, d, e⟩ := View.map_did (v := Pay.view ⟨k.state.seen m.pay, k.me⟩ m.pay) did
    cases o <;> cases e
    exact Pay.no_second was d
  · cases h : m.pay.last with
    | none => exact was h
    | some l => simp [below, h, ui] at did

/-! It says something: what fits is the device's to sign, what doesn't is the passkey's, and a right for another device or that is over is no help. -/
section
private def bea : Pay.Person := { key := ⟨#[2]⟩, id := "02", name := "Bea", source := .directory, has := 0, final := 0 }
private def r : Right := ⟨"07", ⟨#[7]⟩, 50, 50, true, true, "day"⟩
private def s (r : Right) (has : Nat := 80) : State := { pay := { me := { bea with key := ⟨#[1]⟩, has := 100 }, others := [bea], currency := ⟨"points", ⟨#[]⟩, "d", ⟨#[]⟩⟩ }, device := ⟨#[9]⟩, program := ⟨#[8]⟩, work := 760, today := 3, purse := some ⟨true, has, [r]⟩ }
example : [(s r).fits 50, (s r).fits 51, (s r 40).fits 50, (s { r with left := 4 }).fits 5, (s { r with here := false }).fits 5, (s { r with live := false }).fits 5].map (·.isSome)
    = [true, false, false, false, false, false] := by decide +kernel
example : [means (s r) "me" (.pay ⟨⟨#[2]⟩, 50⟩), means (s r) "me" (.allow 0 80 30), means (s r) "me" .back, means (s r) "me" (.stop "07")].map (·.isSome) = [true, true, true, true] := by decide +kernel
example : [means (s r) "me" (.pay ⟨⟨#[2]⟩, 101⟩), means (s r) "me" (.allow 0 81 30), means (s r) "me" (.allow 101 1 30), means (s r) "me" (.allow 1 0 30), means (s r) "me" (.allow 1 1 0), means (s r) "me" (.stop "08")].map (·.isSome)
    = [false, false, false, false, false, false] := by decide +kernel
end

end Pocket

/-- info: 'Pocket.device_reaches' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pocket.device_reaches

import Pay
open Ui

/-!
# Paying small amounts at once, up to so much a day (Spec 19 §3)

Somebody's money lies in their account (`Person.lean`), and each payment of it is signed by their passkey in the approval window. A device can have a right in that
account: to pay out of it up to so much a day, and so much in all, for some days. A payment that fits is signed with the device's own key; every other goes on in the
window. The limit is no word of this app: the account's program lets no more go in a day, whatever the device signs (`never_more_in_a_period`,
`crates/contracts/rights/proof`). From any device with the passkey they can end that, such as when one is lost.
-/

namespace Pocket
open ChronologLedger
open UiKit (Plain Explained NOTHING TOO_MUCH A_DAY UNREADABLE amountField)

/-- That a device may pay out of their account, as it stands on the ledger. -/
structure Right where
  /-- `key`, as a text. -/
  id : String
  key : ByteArray
  /-- How much a day. A day ends at midnight UTC. -/
  each : Nat
  /-- What it can pay still today. -/
  left : Nat
  /-- What it can pay still in all. -/
  rest : Nat
  /-- For the device that shows this. -/
  here : Bool
  /-- It has begun and is not over. -/
  live : Bool
  /-- The day on which it ends. -/
  until_ : String
structure State where
  /-- What they have, whom they can pay, and the accounts of the ledger. -/
  pay : Pay.State
  /-- Who this device is on the ledger. -/
  device : ByteArray
  /-- The days since 1970 that are over. -/
  today : Nat
  /-- The rights of devices in their account. -/
  rights : List Right

inductive Command
  | pay (p : Pay.Payment)
  /-- Let this device pay `each` a day and `total` in all, for so many days, in place of what it may now. -/
  | allow (total each days : Nat)
  /-- A device may pay no more. -/
  | stop (id : String)

/-- What a payment goes by without the passkey, if it fits. -/
def State.fits (s : State) (much : Nat) : Option Right :=
  if much ≤ s.pay.me.has then s.rights.find? fun r => r.here && r.live && much ≤ r.left else none
def State.right (s : State) (id : String) : Option Right := s.rights.find? (·.id = id)

-- ---- What it is on the ledger: just what `@chronolog-ledger/kit` makes (`packages/kit/src/account.ts`)

def DAY_MS : Nat := 86400000

def newRight (s : State) (id : ByteArray) (total each days : Nat) : CborVal := fields [("id", .bytes id), ("terms", fields [
  ("of", .bytes s.pay.currency.asset), ("holder", .bytes s.device), ("to", .null), ("mints", .bool false), ("total", amountBytes total), ("once", .null),
  ("period", fields [("ms", .uint DAY_MS), ("amount", amountBytes each)]), ("fromMs", .uint 0), ("untilMs", .uint ((s.today + days) * DAY_MS)), ("depth", .uint 0),
  ("buys", .bool false), ("holds", .null)])]
/-- On the word of the device, by its right. `owed`: it pays for nothing that is asked for whoever gets it, as whatever goes by a right that may not buy. -/
def takes (s : State) (r : Right) (much : Nat) (to : PrincipalId) : CborVal := fields [("kind", .text "take"), ("asset", .bytes s.pay.currency.asset),
  ("right", .bytes r.key), ("uses", amountBytes 0), ("gives", .array [(⟨0, much, .account to, true⟩ : _root_.Person.Paid).value])]

/-- What the device's own key signs: that so much goes out of their account, by its right (with kernel-enforced `maxGives`). -/
def draw (s : State) (once : Digest32) (at_ to : PrincipalId) (much : Nat) (input : ByteArray) : Deal :=
  { logId := s.pay.currency.logId, domainId := s.pay.currency.domainId, validUntilMs := (untilMinute once).map (· * 60000), once := ⟨s.device, once⟩, signers := [s.device],
    sources := [.account (at_, s.pay.currency.asset)], asks := [_root_.Person.ask s.pay.own at_ none [⟨s.pay.currency.asset, to⟩] input (_root_.Person.capOf s.pay.currency.asset much)] }

/-- Their account, on the word of the passkey. -/
def tells (s : State) (once : Digest32) (w : _root_.Person.Act) : Option Deal :=
  (_root_.Person.told s.pay.own s.pay.me.key w []).map fun (mine, own) => s.pay.at_.entry once mine [] [own]

def Command.deal (s : State) (once : Digest32) : Command → Option Deal
  | .pay p => if h : p.much < 2^256 then (match s.fits p.much with
      | some r => (_root_.Person.at_ s.pay.own.program s.pay.me.key).bind fun mine => (_root_.Person.at_ s.pay.own.program p.to).bind fun to =>
          (_root_.Person.written (takes s r p.much to)).map (draw s once mine to p.much)
      | none => Pay.Payment.deal s.pay.at_ p.to ⟨p.much, h⟩ once) else none
  -- What it lets this device pay now ends
  | .allow total each days => if total < 2^256 then tells s once { rights := [newRight s once total each days], ends := (s.rights.filter (·.here)).map (·.key) } else none
  | .stop id => (s.right id).bind fun r => tells s once { ends := [r.key] }
def Command.bytes (s : State) (c : Command) (once : Digest32) : Option ByteArray := (c.deal s once).bind fun b => (encodeLedgerCbor (encodeDeal b)).toOption

-- ---- What the owner says of it

def Right.whose (r : Right) : String := if r.here then "This device" else "Another device"
/-- More a day than in all would only look like a limit. -/
def State.sane (s : State) (total each days : Nat) : Bool :=
  s.pay.dispute.isNone && 0 < each && each ≤ total && total < 2^128 && 0 < days && safeText s.pay.currency.name
def means (s : State) (me : Reader) : Command → Option Sentence
  | .pay p => Pay.means s.pay me p
  | .allow total each days =>
      if s.sane total each days then
        some ⟨.sheet, "Pay without your passkey, up to a limit", [⟨"This device can pay each day", s.pay.money each⟩, ⟨"In all at most", s.pay.money total⟩, ⟨"For so many days", days.repr⟩], some "Allow it"⟩
      else none
  | .stop id => (s.right id).map fun r =>
      ⟨.sheet, "End paying without your passkey", [⟨"Who can pay now", r.whose⟩, ⟨"Each day", s.pay.money r.each⟩, ⟨"Its number", r.id⟩], some "End it"⟩

/-- Why it can't be sent. -/
def why (s : State) (me : Reader) : Command → String
  | .pay p => Pay.why s.pay me p
  | .allow total each days => if s.pay.dispute.isSome then Finality.IN_DISPUTE
    else if each = 0 then NOTHING
    else if each > total then "In all it has to be as much as on one day at least"
    else if total ≥ 2^128 then TOO_MUCH
    else if days = 0 then A_DAY
    else UNREADABLE
  | .stop _ => "It has ended already"
theorem why_plain (s : State) (me : Reader) (c : Command) : Plain (why s me c) := by
  cases c <;> simp only [why] <;> first | exact Pay.why_plain .. | plain_reasons

def rules : Signed where
  State := State
  Command := Command
  means := means
  why s me c := some (why s me c)
  bytes := Command.bytes

private theorem money_inj {s : Pay.State} {a b : Nat} (h : s.money a = s.money b) : a = b :=
  (Pay.amount_then (by simpa only [Pay.State.money, Pay.Currency.money, String.append_assoc] using h)).1

/-- **Nobody has to guess:** beside everything that can't be sent stands why. -/
theorem explained : Explained rules.toWorld := UiKit.explained rfl why_plain

/-- **Same words, same bytes.** -/
theorem same_effect : rules.SameEffect := by
  intro s me c d w hc hd once
  suffices c = d by rw [this]
  cases c with
  | pay p =>
    cases d with
    | pay q => rw [Pay.same_payment (me := me) (show Pay.means s.pay me p = some w from hc) hd]
    | allow | stop =>
      obtain ⟨_, _, _, rfl, _⟩ := Pay.means_sound (me := me) (show Pay.means s.pay me p = some w from hc)
      simp only [rules, means] at hd
      first | (split at hd <;> simp at hd) | simp at hd
  | allow n e k =>
    simp only [rules, means] at hc
    split at hc <;> cases hc
    cases d with
    | pay q => obtain ⟨_, _, _, e, _⟩ := Pay.means_sound (me := me) (show Pay.means s.pay me q = some _ from hd); simp at e
    | allow n' e' k' =>
      simp only [rules, means] at hd
      split at hd <;> simp at hd
      rw [money_inj hd.1, money_inj hd.2.1, hd.2.2]
    | stop => simp [rules, means] at hd
  | stop i =>
    simp only [rules, means, Option.map_eq_some_iff] at hc
    obtain ⟨r, hr, rfl⟩ := hc
    cases d with
    | pay q => obtain ⟨_, _, _, e, _⟩ := Pay.means_sound (me := me) (show Pay.means s.pay me q = some _ from hd); simp at e
    | allow => simp only [rules, means] at hd; split at hd <;> simp at hd
    | stop j =>
      simp only [rules, means, Option.map_eq_some_iff, Sentence.mk.injEq, List.cons.injEq, Field.mk.injEq, true_and, and_true] at hd
      obtain ⟨r', hr', _, _, e⟩ := hd
      have named {i : String} {x : Right} (h : s.right i = some x) : x.id = i := by simpa [State.right] using List.find?_some h
      rw [← named hr, ← named hr', e]

theorem fits_ok {s : State} {n : Nat} {r : Right} (h : s.fits n = some r) : r ∈ s.rights ∧ r.here = true ∧ r.live = true ∧ n ≤ r.left ∧ n ≤ s.pay.me.has := by
  simp only [State.fits] at h
  split at h
  · rename_i enough
    have ok := List.find?_some h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨List.mem_of_find?_eq_some h, ok.1.1, ok.1.2, ok.2, enough⟩
  · cases h

/-- **What the device's own key can do:** pay out of their account by a right that it has there, no more than that has left today. All else is the passkey's to sign. -/
theorem device_reaches {s : State} {c : Command} {once : Digest32} {b : Deal} (h : c.deal s once = some b) :
    b.signers = [s.pay.me.key] ∨ ∃ r much mine to input, r ∈ s.rights ∧ r.here = true ∧ r.live = true ∧ much ≤ r.left ∧ much ≤ s.pay.me.has ∧
      _root_.Person.written (takes s r much to) = some input ∧ b = draw s once mine to much input := by
  have said {w : _root_.Person.Act} {b : Deal} (h : tells s once w = some b) : b.signers = [s.pay.me.key] := by
    simp only [tells, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
  cases c with
  | pay p =>
    simp only [Command.deal] at h
    split at h
    · split at h
      · rename_i r found
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨mine, _, to, _, input, is, rfl⟩ := h
        obtain ⟨mem, here, live, left, enough⟩ := fits_ok found
        exact .inr ⟨r, p.much, mine, to, input, mem, here, live, left, enough, is, rfl⟩
      · simp only [Pay.Payment.deal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := h
        exact .inl rfl
    · cases h
  | allow =>
    simp only [Command.deal] at h
    split at h
    · exact .inl (said h)
    · cases h
  | stop =>
    simp only [Command.deal, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    exact .inl (said h)

/-- **Nothing that the device signs gives anything by itself:** no give stands in it, only what the account's program is asked to let go by the device's right. -/
theorem device_takes_nothing {s : State} {once : Digest32} {at_ to : PrincipalId} {much : Nat} {input : ByteArray} :
    (draw s once at_ to much input).gives = [] ∧ (draw s once at_ to much input).signers = [s.device] := ⟨rfl, rfl⟩

/-- **There is enough for each payment** that has words, whoever signs it. -/
theorem covered {s : State} {me : Reader} {p : Pay.Payment} {w : Sentence} (h : means s me (.pay p) = some w) :
    p.much ≤ s.pay.me.has ∧ ∀ r, s.fits p.much = some r → p.much ≤ r.left := by
  obtain ⟨_, _, _, _, _, enough, _⟩ := Pay.means_sound (me := me) (show Pay.means s.pay me p = some w from h)
  exact ⟨enough, fun r found => (fits_ok found).2.2.2.1⟩

/-- **They can always end it**, whatever else goes on, also while the ledger's signers are in dispute. -/
theorem always_end {s : State} {me : Reader} : ∀ id r, s.right id = some r → (means s me (.stop id)).isSome := fun _ _ h => by simp [means, h]

-- ---- What somebody has before them

/-- What they typed: how much a day, and how much in all. -/
structure Limit where
  day : String := ""
  all : String := ""
structure Model where
  pay : Pay.Model := {}
  /-- `none`: they aren't setting one. -/
  limit : Option Limit := none
inductive Happens
  | pay (e : Pay.Happens)
  | limit (is : Option Limit)
abbrev V := View Happens Command
def DAYS : Nat := 30

/-- Nothing typed for all is as much as each day of it lets go anyway. -/
def Limit.command (s : State) (l : Limit) : Option Command :=
  (Pay.typed s.pay.currency.decimals l.day).bind fun each => (if l.all = "" then some (each * DAYS) else Pay.typed s.pay.currency.decimals l.all).map fun total => .allow total each DAYS
def limitView (s : State) (l : Limit) : V :=
  <Card variant="outlined">
    <CardHeader title="Pay without your passkey, up to a limit" subheader={"This device can then pay up to that much a day, for " ++ DAYS.repr ++ " days. A day ends at midnight UTC. Your money stays where it is."}/>
    <CardContent><Stack spacing={2}>
      {amountField s.pay.currency.decimals "A day" l.day fun t => .limit (some { l with day := t })}
      {amountField s.pay.currency.decimals "In all" l.all (fun t => .limit (some { l with all := t })) "Left empty: as much as that is a day, every day"}
    </Stack></CardContent>
    <CardActions>
      <Button onClick={.limit none}>Back</Button>
      {match l.command s with
        | some c => <Button variant="contained" sendSheet={c} after={.pay (.sending "Pay without your passkey")}>Go on</Button>
        | none => <Button variant="contained" disabled>Go on</Button>}
    </CardActions>
  </Card>
def rightView (s : State) (r : Right) : V :=
  <ListItem><ListItemText primary={r.whose ++ ": " ++ s.pay.money r.each ++ " a day"} secondary={if r.live then s.pay.money r.left ++ " left today, " ++ s.pay.money r.rest ++ " in all, until " ++ r.until_ else "Over since " ++ r.until_}/>
    <Button size="small" sendSheet={Command.stop r.id} after={.pay (.sending "End paying without your passkey")}>End</Button></ListItem>
def devicesView (s : State) : V :=
  <Card variant="outlined">
    <CardHeader title="Without your passkey" subheader={if s.rights.isEmpty then "Each payment asks for your passkey. You can let this device make small ones by itself." else "Payments that fit go out at once."}/>
    <List>{.each s.rights (·.id) (rightView s)}</List>
    <CardActions><Button onClick={.limit (some {})}>Set a daily limit</Button></CardActions>
  </Card>
/-- What belongs below the screen for payments. Whose key signs is of no interest as long as there isn't enough, or nothing can be paid. -/
def below (s : State) (m : Model) : V := match m.pay.last, m.pay.step with
  | none, .home => <Container maxWidth="sm">{match m.limit with | some l => limitView s l | none => devicesView s}</Container>
  | none, .much _ => match Pay.typed s.pay.currency.decimals m.pay.typed with
    | some n => .when (s.pay.dispute.isNone && 0 < n && n ≤ s.pay.me.has) <Container maxWidth="sm"><Typography color="textSecondary">{if (s.fits n).isSome then "This goes out at once." else "Your passkey is asked for this."}</Typography></Container>
    | none => .nothing
  | _, _ => .nothing

def view (k : Known rules) (m : Model) : V :=
  .both ((Pay.view ⟨k.state.pay, k.me⟩ m.pay).map .pay .pay) (below k.state m)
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
  have p := Pay.silent ⟨k.state.pay, k.me⟩ m.pay
  have b : (below k.state m).links = [] ∧ (below k.state m).fetches = [] := by
    unfold below
    split
    · cases m.limit with
      | some l => dsimp only; unfold limitView; cases l.command k.state <;> simp [ui]
      | none => dsimp only; unfold devicesView; simp [ui, View.each, rightView]
    · cases Pay.typed k.state.pay.currency.decimals m.pay.typed with
      | some n => dsimp only [View.when]; split <;> simp [ui]
      | none => simp [ui]
    · simp [ui]
  exact ⟨List.append_eq_nil_iff.mpr ⟨(View.map_links _).trans p.1, b.1⟩, List.append_eq_nil_iff.mpr ⟨(View.map_fetches _).trans p.2, b.2⟩⟩
def promise : HistoryLaw rules := quiet rules
theorem keeps : app.KeepsHistory promise := silent.keeps

/-- **Pressing twice pays once**, and allows once. -/
theorem no_second {k : Known rules} {m : Model} {words : List String} {kind : PlaceKind} {c : Command} {after : Option Happens}
    (was : m.pay.last ≠ none) (did : (view k m).Did words (.send kind c after)) : False := by
  rcases did with ⟨did, _⟩ | ⟨did, _⟩
  · obtain ⟨o, d, e⟩ := View.map_did (v := Pay.view ⟨k.state.pay, k.me⟩ m.pay) did
    cases o <;> cases e
    exact Pay.no_second was d
  · cases h : m.pay.last with
    | none => exact was h
    | some l => simp [below, h, ui] at did

/-! It says something: what fits is the device's to sign, what doesn't is the passkey's, and a right for another device or that is over is no help. -/
section
private def bea : Pay.Person := { key := ⟨#[2]⟩, id := "02", name := "Bea", source := .directory, has := 0, final := 0 }
private def r : Right := ⟨"07", ⟨#[7]⟩, 50, 50, 200, true, true, "day"⟩
private def s (r : Right) (has : Nat := 100) : State := { pay := { me := { bea with key := ⟨#[1]⟩, has }, others := [bea], currency := ⟨"points", ⟨#[]⟩, "d", ⟨#[]⟩, 2⟩, own := ⟨⟨#[8]⟩, 760, true⟩ }, device := ⟨#[9]⟩, today := 3, rights := [r] }
example : [(s r).fits 50, (s r).fits 51, (s r 40).fits 50, (s { r with left := 4 }).fits 5, (s { r with here := false }).fits 5, (s { r with live := false }).fits 5].map (·.isSome)
    = [true, false, false, false, false, false] := by decide +kernel
example : [means (s r) ⟨"me", "en"⟩ (.pay ⟨⟨#[2]⟩, 50⟩), means (s r) ⟨"me", "en"⟩ (.allow 500 80 30), means (s r) ⟨"me", "en"⟩ (.stop "07")].map (·.isSome) = [true, true, true] := by decide +kernel
example : [means (s r) ⟨"me", "en"⟩ (.pay ⟨⟨#[2]⟩, 101⟩), means (s r) ⟨"me", "en"⟩ (.allow 79 80 30), means (s r) ⟨"me", "en"⟩ (.allow 1 0 30), means (s r) ⟨"me", "en"⟩ (.allow 1 1 0), means (s r) ⟨"me", "en"⟩ (.stop "08")].map (·.isSome)
    = [false, false, false, false, false] := by decide +kernel
example : [rules.refusal (s r) ⟨"me", "en"⟩ (.pay ⟨⟨#[2]⟩, 101⟩), rules.refusal (s r) ⟨"me", "en"⟩ (.allow 79 80 30), rules.refusal (s r) ⟨"me", "en"⟩ (.allow 1 0 30), rules.refusal (s r) ⟨"me", "en"⟩ (.pay ⟨⟨#[2]⟩, 50⟩)]
    = [some "You have 1.00 points", some "In all it has to be as much as on one day at least", some NOTHING, none] := by decide +kernel
end

end Pocket

/-- info: 'Pocket.device_reaches' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pocket.device_reaches

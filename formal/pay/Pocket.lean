import Pay
open Ui

/-!
# Paying small amounts at once, up to a limit (Spec 19 §4)

Somebody's money is their passkey's, and each payment of it is signed in the approval window. Out of it they can lay so much aside for one device, for some days (a `purse` of the
kit). A payment that fits is taken out of that and signed with the device's own key; every other goes on in the window. The limit is no word of this app: the ledger has no more in
that row, whatever the device signs (`device_reaches`). From any device with the passkey they can take it back, such as when one is lost.
-/

namespace Pocket
open ChronologLedger

/-- What lies on the ledger for a device. -/
structure Aside where
  /-- `row`, as a text. -/
  id : String
  row : ByteArray
  left : Nat
  /-- For the device that shows this. -/
  here : Bool
  /-- The last day on which the device can pay from it is not over. After that it is only the passkey's to take. -/
  live : Bool
  /-- The day on which it ends. -/
  until_ : String
structure State where
  /-- The passkey's money, and whom it can pay. -/
  pay : Pay.State
  /-- Who this device is on the ledger. -/
  device : ByteArray
  asides : List Aside

inductive Command
  | pay (p : Pay.Payment)
  /-- Lay aside for this device. -/
  | fill (much days : Nat)
  | back (id : String)

/-- What a payment comes out of without the passkey, if it fits anywhere. -/
def State.fits (s : State) (much : Nat) : Option Aside := s.asides.find? fun a => a.here && a.live && much ≤ a.left
def State.byId (s : State) (id : String) : Option Aside := s.asides.find? (·.id = id)
/-- What there is for a payment of so much. -/
def State.source (s : State) (much : Nat) : Pay.State := match s.fits much with
  | some a => { s.pay with me := { s.pay.me with has := max a.left s.pay.me.has } }
  | none => s.pay

-- ---- What it is on the ledger

def entry (s : State) (once : Digest32) (who : PrincipalId) (from_ : RowSource) (much : U256) (to : PrincipalId) (laid : Option Laying) : IntentBody :=
  { logId := s.pay.currency.logId, domainId := s.pay.currency.domainId, validUntilMs := (untilMinute once).map (· * 60000), once := ⟨who, once⟩, signers := [who],
    sources := [from_], takes := [⟨0, much, who, .one to, laid⟩] }
def Command.body (s : State) (once : Digest32) : Command → Option IntentBody
  | .pay p => if h : p.much < 2^256 then some (match s.fits p.much with
      | some a => entry s once s.device (.row a.row) ⟨p.much, h⟩ p.to none
      | none => Pay.Payment.body s.pay.at_ p.to ⟨p.much, h⟩ once) else none
  | .fill much days => if h : much < 2^256 then
      some (entry s once s.pay.me.key (.balance (s.pay.me.key, s.pay.currency.asset)) ⟨much, h⟩ s.pay.me.key
        (some ⟨{ by_ := some (placeOf s.device), pay := assetOf s.pay.currency.asset, until_ := 0, days }, none⟩))
    else none
  | .back id => (s.byId id).bind fun a => if h : a.left < 2^256 then some (entry s once s.pay.me.key (.row a.row) ⟨a.left, h⟩ s.pay.me.key none) else none
def Command.bytes (s : State) (c : Command) (once : Digest32) : Option ByteArray := (c.body s once).bind fun b => (encodeLedgerCbor (encodeIntentBody b)).toOption

-- ---- What the owner says of it

def Aside.whose (a : Aside) : String := if a.here then "This device" else "Another device"
def means (s : State) (me : String) : Command → Option Sentence
  | .pay p => Pay.means (s.source p.much) me p
  | .fill much days =>
      if s.pay.dispute.isNone && 0 < much && much ≤ s.pay.me.has && 0 < days && safeText s.pay.currency.name then
        some ⟨.sheet, "Pay without your passkey, up to a limit", [⟨"All that this device can pay", s.pay.money much⟩, ⟨"For so many days", days.repr⟩], some "Set it aside", "en"⟩
      else none
  | .back id => (s.byId id).map fun a =>
      ⟨.sheet, "Take back what was set aside", [⟨"How much", s.pay.money a.left⟩, ⟨"Who can pay with it now", a.whose⟩, ⟨"Its number", a.id⟩], some "Take it back", "en"⟩

def rules : Signed where
  State := State
  Command := Command
  means := means
  bytes := Command.bytes

private theorem source_same (s : State) (n : Nat) : (s.source n).others = s.pay.others ∧ (s.source n).currency = s.pay.currency := by
  unfold State.source; split <;> exact ⟨rfl, rfl⟩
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
    | fill | back =>
      obtain ⟨_, _, _, rfl, _⟩ := Pay.means_sound (me := me) hc
      simp only [rules, means] at hd
      first | (split at hd <;> simp at hd) | simp at hd
  | fill n k =>
    simp only [rules, means] at hc
    split at hc <;> cases hc
    cases d with
    | pay q => obtain ⟨_, _, _, e, _⟩ := Pay.means_sound (me := me) hd; simp at e
    | fill n' k' =>
      simp only [rules, means] at hd
      split at hd <;> simp at hd
      rw [money_inj hd.1, hd.2]
    | back => simp [rules, means] at hd
  | back i =>
    simp only [rules, means, Option.map_eq_some_iff] at hc
    obtain ⟨a, ha, rfl⟩ := hc
    cases d with
    | pay q => obtain ⟨_, _, _, e, _⟩ := Pay.means_sound (me := me) hd; simp at e
    | fill => simp only [rules, means] at hd; split at hd <;> simp at hd
    | back j =>
      simp only [rules, means, Option.map_eq_some_iff, Sentence.mk.injEq, List.cons.injEq, Field.mk.injEq, true_and, and_true] at hd
      obtain ⟨b, hb, _, _, e⟩ := hd
      have ia : a.id = i := by simpa using List.find?_some ha
      have ib : b.id = j := by simpa using List.find?_some hb
      rw [← ia, ← ib, e]

/-- **What the device's own key can do:** pay out of what was laid aside for it, and no more than there is. All else is the passkey's to sign. -/
theorem device_reaches {s : State} {c : Command} {once : Digest32} {b : IntentBody} (h : c.body s once = some b) :
    b.signers = [s.pay.me.key] ∨ ∃ a ∈ s.asides, a.here = true ∧ a.live = true ∧ ∃ (much : U256) (to : PrincipalId),
      much.val ≤ a.left ∧ b = entry s once s.device (.row a.row) much to none := by
  cases c with
  | pay p =>
    simp only [Command.body] at h
    split at h <;> cases h
    rename_i small
    split
    · rename_i a found
      have ok := List.find?_some found
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      exact .inr ⟨a, List.mem_of_find?_eq_some found, ok.1.1, ok.1.2, ⟨p.much, small⟩, p.to, ok.2, rfl⟩
    · exact .inl rfl
  | fill => simp only [Command.body] at h; split at h <;> cases h; exact .inl rfl
  | back =>
    simp only [Command.body, Option.bind_eq_some_iff] at h
    obtain ⟨a, _, h⟩ := h
    split at h <;> cases h; exact .inl rfl

/-- **There is enough for each payment** that has words, wherever it comes from. -/
theorem covered {s : State} {me : String} {p : Pay.Payment} {w : Sentence} (h : means s me (.pay p) = some w) :
    (∃ a, s.fits p.much = some a ∧ p.much ≤ a.left) ∨ (s.fits p.much = none ∧ p.much ≤ s.pay.me.has) := by
  obtain ⟨_, _, _, _, _, enough, _⟩ := Pay.means_sound (me := me) h
  cases found : s.fits p.much with
  | some a =>
    have ok := List.find?_some found
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact .inl ⟨a, rfl, ok.2⟩
  | none => exact .inr ⟨rfl, by simpa [State.source, found] using enough⟩

-- ---- What somebody has before them

structure Model where
  pay : Pay.Model := {}
  /-- What they typed for a limit. `none`: they aren't setting one. -/
  limit : Option String := none
inductive Happens
  | pay (e : Pay.Happens)
  | limit (typed : Option String)
abbrev V := View Happens Command
def DAYS : Nat := 30

/-- What the screen for payments goes by: on the one that asks how much, whatever that would come out of. -/
def State.seen (s : State) (m : Pay.Model) : Pay.State := match m.step with
  | .much _ => s.source ((Pay.typed m.typed).getD 0)
  | _ => s.pay

def limitView (s : State) (typed : String) : V :=
  <Card variant="outlined">
    <CardHeader title="Pay without your passkey, up to a limit" subheader={"What you set aside can be paid from this device for " ++ DAYS.repr ++ " days. It stays yours, and you can take it back."}/>
    <CardContent><TextField fullWidth label="Limit" value={typed} onChange={fun t => .limit (some t)}/></CardContent>
    <CardActions>
      <Button onClick={.limit none}>Back</Button>
      {match Pay.typed typed with
        | some n => <Button variant="contained" disabled={n == 0 || s.pay.me.has < n} sendSheet={Command.fill n DAYS} after={.pay (.sending ("Set aside " ++ s.pay.money n))}>Go on</Button>
        | none => <Button variant="contained" disabled>Go on</Button>}
    </CardActions>
  </Card>
def asidesView (s : State) : V :=
  <Card variant="outlined">
    <CardHeader title="Without your passkey" subheader={if s.asides.isEmpty then "Each payment asks for your passkey. You can set some aside for small ones." else "Payments that fit go out at once."}/>
    <List>{.each s.asides (·.id) fun a =>
      <ListItem><ListItemText primary={a.whose ++ ": " ++ s.pay.money a.left} secondary={if a.live then "Until " ++ a.until_ else "Over since " ++ a.until_}/>
        <Button size="small" sendSheet={Command.back a.id} after={.pay (.sending ("Take back " ++ s.pay.money a.left))}>Take back</Button></ListItem>}</List>
    <CardActions><Button onClick={.limit (some "")}>Set some aside</Button></CardActions>
  </Card>
/-- What belongs below the screen for payments. -/
def below (s : State) (m : Model) : V := match m.pay.last, m.pay.step with
  | none, .home => <Container maxWidth="sm">{match m.limit with | some typed => limitView s typed | none => asidesView s}</Container>
  | none, .much _ => match Pay.typed m.pay.typed with
    | some n => <Container maxWidth="sm"><Typography color="textSecondary">{if (s.fits n).isSome then "This goes out at once." else "Your passkey is asked for this."}</Typography></Container>
    | none => .nothing
  | _, _ => .nothing

def view (k : Known rules) (m : Model) : V :=
  .both ((Pay.view ⟨k.state.seen m.pay, k.me⟩ m.pay).map .pay .pay) (below k.state m)
def next (k : Known rules) (m : Model) : Happens → Model
  | .pay e => { pay := Pay.next ⟨k.state.pay, k.me⟩ m.pay e }
  | .limit typed => { m with limit := typed }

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
      | some t => dsimp only; unfold limitView; cases Pay.typed t <;> simp [ui]
      | none => dsimp only; unfold asidesView; simp [ui, View.each]
    · cases Pay.typed m.pay.typed <;> simp [ui]
    · simp [ui]
  exact ⟨List.append_eq_nil_iff.mpr ⟨(View.map_links _).trans p.1, b.1⟩, List.append_eq_nil_iff.mpr ⟨(View.map_fetches _).trans p.2, b.2⟩⟩
def promise : HistoryLaw rules := quiet rules
theorem keeps : app.KeepsHistory promise := silent.keeps

/-- **Pressing twice pays once**, and sets aside once. -/
theorem no_second {k : Known rules} {m : Model} {words : List String} {kind : PlaceKind} {c : Command} {after : Option Happens}
    (was : m.pay.last ≠ none) (did : (view k m).Did words (.send kind c after)) : False := by
  rcases did with ⟨did, _⟩ | ⟨did, _⟩
  · obtain ⟨o, d, e⟩ := View.map_did (v := Pay.view ⟨k.state.seen m.pay, k.me⟩ m.pay) did
    cases o <;> cases e
    exact Pay.no_second was d
  · cases h : m.pay.last with
    | none => exact was h
    | some l => simp [below, h, ui] at did

/-! It says something: what fits is the device's to sign, what doesn't is the passkey's, and one for another device or that is over is no help. -/
section
private def bea : Pay.Person := { key := ⟨#[2]⟩, id := "02", name := "Bea", source := .directory, has := 0, final := 0 }
private def s (a : Aside) : State := { pay := { me := { bea with key := ⟨#[1]⟩, has := 100 }, others := [bea], currency := ⟨"points", ⟨#[]⟩, "d", ⟨#[]⟩⟩ }, device := ⟨#[9]⟩, asides := [a] }
private def a : Aside := ⟨"07", ⟨#[7]⟩, 50, true, true, "day"⟩
private def signs (s : State) (n : Nat) : Option (List PrincipalId) := (Command.body s ⟨#[]⟩ (.pay ⟨⟨#[2]⟩, n⟩)).map (·.signers)
example : [signs (s a) 50, signs (s a) 51, signs (s { a with here := false }) 5, signs (s { a with live := false }) 5]
    = [some [⟨#[9]⟩], some [⟨#[1]⟩], some [⟨#[1]⟩], some [⟨#[1]⟩]] := by decide +kernel
example : ((means (s a) "me" (.pay ⟨⟨#[2]⟩, 50⟩)).isSome, (means (s a) "me" (.pay ⟨⟨#[2]⟩, 101⟩)).isSome, (means (s a) "me" (.fill 101 30)).isSome) = (true, false, false) := by decide +kernel
end

end Pocket

/-- info: 'Pocket.device_reaches' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pocket.device_reaches

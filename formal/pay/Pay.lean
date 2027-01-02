import Ui
import UiKit
import Finality
import Person
open Ui Finality
open UiKit (Plain Explained youHave NOTHING UNREADABLE amountField)

/-! # An app over a ledger: somebody's money, and paying others with it (Spec 19) -/

namespace Pay
open ChronologLedger

/-- An amount in words, with as many places after the point as its asset has (from shared `UiKit`). -/
abbrev amount := UiKit.amount
abbrev digit? := UiKit.digit?
abbrev typed := UiKit.typed
abbrev amount_inj := @UiKit.amount_inj
abbrev no_space := @UiKit.amount_no_space
abbrev cut := @UiKit.cut
abbrev amount_then := @UiKit.amount_then
abbrev amount_ends := @UiKit.amount_ends
abbrev after := @UiKit.after

-- ---- What the owner of a log fixes: state, payment bytes, and truthful `means` with name provenance

structure Person where
  /-- Who that is on the ledger. -/
  key : ByteArray
  /-- The same, as a text. -/
  id : String
  name : String
  /-- Who vouches for `name` (Spec 19 §2). -/
  source : NameSource
  has : Nat
  /-- What of it is final. -/
  final : Nat
/-- What somebody is called here: their name, and who says so. -/
def Person.shown (p : Person) : String := p.name ++ " (" ++ p.source.tag ++ ")"
/-- What is paid with: what it is called, and which asset of which ledger that is. -/
structure Currency where
  name : String
  logId : ByteArray
  domainId : String
  asset : ByteArray
  /-- How many places after the point its amounts have, as the asset was defined. -/
  decimals : Nat
/-- So much of it, in words. -/
def Currency.money (c : Currency) (n : Nat) : String := UiKit.amount c.decimals n ++ " " ++ c.name
structure State where
  /-- `key`: of whoever looks, and of everybody else, the principal of their key. What they have lies in the account of that (`Person.at_`). -/
  me : Person
  others : List Person
  currency : Currency
  own : _root_.Person.Own
  /-- Certified equivocation dispute from `LedgerSession.dispute()`, if any (Spec 18 S3). -/
  dispute : Option String := none
  /-- What is said of a change of the ledger's rules that is decided and waits, or that came too soon (Spec 12 §4). -/
  change : Option String := none
structure Payment where
  to : ByteArray
  much : Nat

/-- Where the money is: on which ledger, which asset, whose key, and under what program accounts are. -/
structure Where where
  logId : Digest32
  domainId : String
  asset : ResourceId
  me : PrincipalId
  own : _root_.Person.Own
def State.at_ (s : State) : Where := ⟨s.currency.logId, s.currency.domainId, s.currency.asset, s.me.key, s.own⟩

/-- One entry that their key signs. `by_`: whose word carries it out once. -/
def Where.entry (at_ : Where) (once : Digest32) (by_ : PrincipalId) (sources : List Source) (asks : List Ask) : Deal :=
  { logId := at_.logId, domainId := at_.domainId, validUntilMs := (untilMinute once).map (· * 60000), once := ⟨by_, once⟩, signers := [at_.me], sources, asks }

/-- What a payment tells their account: give it to that of whom it pays. -/
def paying (much : Nat) (payee : PrincipalId) : _root_.Person.Act := { gives := [⟨0, much, .account payee, false⟩] }
/-- The transition that a payment is: their account is asked to give it, and to nothing else (with kernel-enforced `maxGives`). -/
def Payment.deal (at_ : Where) (to : PrincipalId) (much : U256) (once : Digest32) : Option Deal :=
  (_root_.Person.at_ at_.own.program to).bind fun payee => (_root_.Person.told at_.own at_.me (paying much.val payee) [⟨at_.asset, payee⟩] (_root_.Person.capOf at_.asset much.val)).map fun (mine, ask) =>
    at_.entry once mine [.account (mine, at_.asset)] [ask]
/-- What a payment's transaction is made of. -/
theorem deal_parts {at_ : Where} {to : PrincipalId} {much : U256} {once : Digest32} {b : Deal} (h : Payment.deal at_ to much once = some b) :
    ∃ payee mine ask, _root_.Person.at_ at_.own.program to = some payee ∧ _root_.Person.told at_.own at_.me (paying much.val payee) [⟨at_.asset, payee⟩] (_root_.Person.capOf at_.asset much.val) = some (mine, ask) ∧
      b = at_.entry once mine [.account (mine, at_.asset)] [ask] := by
  simp only [Payment.deal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨payee, is, ⟨mine, ask⟩, told, rfl⟩ := h
  exact ⟨payee, mine, ask, is, told, rfl⟩
def Payment.bytes (at_ : Where) (p : Payment) (once : Digest32) : Option ByteArray :=
  if h : p.much < 2^256 then (deal at_ p.to ⟨p.much, h⟩ once).bind fun b => (encodeLedgerCbor (encodeDeal b)).toOption else none

def labelOf (s : State) (to : Person) (much : Nat) : String :=
  "Pay " ++ (amount s.currency.decimals much ++ " " ++ (s.currency.name ++ (" to " ++ to.shown)))

/-- Nobody else in `others` is called the same. What counts is all that can be read: somebody may well have " (directory)" in their name. -/
def State.only (s : State) (p : Person) : Bool := s.others.all fun q => decide (q.shown = p.shown → q.key = p.key)

/-- Owner's structured `means`: includes recipient name, provenance, exact amount, and currency; halts during an equivocation dispute (S3). -/
def means (s : State) (_ : Reader) (p : Payment) : Option Sentence :=
  if s.dispute.isSome then none
  else match s.others.find? (·.key == p.to) with
  | none => none
  | some who =>
      if 0 < p.much && p.much ≤ s.me.has && s.only who && safeText who.name && safeText s.currency.name then
        some ⟨.action, labelOf s who p.much, [], none⟩
      else none

/-- What somebody is told who is nowhere among those that can be paid. -/
def NOBODY : String := "Nobody here can be paid at that key"
/-- What they are told where two are called the same. -/
def NOT_ONLY : String := "Somebody else here is called just the same, so nobody could tell who gets it"
instance nobody_plain : Plain NOBODY := by unfold NOBODY; plain
instance notOnly_plain : Plain NOT_ONLY := by unfold NOT_ONLY; plain
/-- Why it can't be paid. -/
def why (s : State) (_ : Reader) (p : Payment) : String :=
  if s.dispute.isSome then IN_DISPUTE
  else match s.others.find? (·.key == p.to) with
  | none => NOBODY
  | some who =>
    if !s.only who then NOT_ONLY
    else if p.much = 0 then NOTHING
    else if p.much > s.me.has then youHave s.currency.decimals s.currency.name s.me.has
    else UNREADABLE
theorem why_plain (s : State) (me : Reader) (p : Payment) : Plain (why s me p) := by
  unfold why; plain_reasons

def rules : Signed where
  State := State
  Command := Payment
  means := means
  why s me p := some (why s me p)
  bytes s p once := p.bytes s.at_ once

/-- **Nobody has to guess:** beside each payment that can't be sent stands why. -/
theorem explained : Explained rules.toWorld := UiKit.explained rfl why_plain

/-- **S3 — Halted on dispute:** no payment passes the Guard while an equivocation dispute stands. -/
theorem halted_on_dispute : HaltedOnDispute rules.toWorld (·.dispute) (fun _ => true) := by
  intro s me p hd _
  simp [rules, means, hd]

/-- Any payment permitted by `means` has a uniquely named recipient in `others`, positive amount within balance, no active dispute, and exact title with name provenance. -/
theorem means_sound {s : State} {me : Reader} {p : Payment} {w : Sentence} (h : means s me p = some w) :
    ∃ who ∈ s.others, who.key = p.to ∧ w = ⟨.action, labelOf s who p.much, [], none⟩ ∧
      0 < p.much ∧ p.much ≤ s.me.has ∧ ∀ q ∈ s.others, q.shown = who.shown → q.key = who.key := by
  unfold means at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i who found
      split at h
      · rename_i ok; cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        have eqKey : who.key = p.to := by simpa using List.find?_some found
        refine ⟨who, List.mem_of_find?_eq_some found, eqKey, rfl, ok.1.1.1.1, ok.1.1.1.2, ?_⟩
        intro q hq e
        exact of_decide_eq_true (List.all_eq_true.mp ok.1.1.2 q hq) e
      · cases h

/-- **Same words, same payment:** what stands on the button says whom it pays, and how much. -/
theorem same_payment {s : State} {me : Reader} {p q : Payment} {w : Sentence} (hp : means s me p = some w) (hq : means s me q = some w) : p = q := by
  obtain ⟨a, _, ka, wa, _, _, only⟩ := means_sound (me := me) hp
  obtain ⟨b, hb, kb, wb, _⟩ := means_sound (me := me) hq
  have title := after ((Sentence.mk.injEq .. ▸ wa.symm.trans wb).2.1)
  have ⟨much, rest⟩ := amount_then title
  have key := only b hb (after (after rest)).symm
  obtain ⟨to, n⟩ := p; obtain ⟨to', n'⟩ := q
  simp only at ka kb much; subst much; subst ka; subst kb; rw [key]
/-- So the key signs the same bytes. -/
theorem same_effect : rules.SameEffect := fun _ me _ _ _ hp hq _ => by rw [same_payment (me := me) hp hq]

-- ---- What somebody has before them

inductive Stage | home | whom | much (to : String)
inductive Became | waiting | done | refused (why : String)
structure Last where
  what : String
  became : Became
structure Model where
  step : Stage := .home
  typed : String := ""
  /-- What was sent last, until they go on from there. -/
  last : Option Last := none
inductive Happens
  | go (s : Stage)
  | type (s : String)
  | sending (what : String)

/-- Whom they chose and how much they typed, as soon as both are there. Whether that can be paid is for `means` to say. -/
def offer (s : State) (to typed_ : String) : Option (Person × Nat) := match s.others.find? (·.id = to), typed s.currency.decimals typed_ with
  | some who, some n => some (who, n)
  | _, _ => none

abbrev V := View Happens Payment
def State.money (s : State) (n : Nat) : String := s.currency.money n
def provisionalText (s : State) : String := soFar (s.money s.me.final)
def settled (s : State) : String := if s.me.has = s.me.final then ALL_FINAL else provisionalText s

theorem provisionalText_ne_allFinal (s : State) : provisionalText s ≠ ALL_FINAL := soFar_not_final _

def homeView (s : State) : V :=
  <Stack spacing={2}>
    <Card variant="outlined">
      <CardContent>
        <Typography color="textSecondary">Your balance</Typography>
        <Typography variant="h4">{s.money s.me.has}</Typography>
        <Typography color="textSecondary">{settled s}</Typography>
      </CardContent>
      <CardActions><Button variant="contained" onClick={.go .whom}>Pay someone</Button></CardActions>
    </Card>
    <TableContainer><Table aria-label="Everyone">
      <TableHead><TableRow><TableCell>Name</TableCell><TableCell align="right">Balance</TableCell></TableRow></TableHead>
      <TableBody>{.each s.others (·.id) fun p =>
        <TableRow hover><TableCell><Button size="small" onClick={.go (.much p.id)}>{p.name}</Button></TableCell><TableCell align="right">{s.money p.has}</TableCell></TableRow>}</TableBody>
    </Table></TableContainer>
  </Stack>
def whomView (s : State) : V :=
  <Card variant="outlined">
    <CardHeader title="Whom do you want to pay?"/>
    <List>{.each s.others (·.id) fun p => <ListItemButton onClick={.go (.much p.id)}><ListItemText primary={p.name ++ " (" ++ p.source.tag ++ ")"} secondary={s.money p.has}/></ListItemButton>}</List>
    <CardActions><Button onClick={.go .home}>Back</Button></CardActions>
  </Card>
def muchView (s : State) (to typed_ : String) : V :=
  <Card variant="outlined">
    <CardHeader title="How much?" subheader={"You have " ++ s.money s.me.has}/>
    <CardContent>{amountField s.currency.decimals "Amount" typed_ .type (focus := true)}</CardContent>
    <CardActions>
      <Button onClick={.go .home}>Back</Button>
      {match offer s to typed_ with
        | some (who, n) => <Button variant="contained" send={Payment.mk who.key n} after={.sending (labelOf s who n)}>{labelOf s who n}</Button>
        | none => <Button variant="contained" disabled>Enter an amount</Button>}
    </CardActions>
  </Card>
def lastView (l : Last) : V :=
  <Card variant="outlined">
    <CardContent>{match l.became with
      | .waiting => <Alert severity="info"><AlertTitle>Sending</AlertTitle>{l.what}</Alert>
      | .done => <Alert severity="success"><AlertTitle>Done</AlertTitle>{l.what}</Alert>
      | .refused why => <Alert severity="error"><AlertTitle>{"Not done: " ++ l.what}</AlertTitle>{why}</Alert>}</CardContent>
    <CardActions><Button variant="contained" onClick={.go .home}>OK</Button></CardActions>
  </Card>

def view (k : Known rules) (m : Model) : V :=
  <Container maxWidth="sm" sx={{py: 3}}>
    {banners k.state.dispute k.state.change}
    <Typography variant="h5" gutterBottom>Money of {k.state.me.name}</Typography>
    {match m.last, m.step with
      | some l, _ => lastView l
      | none, .home => homeView k.state
      | none, .whom => whomView k.state
      | none, .much to => muchView k.state to m.typed}
  </Container>

def next (_ : Known rules) (m : Model) : Happens → Model
  | .go s => { step := s }
  | .type s => { m with typed := s }
  | .sending what => { last := some ⟨what, .waiting⟩ }

def app : App rules where
  Model := Model
  Happens := Happens
  start := {}
  next := next
  answered m _ why := { m with last := m.last.map fun l => { l with became := match why with | none => .done | some why => .refused why } }
  view := view

/-- Whole-history law: zero leaks (links/fetches); finality and dispute laws hold via `loud_dispute`, `halted_on_dispute`, `truthful_finality_home`. -/
def promise : HistoryLaw rules := quiet rules

theorem silent : app.Quiet := fun k m => by
  show (view k m).links = [] ∧ (view k m).fetches = []
  unfold view
  cases hlast : m.last with
  | some l =>
    unfold lastView; cases hb : l.became <;> simp [hb, ui]
  | none =>
    cases m.step with
    | home =>
      unfold homeView; simp [ui, View.each]
    | whom =>
      unfold whomView; simp [ui, View.each]
    | much to =>
      unfold muchView
      cases ho : offer k.state to m.typed <;> simp [ho, ui]

/-- Whatever the banners say can be read on every screen: nothing stands before it. -/
theorem banners_seen {k : Known rules} {m : Model} {t : String} (said : (banners k.state.dispute k.state.change : V).Says t) : (view k m).Says t := by
  have hnm : (match m.last, m.step with
      | some l, _ => lastView l
      | none, .home => homeView k.state
      | none, .whom => whomView k.state
      | none, .much to => muchView k.state to m.typed).hasModal = false := by
    cases m.last with
    | some l => dsimp only; unfold lastView; cases l.became <;> rfl
    | none =>
      cases m.step with
      | home =>
        dsimp only; unfold homeView
        have he := UiKit.hasModal_each_false k.state.others (·.id) (fun p =>
            (<TableRow hover><TableCell><Button size="small" onClick={.go (.much p.id)}>{p.name}</Button></TableCell><TableCell align="right">{k.state.money p.has}</TableCell></TableRow> : V)) (fun _ _ => rfl)
        simpa [View.hasModal] using he
      | whom =>
        dsimp only; unfold whomView
        have he := UiKit.hasModal_each_false k.state.others (·.id) (fun p =>
            (<ListItemButton onClick={.go (.much p.id)}><ListItemText primary={p.name ++ " (" ++ p.source.tag ++ ")"} secondary={k.state.money p.has}/></ListItemButton> : V)) (fun _ _ => rfl)
        simpa [View.hasModal] using he
      | much to =>
        dsimp only; unfold muchView; cases offer k.state to m.typed <;> rfl
  unfold view; simp [ui, said]; exact Or.inl hnm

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

/-- **S2 — Truthful finality on the home balance view:** whenever provisional balance differs from final, the exact final cut disclosure is unmasked on screen. -/
theorem truthful_finality_home (s : State) (hne : s.me.has ≠ s.me.final) :
    (homeView s).Says (provisionalText s) ∧ provisionalText s ≠ ALL_FINAL := by
  refine ⟨?_, provisionalText_ne_allFinal s⟩
  have he := UiKit.hasModal_each_false s.others (·.id) (fun p =>
      (<TableRow hover><TableCell><Button size="small" onClick={.go (.much p.id)}>{p.name}</Button></TableCell><TableCell align="right">{s.money p.has}</TableCell></TableRow> : V)) (fun _ _ => rfl)
  unfold homeView
  simp [settled, hne, ui, he]

/-- **The app keeps the whole-history law.** -/
theorem keeps : app.KeepsHistory promise := silent.keeps

/-- **Pressing twice pays once:** once a payment is in flight (`m.last ≠ none`), nothing on the screen sends another until they press OK and enter it anew. -/
theorem no_second {k : Known rules} {m : Model} {words : List String} {kind : PlaceKind} {p : Payment} {after : Option Happens}
    (was : m.last ≠ none) (did : (view k m).Did words (.send kind p after)) : False := by
  cases h : m.last with
  | none => exact was h
  | some l =>
    unfold view at did
    rw [h] at did
    unfold lastView at did
    cases hb : l.became <;> simp [hb, ui] at did

end Pay

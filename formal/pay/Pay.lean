import Ui
import Finality
import Person
import Std.Data.String.ToNat
open Ui Finality

/-! # An app over a ledger: somebody's money, and paying others with it (Spec 19) -/

namespace Pay
open ChronologLedger

/-- An amount in words, with two places after the point. -/
def amount (n : Nat) : String := (n / 100).repr ++ "." ++ (n / 10 % 10).repr ++ (n % 10).repr

def digit? (c : UInt8) : Option Nat := if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48) else none
/-- Reads an amount that somebody typed: `12`, `12.5` or `12.50`. Nothing else is one. 46 is the point. -/
def whole : List UInt8 → Nat → Option Nat
  | [], n => some (n * 100)
  | [46, a], n => (digit? a).map fun a => n * 100 + a * 10
  | [46, a, b], n => (digit? a).bind fun a => (digit? b).map fun b => n * 100 + a * 10 + b
  | c :: cs, n => (digit? c).bind fun d => whole cs (n * 10 + d)
def typed (s : String) : Option Nat := match s.toByteArray.data.toList with
  | [] | 46 :: _ => none
  | cs => whole cs 0

-- ---- Words that tell one amount from another

private theorem digit_one : ∀ d : Nat, d < 10 → d.repr.toList.length = 1 := by decide
/-- Two amounts that look the same are the same. -/
theorem amount_inj {a b : Nat} (h : amount a = amount b) : a = b := by
  have h := congrArg String.toList h
  simp only [amount, String.toList_append] at h
  obtain ⟨h, last⟩ := List.append_inj' h (by rw [digit_one _ (Nat.mod_lt _ (by decide)), digit_one _ (Nat.mod_lt _ (by decide))])
  obtain ⟨h, tenth⟩ := List.append_inj' h (by rw [digit_one _ (Nat.mod_lt _ (by decide)), digit_one _ (Nat.mod_lt _ (by decide))])
  obtain ⟨h, _⟩ := List.append_inj' h rfl
  have h := Nat.repr_injective (String.toList_injective h)
  have tenth := Nat.repr_injective (String.toList_injective tenth)
  have last := Nat.repr_injective (String.toList_injective last)
  omega

theorem no_space {n : Nat} : ' ' ∉ (amount n).toList := by
  have digits (n : Nat) : ' ' ∉ n.repr.toList := fun h => by
    rw [Nat.toList_repr] at h
    exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) h) (by decide)
  simp only [amount, String.toList_append, List.mem_append, not_or]
  exact ⟨⟨⟨digits _, by decide⟩, digits _⟩, digits _⟩

/-- A text up to its first space, and what comes after that. -/
theorem cut : ∀ {xs ys r t : List Char}, ' ' ∉ xs → ' ' ∉ ys → xs ++ ' ' :: r = ys ++ ' ' :: t → xs = ys ∧ r = t
  | [], [], _, _, _, _, h => by simpa using h
  | [], y :: _, _, _, _, hy, h => by simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; exact absurd (h.1 ▸ List.mem_cons_self) hy
  | x :: _, [], _, _, hx, _, h => by simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; exact absurd (h.1 ▸ List.mem_cons_self) hx
  | x :: xs, y :: ys, _, _, hx, hy, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    have ⟨e, r⟩ := cut (fun i => hx (List.mem_cons_of_mem _ i)) (fun i => hy (List.mem_cons_of_mem _ i)) h.2
    exact ⟨by rw [h.1, e], r⟩

/-- An amount, a space and more: both can be told from the whole. -/
theorem amount_then {a b : Nat} {s t : String} (h : amount a ++ " " ++ s = amount b ++ " " ++ t) : a = b ∧ s = t := by
  have h := congrArg String.toList h
  simp only [String.toList_append, List.append_assoc] at h
  have ⟨e, r⟩ : (amount a).toList = (amount b).toList ∧ s.toList = t.toList := cut no_space no_space (by simpa using h)
  exact ⟨amount_inj (String.toList_injective e), String.toList_injective r⟩

theorem after {p s t : String} (h : p ++ s = p ++ t) : s = t := by
  have h := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at h
  exact String.toList_injective (List.append_cancel_left h)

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
/-- The transition that a payment is: their account is asked to give it, and to nothing else. -/
def Payment.deal (at_ : Where) (to : PrincipalId) (much : U256) (once : Digest32) : Option Deal :=
  (_root_.Person.at_ at_.own.program to).bind fun payee => (_root_.Person.told at_.own at_.me (paying much.val payee) [⟨at_.asset, payee⟩]).map fun (mine, ask) =>
    at_.entry once mine [.account (mine, at_.asset)] [ask]
/-- What a payment's transaction is made of. -/
theorem deal_parts {at_ : Where} {to : PrincipalId} {much : U256} {once : Digest32} {b : Deal} (h : Payment.deal at_ to much once = some b) :
    ∃ payee mine ask, _root_.Person.at_ at_.own.program to = some payee ∧ _root_.Person.told at_.own at_.me (paying much.val payee) [⟨at_.asset, payee⟩] = some (mine, ask) ∧
      b = at_.entry once mine [.account (mine, at_.asset)] [ask] := by
  simp only [Payment.deal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨payee, is, ⟨mine, ask⟩, told, rfl⟩ := h
  exact ⟨payee, mine, ask, is, told, rfl⟩
def Payment.bytes (at_ : Where) (p : Payment) (once : Digest32) : Option ByteArray :=
  if h : p.much < 2^256 then (deal at_ p.to ⟨p.much, h⟩ once).bind fun b => (encodeLedgerCbor (encodeDeal b)).toOption else none

def labelOf (s : State) (to : Person) (much : Nat) : String :=
  "Pay " ++ (amount much ++ " " ++ (s.currency.name ++ (" to " ++ to.shown)))

/-- Nobody else in `others` is called the same. What counts is all that can be read: somebody may well have " (directory)" in their name. -/
def State.only (s : State) (p : Person) : Bool := s.others.all fun q => decide (q.shown = p.shown → q.key = p.key)

/-- Owner's structured `means`: includes recipient name, provenance, exact amount, and currency; halts during an equivocation dispute (S3). -/
def means (s : State) (_ : String) (p : Payment) : Option Sentence :=
  if s.dispute.isSome then none
  else match s.others.find? (·.key == p.to) with
  | none => none
  | some who =>
      if 0 < p.much && p.much ≤ s.me.has && s.only who && safeText who.name && safeText s.currency.name then
        some ⟨.action, labelOf s who p.much, [], none, "en"⟩
      else none

def rules : Signed where
  State := State
  Command := Payment
  means := means
  bytes s p once := p.bytes s.at_ once

/-- **S3 — Halted on dispute:** no payment passes the Guard while an equivocation dispute stands. -/
theorem halted_on_dispute : HaltedOnDispute rules.toWorld (·.dispute) (fun _ => true) := by
  intro s me p hd _
  simp [rules, means, hd]

/-- Any payment permitted by `means` has a uniquely named recipient in `others`, positive amount within balance, no active dispute, and exact title with name provenance. -/
theorem means_sound {s : State} {me : String} {p : Payment} {w : Sentence} (h : means s me p = some w) :
    ∃ who ∈ s.others, who.key = p.to ∧ w = ⟨.action, labelOf s who p.much, [], none, "en"⟩ ∧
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
theorem same_payment {s : State} {me : String} {p q : Payment} {w : Sentence} (hp : means s me p = some w) (hq : means s me q = some w) : p = q := by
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

/-- What a payment comes to: nothing, unless there is enough for it and it is plain who gets it. -/
def offer (s : State) (to typed_ : String) : Option (Person × Nat) := match s.others.find? (·.id = to), typed typed_ with
  | some who, some n => if 0 < n ∧ n ≤ s.me.has ∧ s.only who ∧ safeText who.name ∧ safeText s.currency.name then some (who, n) else none
  | _, _ => none

abbrev V := View Happens Payment
def State.money (s : State) (n : Nat) : String := amount n ++ " " ++ s.currency.name
def provisionalText (s : State) : String := s.money s.me.final ++ " of it is final so far"
def settled (s : State) : String := if s.me.has = s.me.final then ALL_FINAL else provisionalText s

theorem provisionalText_ne_allFinal (s : State) : provisionalText s ≠ ALL_FINAL := by
  intro eq
  have hl := congrArg String.length eq
  simp only [provisionalText, ALL_FINAL, String.length_append] at hl
  have h1 : (" of it is final so far").length = 22 := by decide
  have h2 : ("All of it is final").length = 18 := by decide
  omega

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
    <CardContent><TextField fullWidth autoFocus label="Amount" value={typed_} onChange={.type}/></CardContent>
    <CardActions>
      <Button onClick={.go .home}>Back</Button>
      {match offer s to typed_ with
        | some (who, n) => <Button variant="contained" send={Payment.mk who.key n} after={.sending (labelOf s who n)}>{labelOf s who n}</Button>
        | none => <Button variant="contained" disabled>Enter an amount that you have</Button>}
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
        have he : (View.each k.state.others (·.id) fun p =>
            (<TableRow hover><TableCell><Button size="small" onClick={.go (.much p.id)}>{p.name}</Button></TableCell><TableCell align="right">{k.state.money p.has}</TableCell></TableRow> : V)).hasModal = false := by
          induction k.state.others with | nil => rfl | cons x xs ih => simpa [View.each, View.all, View.hasModal] using ih
        simpa [View.hasModal] using he
      | whom =>
        dsimp only; unfold whomView
        have he : (View.each k.state.others (·.id) fun p =>
            (<ListItemButton onClick={.go (.much p.id)}><ListItemText primary={p.name ++ " (" ++ p.source.tag ++ ")"} secondary={k.state.money p.has}/></ListItemButton> : V)).hasModal = false := by
          induction k.state.others with | nil => rfl | cons x xs ih => simpa [View.each, View.all, View.hasModal] using ih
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
  have he : (View.each s.others (·.id) fun p =>
      (<TableRow hover><TableCell><Button size="small" onClick={.go (.much p.id)}>{p.name}</Button></TableCell><TableCell align="right">{s.money p.has}</TableCell></TableRow> : V)).hasModal = false := by
    induction s.others with | nil => rfl | cons x xs ih => simpa [View.each, View.all, View.hasModal] using ih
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

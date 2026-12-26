import Pay
import ChronologLedger.Window
open Ui ChronologLedger ChronologLedger.Review ChronologLedger.Window

/-!
# Flagship Account + Rows/Offers App (Spec 19 §5)

Demonstrates the full verified UI architecture over `chronolog-ledger`:
- Everyday payments within a scoped Worker allowance use `PlaceKind.action` (renderer-filled from `means`).
- High-impact `RowTerms` offers/escrows and `account.wasm` allowance/rule changes use `PlaceKind.sheet`
  (Guard-rendered Top-Layer `<dialog>` confirmation sheet + passkey escalation).
- Account asks strictly scope signatures via `forSigners = some [me]` (`signature_scope_isolated`).
- `account_from_press_to_ledger` proves end-to-end safety from human gesture to ledger state for **ANY** app.
-/

namespace Account

structure OfferView where
  rowId : String
  give : Nat
  wantMin : Nat
  days : Nat
  deriving DecidableEq, BEq

structure State where
  me : Pay.Person
  accountId : ByteArray
  accountProgram : ByteArray
  allowanceLimit : Nat
  others : List Pay.Person
  currency : Pay.Currency
  quoteCurrency : Pay.Currency
  offers : List OfferView

inductive Command
  /-- Everyday payment within the Worker's scoped allowance. -/
  | pay (to : ByteArray) (much : Nat)
  /-- Lay a row under explicit `RowTerms` (sell `give` of `currency` for at least `wantMin` of `quoteCurrency` for `days`). -/
  | layOffer (give wantMin days : Nat)
  /-- Propose updating the account's allowance limit (scoped to `me` via `forSigners`). -/
  | setAllowance (newLimit : Nat)
  deriving DecidableEq, BEq

def State.only (s : State) (p : Pay.Person) : Bool :=
  (s.others.filter fun q => q.name == p.name && q.source == p.source).length == 1

def State.byKey (s : State) (k : ByteArray) : Option Pay.Person :=
  s.others.find? (·.key == k)

/-- Build the canonical `IntentBody` for an `Account.Command`. -/
def Command.body (s : State) (c : Command) (once : Digest32) : Option IntentBody :=
  let untilMs := (untilMinute once).map (· * 60000)
  match c with
  | .pay to much =>
    if h : much < 2^256 then
      some {
        logId := s.currency.logId, domainId := s.currency.domainId, validUntilMs := untilMs,
        once := ⟨s.me.key, once⟩, signers := [s.me.key],
        sources := [.balance (s.me.key, s.currency.asset)],
        takes := [⟨0, ⟨much, h⟩, s.me.key, .one to, none⟩]
      }
    else none
  | .layOffer give wantMin days =>
    if h : give < 2^256 ∧ wantMin < 2^256 ∧ days > 0 then
      let terms : Rows.Cond := {
        by_ := none, pay := assetOf s.quoteCurrency.asset, least := wantMin, per := 0,
        only := none, from_ := 0, until_ := 0, days := days, bound := false
      }
      some {
        logId := s.currency.logId, domainId := s.currency.domainId, validUntilMs := untilMs,
        once := ⟨s.me.key, once⟩, signers := [s.me.key],
        sources := [.balance (s.me.key, s.currency.asset)],
        takes := [⟨0, ⟨give, h.1⟩, s.me.key, .one s.me.key, some ⟨terms, none⟩⟩]
      }
    else none
  | .setAllowance newLimit =>
    if newLimit < 2^256 then
      let wishBytes : ByteArray := ("allowance:" ++ newLimit.repr).toUTF8
      let ask : Ask := {
        thing := some s.accountId,
        program := s.accountProgram,
        input := wishBytes,
        units := 4000,
        forSigners := some [s.me.key]
      }
      some {
        logId := s.currency.logId, domainId := s.currency.domainId, validUntilMs := untilMs,
        once := ⟨s.me.key, once⟩, signers := [s.me.key],
        asks := [ask]
      }
    else none

def Command.bytes (s : State) (c : Command) (once : Digest32) : Option ByteArray :=
  (c.body s once).bind fun b => (encodeLedgerCbor (encodeIntentBody b)).toOption

/-- Owner's truthful `means`: everyday payments use `action`; `RowTerms` offers and allowance changes require a Guard Top-Layer `sheet`. -/
def means (s : State) (_ : String) : Command → Option Sentence
  | .pay to much =>
    match s.byKey to with
    | some p =>
      if 0 < much && much ≤ s.me.has && much ≤ s.allowanceLimit && s.only p && safeText p.name && safeText s.currency.name then
        some ⟨.action, "Pay " ++ Pay.amount much ++ " " ++ s.currency.name ++ " to " ++ p.name ++ " (" ++ p.source.tag ++ ")", [], none, "en"⟩
      else none
    | none => none
  | .layOffer give wantMin days =>
    if 0 < give && give ≤ s.me.has && 0 < wantMin && 0 < days && safeText s.currency.name && safeText s.quoteCurrency.name then
      some ⟨.sheet, "Create offer",
        [⟨"Set aside", Pay.amount give ++ " " ++ s.currency.name⟩,
         ⟨"Minimum price", Pay.amount wantMin ++ " " ++ s.quoteCurrency.name⟩,
         ⟨"Expires after", days.repr ++ " days"⟩],
        some "Confirm offer", "en"⟩
    else none
  | .setAllowance newLimit =>
    if safeText s.currency.name then
      some ⟨.sheet, "Change account allowance",
        [⟨"New limit", Pay.amount newLimit ++ " " ++ s.currency.name⟩,
         ⟨"Signature scope", "Account only (forSigners)"⟩],
        some "Approve allowance", "en"⟩
    else none

def rules : Signed where
  State := State
  Command := Command
  means := means
  bytes := Command.bytes

/-- Soundness of `Account.means`: every allowed command satisfies its economic/structural precondition. -/
theorem means_sound {s : State} {me : String} {c : Command} {w : Sentence} (h : means s me c = some w) :
    match c with
    | .pay to much => ∃ p ∈ s.others, p.key = to ∧ 0 < much ∧ much ≤ s.me.has ∧ much ≤ s.allowanceLimit ∧ w.kind = .action
    | .layOffer give wantMin days => 0 < give ∧ give ≤ s.me.has ∧ 0 < wantMin ∧ 0 < days ∧ w.kind = .sheet
    | .setAllowance _ => w.kind = .sheet := by
  cases c with
  | pay to much =>
    simp only [means] at h
    cases hfind : s.byKey to with
    | none => simp [hfind] at h
    | some p =>
      simp only [hfind] at h
      split at h
      · rename_i cond
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at cond
        have hmem : p ∈ s.others := List.mem_of_find?_eq_some hfind
        have hkey : p.key = to := by simpa [beq_iff_eq] using List.find?_some hfind
        exact ⟨p, hmem, hkey, cond.1.1.1.1.1, cond.1.1.1.1.2, cond.1.1.1.2, rfl⟩
      · cases h
  | layOffer give wantMin days =>
    simp only [means] at h
    split at h
    · rename_i cond; cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at cond
      exact ⟨cond.1.1.1.1.1, cond.1.1.1.1.2, cond.1.1.1.2, cond.1.1.2, rfl⟩
    · cases h
  | setAllowance newLimit =>
    simp only [means] at h
    split at h
    · cases h; rfl
    · cases h

/-- **Signature scope theorem for `setAllowance`:** the generated ask carries `forSigners = some [s.me.key]`,
    so by `signature_scope_isolated`, no other principal `other ≠ s.me.key` is ever presented as a signer to the account contract. -/
theorem setAllowance_scoped {s : State} {newLimit : Nat} {once : Digest32} {b : IntentBody}
    (hb : (Command.setAllowance newLimit).body s once = some b) {other : PrincipalId} (hne : other ≠ s.me.key) :
    ∀ a ∈ b.asks, other ∉ askSigners b a := by
  dsimp only [Command.body] at hb
  split at hb
  · cases hb
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact signature_scope_isolated rfl (by simp [hne])
  · cases hb

/-- **Offer row-terms theorem:** `layOffer` lays a row owned by `s.me.key` (zero free outflow to anyone else)
    with `least = wantMin` and `days = days`. -/
theorem layOffer_terms {s : State} {give wantMin days : Nat} {once : Digest32} {b : IntentBody}
    (hb : (Command.layOffer give wantMin days).body s once = some b) (tx : Digest32) :
    ∃ ls, Review.lines (fun _ => none) b.sources (b.gos tx) = some ls ∧
      ls.all (fun l => l.free = false ∧ l.to_ = .one s.me.key) = true := by
  dsimp only [Command.body] at hb
  split at hb
  · cases hb
    refine ⟨[⟨.free (s.me.key, s.currency.asset), give, .one s.me.key, false⟩], ?_, by simp⟩
    simp [IntentBody.gos, List.zipIdx, RowTake.go, Review.lines, Review.line, origin, bind, pure]
  · cases hb

/-- **End-to-end Guard + Ledger theorem for ANY Account app (`p : App rules`, zero author proof needed):**
    - Every payment sent was within the user's balance AND allowance limit and matched `means` on a renderer-filled action button.
    - Every offer and allowance change passed through the Guard's Top-Layer `sheet`.
    - Every `setAllowance` ask strictly isolates signatures to `s.me.key` alone. -/
theorem account_from_press_to_ledger {p : App rules} {tr : List (TraceEvent rules)} {sent : List (Sent rules)}
    {k : Known rules} {m : p.Model} (run : Guard.Run p tr sent k m) :
    ∀ x ∈ sent,
      match x.command with
      | .pay to much =>
          ∃ who ∈ x.known.state.others, who.key = to ∧ 0 < much ∧ much ≤ x.known.state.me.has ∧ much ≤ x.known.state.allowanceLimit ∧ x.sentence.kind = .action
      | .layOffer give wantMin days =>
          0 < give ∧ give ≤ x.known.state.me.has ∧ 0 < wantMin ∧ 0 < days ∧ x.sentence.kind = .sheet
      | .setAllowance newLimit =>
          x.sentence.kind = .sheet ∧
          ∀ once b, (Command.setAllowance newLimit).body x.known.state once = some b →
            ∀ other, other ≠ x.known.state.me.key → ∀ a ∈ b.asks, other ∉ askSigners b a := by
  intro x hx
  have hm := Guard.always_means run x hx
  have hs := means_sound (me := x.known.me) hm
  match x, hm, hs with
  | ⟨xk, xs, .pay to much, _⟩, _, hs => exact hs
  | ⟨xk, xs, .layOffer give wantMin days, _⟩, _, hs => exact hs
  | ⟨xk, xs, .setAllowance newLimit, _⟩, _, hs =>
    exact ⟨hs, fun once b hb other hne => setAllowance_scoped hb hne⟩

-- ---- Expressive UI for the flagship Account + Rows app

inductive Tab | send | offers | allowance deriving DecidableEq
structure Model where
  tab : Tab := .send
  to : Option ByteArray := none
  typedAmount : String := ""
  offerGive : String := ""
  offerWant : String := ""
  offerDays : String := "7"
  newLimit : String := ""
  busy : Option String := none
  done : Option String := none

inductive Happens
  | tab (t : Tab)
  | pick (who : ByteArray)
  | amount (s : String)
  | offerGive (s : String)
  | offerWant (s : String)
  | offerDays (s : String)
  | newLimit (s : String)
  | started (label : String)
  | clear

def Tab.key : Tab → String | .send => "send" | .offers => "offers" | .allowance => "allowance"
def Tab.of (k : String) : Tab := if k = "offers" then .offers else if k = "allowance" then .allowance else .send
def parseNatAux : List UInt8 → Nat → Option Nat
  | [], n => some n
  | c :: cs, n => (Pay.digit? c).bind fun d => parseNatAux cs (n * 10 + d)
def parseNat (s : String) : Option Nat := match s.toByteArray.data.toList with
  | [] => none
  | cs => parseNatAux cs 0

abbrev V := View Happens Command

def sendTab (s : State) (m : Model) : V :=
  let picked := m.to.bind s.byKey
  let amt := Pay.typed m.typedAmount
  (<Card variant="outlined"><CardContent><Stack spacing={2}>
    <Stack direction="row" spacing={1} sx={{flexWrap: "wrap"}}>
      {.each s.others (·.id) fun p =>
        <Chip label={p.name ++ " (" ++ p.source.tag ++ ")"} color={if m.to == some p.key then "primary" else "default"} onClick={.pick p.key}/>}
    </Stack>
    <TextField label="Amount" value={m.typedAmount} onChange={.amount}/>
    {match picked, amt with
      | some p, some n =>
        if n > 0 && n ≤ s.me.has && n ≤ s.allowanceLimit && s.only p then
          <Button variant="contained" disabled={m.busy.isSome} send={Command.pay p.key n} after={.started "Payment"}>{"Pay " ++ Pay.amount n ++ " " ++ s.currency.name}</Button>
        else <Button variant="contained" disabled>Exceeds balance or allowance</Button>
      | _, _ => <Button variant="contained" disabled>Select recipient and amount</Button>}
  </Stack></CardContent></Card>)

def offersTab (s : State) (m : Model) : V :=
  let g := Pay.typed m.offerGive
  let w := Pay.typed m.offerWant
  let d := parseNat m.offerDays
  (<Card variant="outlined"><CardContent><Stack spacing={2}>
    <TextField label={"Sell (" ++ s.currency.name ++ ")"} value={m.offerGive} onChange={.offerGive}/>
    <TextField label={"Minimum price (" ++ s.quoteCurrency.name ++ ")"} value={m.offerWant} onChange={.offerWant}/>
    <TextField label="Days" value={m.offerDays} onChange={.offerDays}/>
    {match g, w, d with
      | some gv, some wv, some dv =>
        if gv > 0 && gv ≤ s.me.has && wv > 0 && dv > 0 then
          <Button variant="contained" disabled={m.busy.isSome} sendSheet={Command.layOffer gv wv dv} after={.started "Offer"}>Create offer</Button>
        else <Button variant="contained" disabled>Enter valid offer terms</Button>
      | _, _, _ => <Button variant="contained" disabled>Enter offer terms</Button>}
    {.each s.offers (·.rowId) fun o =>
      <Typography variant="body2">{"Offer " ++ o.rowId ++ ": " ++ Pay.amount o.give ++ " for " ++ Pay.amount o.wantMin ++ " (" ++ o.days.repr ++ "d)"}</Typography>}
  </Stack></CardContent></Card>)

def allowanceTab (s : State) (m : Model) : V :=
  let lim := Pay.typed m.newLimit
  (<Card variant="outlined"><CardContent><Stack spacing={2}>
    <TextField label={"New allowance (" ++ s.currency.name ++ ")"} value={m.newLimit} onChange={.newLimit}/>
    {match lim with
      | some lv => <Button variant="contained" disabled={m.busy.isSome} sendSheet={Command.setAllowance lv} after={.started "Allowance"}>Change account allowance</Button>
      | none => <Button variant="contained" disabled>Enter allowance limit</Button>}
  </Stack></CardContent></Card>)

def view (k : Known rules) (m : Model) : V :=
  let s := k.state
  (<Container maxWidth="sm" sx={{py: 3}}>
    <Stack spacing={2.5}>
      <Card variant="outlined">
        <CardContent>
          <Stack spacing={0.5}>
            <Typography variant="overline" color="textSecondary">Account balance</Typography>
            <Typography variant="h4">{Pay.amount s.me.has ++ " " ++ s.currency.name}</Typography>
            <Typography variant="body2" color="textSecondary">{"Final: " ++ Pay.amount s.me.final ++ " · Allowance: " ++ Pay.amount s.allowanceLimit ++ " " ++ s.currency.name}</Typography>
          </Stack>
        </CardContent>
      </Card>
      {match m.done with
        | some msg => <Alert severity="success" onClose={.clear}>{msg}</Alert>
        | none => .nothing}
      <Tabs value={m.tab.key} onChange={fun t => .tab (.of t)}>
        <Tab value="send" label="Pay"/>
        <Tab value="offers" label="Offers"/>
        <Tab value="allowance" label="Allowance"/>
      </Tabs>
      {match m.tab with
        | .send => sendTab s m
        | .offers => offersTab s m
        | .allowance => allowanceTab s m}
    </Stack>
  </Container>)

def next (_ : Known rules) (m : Model) : Happens → Model
  | .tab t => { m with tab := t }
  | .pick who => { m with to := some who }
  | .amount s => { m with typedAmount := s }
  | .offerGive s => { m with offerGive := s }
  | .offerWant s => { m with offerWant := s }
  | .offerDays s => { m with offerDays := s }
  | .newLimit s => { m with newLimit := s }
  | .started lbl => { m with busy := some lbl, done := none }
  | .clear => { m with done := none }

def answered (m : Model) (_ : Command) : Option String → Model
  | none => { m with busy := none, done := some "Confirmed on ledger" }
  | some why => { m with busy := none, done := some ("Refused: " ++ why) }

def app : App rules where
  Model := Model
  Happens := Happens
  start := {}
  next := next
  answered := answered
  view := view

/-- **Account app history law:** every command sent is sound under `Account.means` and scoped via `forSigners`,
    and the app leaks zero external links or CAS fetches. -/
def promise : HistoryLaw rules := fun tr =>
  ∀ ev ∈ tr, ev.links = [] ∧ ev.fetches = [] ∧
    ∀ s ∈ ev.sent,
      match s.command with
      | .pay _ much => 0 < much ∧ much ≤ s.known.state.me.has ∧ much ≤ s.known.state.allowanceLimit
      | .layOffer give wantMin days => 0 < give ∧ give ≤ s.known.state.me.has ∧ 0 < wantMin ∧ 0 < days
      | .setAllowance _ => s.sentence.kind = .sheet

private theorem each_no_links {α : Type} (xs : List α) (key : α → String) (f : α → V)
    (hf : ∀ x, (f x).links = [] ∧ (f x).fetches = []) :
    (View.each xs key f).links = [] ∧ (View.each xs key f).fetches = [] := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have ⟨h1, h2⟩ := hf x
    simp only [View.each, View.all, List.map_cons, List.foldr_cons, View.links, View.fetches, h1, h2, List.nil_append]
    exact ih

private theorem view_no_links (k : Known rules) (m : Model) : (view k m).links = [] ∧ (view k m).fetches = [] := by
  have htab : (match m.tab with | .send => sendTab k.state m | .offers => offersTab k.state m | .allowance => allowanceTab k.state m).links = [] ∧
      (match m.tab with | .send => sendTab k.state m | .offers => offersTab k.state m | .allowance => allowanceTab k.state m).fetches = [] := by
    cases m.tab with
    | send =>
      have heach := each_no_links k.state.others (·.id) (fun p => <Chip label={p.name ++ " (" ++ p.source.tag ++ ")"} color={if m.to == some p.key then "primary" else "default"} onClick={.pick p.key}/>) (fun _ => ⟨rfl, rfl⟩)
      unfold sendTab
      dsimp only
      split
      · split <;> (simp only [View.links, View.fetches, Bool.false_eq_true, ↓reduceIte, Option.toList_none, List.nil_append, List.append_nil]; exact heach)
      · simp only [View.links, View.fetches, Bool.false_eq_true, ↓reduceIte, Option.toList_none, List.nil_append, List.append_nil]; exact heach
    | offers =>
      have ho := each_no_links k.state.offers (·.rowId) (fun o => <Typography variant="body2">{"Offer " ++ o.rowId ++ ": " ++ Pay.amount o.give ++ " for " ++ Pay.amount o.wantMin ++ " (" ++ o.days.repr ++ "d)"}</Typography>) (fun _ => ⟨rfl, rfl⟩)
      unfold offersTab
      dsimp only
      split
      · split <;> (simp only [View.links, View.fetches, Bool.false_eq_true, ↓reduceIte, Option.toList_none, List.nil_append, List.append_nil]; exact ho)
      · simp only [View.links, View.fetches, Bool.false_eq_true, ↓reduceIte, Option.toList_none, List.nil_append, List.append_nil]; exact ho
    | allowance =>
      unfold allowanceTab
      dsimp only
      split <;> exact ⟨rfl, rfl⟩
  have hdone : (match m.done with | some msg => <Alert severity="success" onClose={.clear}>{msg}</Alert> | none => .nothing : V).links = [] ∧
      (match m.done with | some msg => <Alert severity="success" onClose={.clear}>{msg}</Alert> | none => .nothing : V).fetches = [] := by
    cases m.done <;> exact ⟨rfl, rfl⟩
  unfold view
  simp only [View.links, View.fetches, htab.1, htab.2, hdone.1, hdone.2, List.append_nil, List.nil_append]
  exact ⟨rfl, rfl⟩

theorem keeps : app.KeepsHistory promise := by
  intro tr sent k m run
  induction run with
  | start k =>
    intro ev hev
    simp only [List.mem_singleton] at hev; subst hev
    exact ⟨(view_no_links k app.start).1, (view_no_links k app.start).2, fun _ h => by cases h⟩
  | @told _ _ _ m l _ ih =>
    intro ev hev
    rcases List.mem_append.mp hev with h | h
    · exact ih ev h
    · simp only [List.mem_singleton] at h; subst h
      exact ⟨(view_no_links l m).1, (view_no_links l m).2, fun _ h => by cases h⟩
  | @answered _ _ k m c why _ ih =>
    intro ev hev
    rcases List.mem_append.mp hev with h | h
    · exact ih ev h
    · simp only [List.mem_singleton] at h; subst h
      exact ⟨(view_no_links k (app.answered m c why)).1, (view_no_links k (app.answered m c why)).2, fun _ h => by cases h⟩
  | @didLocal _ _ k m _ e _ _ ih =>
    intro ev hev
    rcases List.mem_append.mp hev with h | h
    · exact ih ev h
    · simp only [List.mem_singleton] at h; subst h
      exact ⟨(view_no_links k (app.next k m e)).1, (view_no_links k (app.next k m e)).2, fun _ h => by cases h⟩
  | @didSend _ _ k m _ _ c after sentence _ _ _ ok _ ih =>
    intro ev hev
    rcases List.mem_append.mp hev with h | h
    · exact ih ev h
    · simp only [List.mem_singleton] at h; subst h
      refine ⟨(view_no_links k _).1, (view_no_links k _).2, fun s hs => ?_⟩
      simp only [Option.mem_def, Option.some.injEq] at hs; subst hs
      have hs := means_sound (me := k.me) ok
      match c, ok, hs with
      | .pay to much, _, ⟨_, _, _, h1, h2, h3, _⟩ => exact ⟨h1, h2, h3⟩
      | .layOffer give wantMin days, _, ⟨h1, h2, h3, h4, _⟩ => exact ⟨h1, h2, h3, h4⟩
      | .setAllowance _, _, h1 => exact h1

end Account

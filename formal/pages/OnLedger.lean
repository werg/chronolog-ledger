import Money
import ChronologLedger.Window

/-!
# From a press to what the ledger does

`Page.only_as_it_said` says when a page sends something: only at a press on a button that says so. Here is what that comes to. `Device.does` is what runs beside the key: it
makes the payment on the button into one transition, `Payment.body`, and hands the key the bytes of that. The ledger carries out just that payment or nothing, at most
once, and nothing else can take anything from the same key.
-/

namespace Money
open Page ChronologLedger ChronologLedger.Window ChronologLedger.Review

/-- Where the money is: on which ledger, which asset, and whose. -/
structure Where where
  logId : Digest32
  domainId : String
  asset : ResourceId
  me : PrincipalId

/-- What a page shows and what it pays with are the same money. -/
def Ledger.at_ (l : Ledger) : Where := ⟨l.currency.logId, l.currency.domainId, l.currency.asset, l.me.key⟩

/-- A payment that was sent, with what makes it one: two presses are two payments, and one that is tried again is the same. -/
structure Payment where
  pay : Pay
  much : U256
  same : much.val = pay.much
  once : Digest32

/-- The transition that a payment is. There is nothing in it but the payment. -/
def Payment.body (at_ : Where) (p : Payment) : IntentBody :=
  { logId := at_.logId, domainId := at_.domainId, validUntilMs := (untilMinute p.once).map (· * 60000), once := ⟨at_.me, p.once⟩, signers := [at_.me],
    sources := [.balance (at_.me, at_.asset)], takes := [⟨0, p.much, at_.me, .one p.pay.to.key, none⟩] }

def Payment.line (at_ : Where) (p : Payment) : Line := ⟨.free (at_.me, at_.asset), p.pay.much, .one p.pay.to.key, true⟩

theorem Payment.lines_ (at_ : Where) (p : Payment) (tx : Digest32) : lines (fun _ => none) (p.body at_).sources ((p.body at_).gos tx) = some [p.line at_] := by
  simp only [Payment.body, IntentBody.gos, List.zipIdx, List.map, RowTake.go, lines, List.mapM_cons, List.mapM_nil, Review.line, origin, List.getElem?_cons_zero, Option.bind_some,
    Option.map_some, Option.map_none, Option.isNone_none, Payment.line, p.same, bind, pure]

variable {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}

/-- **The ledger does what stood on the button.** If it carries the payment out, that much goes from the one to the other, and no other balance changes. -/
theorem does_just_that (h : transition c s tx = .accepted a) (good : Good s) {at_ : Where} {p : Payment} (is : tx.body = p.body at_) (k : AccountKey) :
    balanceOf a.next.accounts k + (if k = (at_.me, at_.asset) then p.pay.much else 0) = balanceOf s.accounts k + (if k = (p.pay.to.key, at_.asset) then p.pay.much else 0) := by
  -- Nothing is asked, so nothing answers
  have quiet : a.heard.flatMap (·.takes) = [] := by
    have st := accepted_stages h
    have things := (read_ok st.readOk).things
    rw [is] at things
    have none_ : a.loaded.things = [] := by simpa [Payment.body, collect] using things.symm
    have len := (ask_ok st).2.1
    rw [none_] at len
    rw [List.eq_nil_of_length_eq_zero len]; rfl
  have shown := p.lines_ at_ a.prepared.id
  rw [← is] at shown
  have all := just_what_was_shown h good (look := fun _ => none) (fun _ _ e => by cases e) shown (ms := []) (by rw [quiet]; rfl) k
  obtain ⟨who, r⟩ := k
  simp only [List.append_nil, arrives, leaves, Payment.line, List.map, List.sum_cons, List.sum_nil, Nat.add_zero, Origin.what, true_and, Origin.free.injEq, Dest.one.injEq, Prod.mk.injEq] at all ⊢
  have e1 : (at_.me = who ∧ at_.asset = r) = (who = at_.me ∧ r = at_.asset) := by simp only [eq_comm]
  have e2 : (p.pay.to.key = who ∧ at_.asset = r) = (who = p.pay.to.key ∧ r = at_.asset) := by simp only [eq_comm]
  simp only [e1, e2] at all
  exact all.symm

/-- If it is refused, nothing changes at all. -/
theorem or_nothing {code : String} {stage fuel : Nat} (h : transition c s tx = .rejected code stage fuel) : (transition c s tx).state s = s := by rw [h]; rfl

-- ---- What runs beside the key

/-- What the key is handed: the bytes of one payment's transition. -/
structure Handed where
  at_ : Where
  payment : Payment
  bytes : ByteArray
  are : encodeLedgerCbor (encodeIntentBody (payment.body at_)) = .ok bytes

/-- Nothing, if there are no such bytes: then nothing is signed either. -/
def hand (l : Ledger) (r : Pay) (once : Digest32) : Option Handed :=
  if h : r.much < 2^256 then
    let p : Payment := ⟨r, ⟨r.much, h⟩, rfl, once⟩
    match are : encodeLedgerCbor (encodeIntentBody (p.body l.at_)) with
    | .ok bytes => some ⟨l.at_, p, bytes, are⟩
    | .error _ => none
  else none

/-- One step of the device: what somebody did on the page, with a new `once` in case it sends something. -/
def Device.does (p : Page money) (x : p.Now) (e : Effect money.Sends p.Happens) (once : Digest32) : p.Now × Option Handed :=
  ((p.does x e).1, (p.does x e).2.bind fun r => hand x.state r once)

/-- Any time that somebody spends with a page on a device: what was sent, each with the moment before it, and what the key was handed. -/
inductive Device.Run (p : Page money) : p.Now → List (p.Now × Pay) → List Handed → p.Now → Prop
  | start (l : Ledger) : Run p (p.begins l) [] [] (p.begins l)
  | told {a sent made b} (l : Ledger) : Run p a sent made b → Run p a sent made (b.told l)
  | done {a sent made b e} (once : Digest32) : Run p a sent made b → b.doc.Done e →
      Run p a (sent ++ ((p.does b e).2.map fun r : Pay => (b, r)).toList) (made ++ (Device.does p b e once).2.toList) (Device.does p b e once).1

theorem Device.Run.page {p : Page money} {a b : p.Now} {sent : List (p.Now × Pay)} {made : List Handed} (h : Device.Run p a sent made b) : p.Run a sent b := by
  induction h with
  | start l => exact .start (w := money) l
  | told l _ ih => exact ih.told (w := money) l
  | done once _ how ih => exact ih.done how

/-- What the key is handed is what was sent, from the account that the page showed then. -/
theorem Device.Run.made {p : Page money} {a b : p.Now} {sent : List (p.Now × Pay)} {made : List Handed} (h : Device.Run p a sent made b) :
    (made.map fun y => (y.at_, y.payment.pay)).Sublist (sent.map fun z => (Ledger.at_ z.1.state, z.2)) := by
  induction h with
  | start l => exact .slnil
  | told l _ ih => exact ih
  | @done a sent made b e once _ _ ih =>
    simp only [List.map_append]
    refine ih.append ?_
    simp only [Device.does]
    cases (p.does b e).2 with
    | none => exact .slnil
    | some r =>
      simp only [Option.bind_some, hand]
      split
      · split
        · exact .refl _
        · exact List.nil_sublist _
      · exact List.nil_sublist _

def nameOf (bytes : ByteArray) : Digest32 := prefixedHash "chronolog-ledger/tx/v2" bytes
theorem Handed.name (h : Handed) : txId (h.payment.body h.at_) = .ok (nameOf h.bytes) := by
  simp only [txId, prefixedCbor, h.are, Except.map, nameOf]

/-- **All that is asked of the key**: it signs what it is handed, `made`, and nothing else. -/
structure OnlyHanded (me : PrincipalId) (made : List Handed) (txs : List Step) : Prop where
  signs : ∀ x ∈ txs, Used me x → ∃ y ∈ made, nameOf y.bytes = x.did.prepared.id
  /-- None of the transitions has the name of another, and the key is no thing's name. -/
  apart : ∀ x ∈ txs, ∀ y ∈ made, nameOf y.bytes = x.did.prepared.id → y.payment.body y.at_ = x.tx.body
  key : ∀ x ∈ txs, me ∉ x.did.loaded.things.map (·.id)

theorem sum_of_fewer {α : Type} (f : α → Nat) {xs ys : List α} (h : xs.Sublist ys) : (xs.map f).sum ≤ (ys.map f).sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega

/-- What a payment takes from an account. -/
def Pay.from_ (p : Pay) (at_ : Where) (k : AccountKey) : Nat := if (at_.me, at_.asset) = k then p.much else 0

/-- **From the press to the ledger.** Whatever page it is, whatever somebody typed and pressed there, and whatever anybody else did on the ledger meanwhile:
    what leaves an account of theirs is at most the sum of the payments from it that they pressed. For each of these there was a button in the document then, with just this
    payment in words on it, which they had enough for as far as the device knew, and nobody else there had that name. -/
theorem from_press_to_ledger {p : Page money} {x y : p.Now} {sent : List (p.Now × Pay)} {made : List Handed} (used : Device.Run p x sent made y) {me : PrincipalId} {txs : List Step}
    {t : LedgerState} {ms : Nat} (history : ChronologLedger.Run s txs t) (good : Good s) (timely : Timely s ms) (forward : Forward ms txs) (only : OnlyHanded me made txs) :
    (∀ asset, balanceOf s.accounts (me, asset) ≤ balanceOf t.accounts (me, asset) + (sent.map fun z => z.2.from_ (Ledger.at_ z.1.state) (me, asset)).sum) ∧
    ∀ z ∈ sent, ∃ act, z.1.doc.Has (.el .button [.class_ "send"] (.click (.sends (act, z.2))) (.text (words z.1.state z.2))) ∧
      z.2.to ∈ z.1.state.others ∧ z.2.much ≤ z.1.state.me.has ∧ ∀ q ∈ z.1.state.others, q.name = z.2.to.name → q.id = z.2.to.id := by
  refine ⟨fun asset => ?_, fun z m => ?_⟩
  · let yes : List Window.Yes := made.map fun h => ⟨nameOf h.bytes, h.payment.body h.at_, fun _ => none, [h.payment.line h.at_]⟩
    have window : OnlyWindow me yes txs := by
      refine ⟨fun v hv => ?_, fun z hz u => ?_, fun z hz v hv e => ?_, only.key⟩
      · obtain ⟨h, _, rfl⟩ := List.mem_map.mp hv
        exact ⟨h.name, h.payment.lines_ h.at_ _⟩
      · obtain ⟨h, hh, e⟩ := only.signs z hz u
        exact ⟨_, List.mem_map.mpr ⟨h, hh, rfl⟩, e⟩
      · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hv
        exact only.apart z hz h hh e
    have most := never_more_than_shown asset history good timely forward window
    have sums : (yes.map fun v => leaves (me, asset) v.lines).sum ≤ (sent.map fun z => z.2.from_ (Ledger.at_ z.1.state) (me, asset)).sum := by
      have fewer := sum_of_fewer (fun q : Where × Pay => q.2.from_ q.1 (me, asset)) used.made
      simp only [List.map_map] at fewer
      refine Nat.le_trans (Nat.le_of_eq ?_) fewer
      simp only [yes, List.map_map]
      congr 1
      exact List.map_congr_left fun h _ => by simp [leaves, Payment.line, Pay.from_]
    omega
  · obtain ⟨act, button, can⟩ := only_as_it_said used.page z m
    obtain ⟨who, -, much, name⟩ := can_be_done can
    exact ⟨act, button, List.mem_of_find?_eq_some who, much, fun q hq e => by have := List.all_eq_true.mp name q hq; simpa [e] using this⟩

end Money

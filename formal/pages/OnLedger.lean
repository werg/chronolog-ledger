import Money
import ChronologLedger.Window

/-!
# From a press to what the ledger does

`Page.only_as_it_said` says when a page sends something: only at a press on a button that says so. Here is what that comes to. The payment on the button becomes one
transition, `Payment.body`. The ledger carries out just that payment or nothing, at most once, and nothing else can take anything from the same key.
-/

namespace Money
open Page ChronologLedger ChronologLedger.Window ChronologLedger.Review

/-- Where the money is: on which ledger, which asset, and whose. -/
structure Where where
  logId : Digest32
  domainId : String
  asset : ResourceId
  me : PrincipalId

/-- A payment that was sent, with what makes it one: two presses are two payments, and one that is tried again is the same. -/
structure Payment where
  pay : Pay
  much : U256
  same : much.val = pay.much
  once : Digest32
  until_ : Option Nat

/-- The transition that a payment is. There is nothing in it but the payment. -/
def Payment.body (at_ : Where) (p : Payment) : IntentBody :=
  { logId := at_.logId, domainId := at_.domainId, validUntilMs := p.until_, once := ⟨at_.me, p.once⟩, signers := [at_.me],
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

/-- **All that is asked of what runs the page**: the key signs what the page sent and nothing else. `made` are the payments that were sent, each with its `once`. -/
structure OnlyPage (at_ : Where) {p : Page money} (sent : List (p.Now × Pay)) (made : List Payment) (txs : List Step) : Prop where
  /-- One for each press, and none besides. -/
  each_ : made.map (·.pay) = sent.map (·.2)
  named : ∀ x ∈ made, ∃ id, txId (x.body at_) = .ok id
  signs : ∀ x ∈ txs, Used at_.me x → ∃ y ∈ made, txId (y.body at_) = .ok x.did.prepared.id
  /-- None of the transitions has the name of another, and the key is no thing's name. -/
  apart : ∀ x ∈ txs, ∀ y ∈ made, txId (y.body at_) = .ok x.did.prepared.id → y.body at_ = x.tx.body
  key : ∀ x ∈ txs, at_.me ∉ x.did.loaded.things.map (·.id)

def idOf (b : IntentBody) : Digest32 := match txId b with | .ok id => id | .error _ => .empty

/-- **From the press to the ledger.** Whatever page it is, whatever somebody typed and pressed there, and whatever anybody else did on the ledger meanwhile:
    what leaves their account is at most the sum of the payments that they pressed, and for each of these there was a button in the document then, with just
    this payment in words on it, which they had enough for as far as the device knew. -/
theorem from_press_to_ledger {p : Page money} {x y : p.Now} {sent : List (p.Now × Pay)} (used : p.Run x sent y) {at_ : Where} {made : List Payment} {txs : List Step} {t : LedgerState}
    {ms : Nat} (history : ChronologLedger.Run s txs t) (good : Good s) (timely : Timely s ms) (forward : Forward ms txs) (only : OnlyPage at_ sent made txs) :
    balanceOf s.accounts (at_.me, at_.asset) ≤ balanceOf t.accounts (at_.me, at_.asset) + (sent.map (·.2.much)).sum ∧
    ∀ z ∈ sent, z.1.doc.Has (.el .button [.class_ "send"] (.click (.sends z.2)) (.text (words z.1.state z.2))) ∧ z.2.to ∈ z.1.state.others ∧ z.2.much ≤ z.1.state.me.has := by
  refine ⟨?_, fun z m => ?_⟩
  · let yes : List Window.Yes := made.map fun q => ⟨idOf (q.body at_), q.body at_, fun _ => none, [q.line at_]⟩
    have window : OnlyWindow at_.me yes txs := by
      refine ⟨fun v hv => ?_, fun z hz u => ?_, fun z hz v hv e => ?_, only.key⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
        obtain ⟨id, e⟩ := only.named q hq
        exact ⟨by simp only [idOf, e], q.lines_ at_ _⟩
      · obtain ⟨q, hq, e⟩ := only.signs z hz u
        exact ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, by simp only [idOf, e]⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
        obtain ⟨id, e'⟩ := only.named q hq
        simp only [idOf, e'] at e
        exact only.apart z hz q hq (e ▸ e')
    have most := never_more_than_shown at_.asset history good timely forward window
    have sums : (yes.map fun v => leaves (at_.me, at_.asset) v.lines).sum = (sent.map (·.2.much)).sum := by
      have : sent.map (·.2.much) = (made.map (·.pay)).map (·.much) := by rw [only.each_, List.map_map]; rfl
      rw [this]
      simp only [yes, List.map_map]
      congr 1
      exact List.map_congr_left fun q _ => by simp [leaves, Payment.line]
    rw [sums] at most; exact most
  · obtain ⟨button, act, can⟩ := only_as_it_said used z m
    have ok := can_be_done can
    exact ⟨button, ok.1, ok.2.2⟩

end Money

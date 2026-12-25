import Pay
import ChronologLedger.Window

/-!
# From a press to what the ledger does

`App.kept` says when an app sends something, and `promise` what that means. Here is what it comes to. The device's key is handed the bytes of one transition for each payment that was sent,
`Payment.body`. The ledger carries out just that payment or nothing, at most once, and nothing else can take anything from the same key.
-/

namespace Pay
open Ui ChronologLedger ChronologLedger.Window ChronologLedger.Review

/-- A payment that was sent, with what makes it one: two presses are two payments, and one that is tried again is the same. -/
structure Handed where
  at_ : Where
  payment : Payment
  much : U256
  same : much.val = payment.much
  once : Digest32
  bytes : ByteArray
  are : encodeLedgerCbor (encodeIntentBody (Payment.body at_ payment.to much once)) = .ok bytes

abbrev Handed.body (h : Handed) : IntentBody := Payment.body h.at_ h.payment.to h.much h.once
def Handed.line (h : Handed) : Line := ⟨.free (h.at_.me, h.at_.asset), h.payment.much, .one h.payment.to, true⟩

theorem Handed.lines_ (h : Handed) (tx : Digest32) : lines (fun _ => none) h.body.sources (h.body.gos tx) = some [h.line] := by
  simp only [Handed.body, Payment.body, IntentBody.gos, List.zipIdx, List.map, RowTake.go, lines, List.mapM_cons, List.mapM_nil, Review.line, origin, List.getElem?_cons_zero, Option.bind_some,
    Option.map_some, Option.map_none, Option.isNone_none, Handed.line, h.same, bind, pure]

/-- What the key is handed for a payment, if anything. -/
def hand (s : State) (p : Payment) (once : Digest32) : Option Handed :=
  if h : p.much < 2^256 then
    match are : encodeLedgerCbor (encodeIntentBody (Payment.body s.at_ p.to ⟨p.much, h⟩ once)) with
    | .ok bytes => some ⟨s.at_, p, ⟨p.much, h⟩, rfl, once, bytes, are⟩
    | .error _ => none
  else none
/-- They are the bytes that a device asks `rules` for. -/
theorem hand_bytes (s : State) (p : Payment) (once : Digest32) : (hand s p once).map (·.bytes) = rules.bytes s p once := by
  simp only [hand, rules, Payment.bytes]
  split
  · split <;> rename_i e <;> simp [e, Except.toOption]
  · rfl
theorem hand_is {s : State} {p : Payment} {once : Digest32} {h : Handed} (e : hand s p once = some h) : h.at_ = s.at_ ∧ h.payment = p := by
  simp only [hand] at e
  split at e
  · split at e
    · cases e; exact ⟨rfl, rfl⟩
    · cases e
  · cases e

variable {c : BatchContext} {s : LedgerState} {tx : TransitionIntent} {a : Accepted}

/-- **The ledger does what stood on the button.** If it carries the payment out, that much goes from the one to the other, and no other balance changes. -/
theorem does_just_that (h : transition c s tx = .accepted a) (good : Good s) {p : Handed} (is : tx.body = p.body) (k : AccountKey) :
    balanceOf a.next.accounts k + (if k = (p.at_.me, p.at_.asset) then p.payment.much else 0) = balanceOf s.accounts k + (if k = (p.payment.to, p.at_.asset) then p.payment.much else 0) := by
  -- Nothing is asked, so nothing answers
  have quiet : a.heard.flatMap (·.takes) = [] := by
    have st := accepted_stages h
    have things := (read_ok st.readOk).things
    rw [is] at things
    have none_ : a.loaded.things = [] := by simpa [Handed.body, Payment.body, collect] using things.symm
    have len := (ask_ok st).2.1
    rw [none_] at len
    rw [List.eq_nil_of_length_eq_zero len]; rfl
  have shown := p.lines_ a.prepared.id
  rw [← is] at shown
  have all := just_what_was_shown h good (look := fun _ => none) (fun _ _ e => by cases e) shown (ms := []) (by rw [quiet]; rfl) k
  obtain ⟨who, r⟩ := k
  simp only [List.append_nil, arrives, leaves, Handed.line, List.map, List.sum_cons, List.sum_nil, Nat.add_zero, Origin.what, true_and, Origin.free.injEq, Dest.one.injEq, Prod.mk.injEq] at all ⊢
  have e1 : (p.at_.me = who ∧ p.at_.asset = r) = (who = p.at_.me ∧ r = p.at_.asset) := by simp only [eq_comm]
  have e2 : (p.payment.to = who ∧ p.at_.asset = r) = (who = p.payment.to ∧ r = p.at_.asset) := by simp only [eq_comm]
  simp only [e1, e2] at all
  exact all.symm

/-- If it is refused, nothing changes at all. -/
theorem or_nothing {code : String} {stage fuel : Nat} (h : transition c s tx = .rejected code stage fuel) : (transition c s tx).state s = s := by rw [h]; rfl

-- ---- What runs beside the key

/-- What a device hands its key: for each payment that was sent one transition at most, made of what the device knew when it was sent. -/
def handed (sent : List (Sent rules)) (onces : List Digest32) : List Handed := (sent.zip onces).filterMap fun (x, once) => hand x.known.state x.command once

theorem handed_sent : ∀ (sent : List (Sent rules)) (onces : List Digest32), ((handed sent onces).map fun h => (h.at_, h.payment)).Sublist (sent.map fun x => (State.at_ x.known.state, x.command))
  | [], _ => .slnil
  | _ :: _, [] => List.nil_sublist _
  | x :: sent, once :: onces => by
    have rest := handed_sent sent onces
    simp only [handed, List.zip_cons_cons, List.filterMap_cons, List.map_cons] at rest ⊢
    split
    · exact rest.cons _
    · rename_i h e
      obtain ⟨at_, is⟩ := hand_is e
      simp only [List.map_cons, at_, is]
      exact rest.cons_cons _

def nameOf (bytes : ByteArray) : Digest32 := prefixedHash "chronolog-ledger/tx/v2" bytes
theorem Handed.name (h : Handed) : txId h.body = .ok (nameOf h.bytes) := by
  simp only [txId, prefixedCbor, h.are, Except.map, nameOf]

/-- **All that is asked of the key**: it signs what it is handed, `made`, and nothing else. -/
structure OnlyHanded (me : PrincipalId) (made : List Handed) (txs : List Step) : Prop where
  signs : ∀ x ∈ txs, Used me x → ∃ y ∈ made, nameOf y.bytes = x.did.prepared.id
  /-- None of the transitions has the name of another, and the key is no thing's name. -/
  apart : ∀ x ∈ txs, ∀ y ∈ made, nameOf y.bytes = x.did.prepared.id → y.body = x.tx.body
  key : ∀ x ∈ txs, me ∉ x.did.loaded.things.map (·.id)

theorem sum_of_fewer {α : Type} (f : α → Nat) {xs ys : List α} (h : xs.Sublist ys) : (xs.map f).sum ≤ (ys.map f).sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega

/-- What a payment takes from an account. -/
def Payment.from_ (p : Payment) (at_ : Where) (k : AccountKey) : Nat := if (at_.me, at_.asset) = k then p.much else 0

/-- **From the press to the ledger.** Whatever app it is that keeps the promise, whatever somebody did there, and whatever anybody else did on the ledger meanwhile: what leaves an
    account of theirs is at most the sum of the payments from it that they sent, and each of these is as promised: just that payment stood in words on what they pressed, they had enough
    for it as far as the device knew, and nobody else there had that name. -/
theorem from_press_to_ledger {p : App rules} (keeps : p.Keeps promise) {sent : List (Sent rules)} {k : Known rules} {m : p.Model} (run : p.Run sent k m) (onces : List Digest32)
    {me : PrincipalId} {txs : List Step} {t : LedgerState} {ms : Nat} (history : ChronologLedger.Run s txs t) (good : Good s) (timely : Timely s ms) (forward : Forward ms txs)
    (only : OnlyHanded me (handed sent onces) txs) :
    (∀ asset, balanceOf s.accounts (me, asset) ≤ balanceOf t.accounts (me, asset) + (sent.map fun x => Payment.from_ x.command (State.at_ x.known.state) (me, asset)).sum) ∧
    ∀ x ∈ sent, promise x.known x.shown x.words x.command := by
  refine ⟨fun asset => ?_, App.kept keeps run⟩
  let yes : List Window.Yes := (handed sent onces).map fun h => ⟨nameOf h.bytes, h.body, fun _ => none, [h.line]⟩
  have window : OnlyWindow me yes txs := by
    refine ⟨fun v hv => ?_, fun z hz u => ?_, fun z hz v hv e => ?_, only.key⟩
    · obtain ⟨h, _, rfl⟩ := List.mem_map.mp hv
      exact ⟨h.name, h.lines_ _⟩
    · obtain ⟨h, hh, e⟩ := only.signs z hz u
      exact ⟨_, List.mem_map.mpr ⟨h, hh, rfl⟩, e⟩
    · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hv
      exact only.apart z hz h hh e
  have most := never_more_than_shown asset history good timely forward window
  have sums : (yes.map fun v => leaves (me, asset) v.lines).sum ≤ (sent.map fun x => Payment.from_ x.command (State.at_ x.known.state) (me, asset)).sum := by
    have fewer := sum_of_fewer (fun q : Where × Payment => q.2.from_ q.1 (me, asset)) (handed_sent sent onces)
    simp only [List.map_map] at fewer
    refine Nat.le_trans (Nat.le_of_eq ?_) fewer
    simp only [yes, List.map_map]
    congr 1
    exact List.map_congr_left fun h _ => by simp [leaves, Handed.line, Payment.from_]
  omega

end Pay

import Account
import Pool
import AgentControl
import Shared
import Pocket
import ChronologLedger.Window

/-!
# From a press to what the ledger does — for ANY app under the Guard (Spec 19 §4)

The Guard lets nothing through but what the owner's `means` says, so all of this holds for any app over these rules, with nothing for its author to prove.
`most` is the part that all rules over a ledger share: what the commands they let through take from somebody bounds what leaves them, over any history.
-/

namespace OnLedger
open Ui ChronologLedger ChronologLedger.Window ChronologLedger.Review

def nameOf (bytes : ByteArray) : Digest32 := prefixedHash "chronolog-ledger/tx/v2" bytes
/-- What the Guard's key signs for a command, and the lines that it comes to on the ledger. -/
structure Made where
  body : IntentBody
  bytes : ByteArray
  are : encodeLedgerCbor (encodeIntentBody body) = .ok bytes
  look : Look
  lines : List Line
  /-- By its own name, which the accounts that begin in it have theirs from. -/
  shown : Review.lines look body.sources (body.gos (nameOf bytes)) = some lines

theorem Made.name (m : Made) : txId m.body = .ok (nameOf m.bytes) := by simp only [txId, prefixedCbor, m.are, Except.map, nameOf]

/-- **All that is asked of the Guard's key**: it signs what it is handed, `made`, and nothing else. -/
structure OnlyMade (me : PrincipalId) (made : List Made) (txs : List Step) : Prop where
  signs : ∀ x ∈ txs, Used me x → ∃ y ∈ made, nameOf y.bytes = x.did.prepared.id
  apart : ∀ x ∈ txs, ∀ y ∈ made, nameOf y.bytes = x.did.prepared.id → y.body = x.tx.body
  key : ∀ x ∈ txs, me ∉ x.did.loaded.things.map (·.id)

/-- How an owner's commands are written: just what `bytes` gives the key. -/
structure Writes (r : Signed) where
  make : r.State → r.Command → Digest32 → Option Made
  same : ∀ s c once, (make s c once).map (·.bytes) = r.bytes s c once
def Writes.all {r : Signed} (w : Writes r) (sent : List (Sent r)) (onces : List Digest32) : List Made := (sent.zip onces).filterMap fun (x, once) => w.make x.known.state x.command once

theorem Writes.bounded {r : Signed} (w : Writes r) (k : AccountKey) (takes : r.State → r.Command → Nat) (is : ∀ s c once m, w.make s c once = some m → leaves k m.lines ≤ takes s c) :
    ∀ (sent : List (Sent r)) (onces : List Digest32), ((w.all sent onces).map fun m => leaves k m.lines).sum ≤ (sent.map fun x => takes x.known.state x.command).sum
  | [], _ => Nat.le_refl _
  | _ :: _, [] => Nat.zero_le _
  | x :: sent, once :: onces => by
    have rest := w.bounded k takes is sent onces
    simp only [Writes.all, List.zip_cons_cons, List.filterMap_cons, List.map_cons, List.sum_cons] at rest ⊢
    split
    · omega
    · rename_i m e
      have := is _ _ _ _ e
      simp only [List.map_cons, List.sum_cons]
      omega

/-- **What leaves somebody is at most what was sent takes from them**, and what was taken for entries they wrote or signed that they pay for, whatever else anybody does on the ledger
    meanwhile. For each of those that is never more than they said there (`never_dearer`), and once (`agreed_once`). -/
theorem Writes.most {r : Signed} (w : Writes r) {s t : LedgerState} {me : PrincipalId} (asset : ResourceId) (takes : r.State → r.Command → Nat)
    (is : ∀ s c once m, w.make s c once = some m → leaves (me, asset) m.lines ≤ takes s c)
    (sent : List (Sent r)) (onces : List Digest32) {txs : List Step} {os : List Owed} {ms : Nat} (history : ChronologLedger.Run s txs os t) (good : Good s) (timely : Timely s ms) (forward : Forward ms txs)
    (only : OnlyMade me (w.all sent onces) txs) :
    balanceOf s.accounts (me, asset) ≤ balanceOf t.accounts (me, asset) + (sent.map fun x => takes x.known.state x.command).sum + charged (me, asset) os := by
  let yes : List Window.Yes := (w.all sent onces).map fun m => ⟨nameOf m.bytes, m.body, m.look, m.lines⟩
  have window : OnlyWindow me yes txs := by
    refine ⟨fun v hv => ?_, fun z hz u => ?_, fun z hz v hv e => ?_, only.key⟩
    · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hv
      exact ⟨m.name, m.shown⟩
    · obtain ⟨m, hm, e⟩ := only.signs z hz u
      exact ⟨_, List.mem_map.mpr ⟨m, hm, rfl⟩, e⟩
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hv
      exact only.apart z hz m hm e
  have most := never_more_than_shown asset history good timely forward window
  have fewer := w.bounded (me, asset) takes is sent onces
  simp only [yes, List.map_map, Function.comp_def] at most
  omega

end OnLedger

namespace Pay
open Ui OnLedger ChronologLedger ChronologLedger.Window ChronologLedger.Review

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

def hand (s : State) (p : Payment) (once : Digest32) : Option Handed :=
  if h : p.much < 2^256 then
    match are : encodeLedgerCbor (encodeIntentBody (Payment.body s.at_ p.to ⟨p.much, h⟩ once)) with
    | .ok bytes => some ⟨s.at_, p, ⟨p.much, h⟩, rfl, once, bytes, are⟩
    | .error _ => none
  else none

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

theorem or_nothing {code : String} {stage fuel : Nat} (h : transition c s tx = .rejected code stage fuel) : (transition c s tx).state s = s := by rw [h]; rfl

def Handed.made (h : Handed) : Made := ⟨h.body, h.bytes, h.are, fun _ => none, [h.line], h.lines_ _⟩
def writes : Writes rules where
  make s p once := (hand s p once).map Handed.made
  same s p once := by rw [Option.map_map]; exact hand_bytes s p once

/-- What a payment takes from an account. -/
def Payment.from_ (p : Payment) (at_ : Where) (k : AccountKey) : Nat := if (at_.me, at_.asset) = k then p.much else 0

/-- **From the press to the ledger, for any app under the Guard.**
    Whatever app it is, whatever somebody did there, and whatever anybody else did on the ledger meanwhile:
    what leaves an account of theirs is at most the sum of the payments from it that passed the Guard, and what was taken for entries they wrote,
    and each of those is what the owner says of it: this much, of this currency, to this person. -/
theorem from_press_to_ledger {p : App rules} {tr : List (TraceEvent rules)} {sent : List (Sent rules)} {k : Known rules} {m : p.Model}
    (run : Guard.Run p tr sent k m) (onces : List Digest32)
    {me : PrincipalId} {txs : List Step} {os : List Owed} {t : LedgerState} {ms : Nat}
    (history : ChronologLedger.Run s txs os t) (good : Good s) (timely : Timely s ms) (forward : Forward ms txs)
    (only : OnlyMade me (writes.all sent onces) txs) :
    (∀ asset, balanceOf s.accounts (me, asset) ≤ balanceOf t.accounts (me, asset) + (sent.map fun x => Payment.from_ x.command (State.at_ x.known.state) (me, asset)).sum + charged (me, asset) os) ∧
    ∀ x ∈ sent, ∃ who ∈ x.known.state.others, who.key = x.command.to ∧ x.sentence = ⟨.action, labelOf x.known.state who x.command.much, [], none, "en"⟩ ∧
      0 < x.command.much ∧ x.command.much ≤ x.known.state.me.has := by
  refine ⟨fun asset => writes.most asset (fun s p => Payment.from_ p s.at_ (me, asset)) (fun s p once m e => ?_) sent onces history good timely forward only, fun x hx => ?_⟩
  · obtain ⟨h, was, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨at_, is⟩ := hand_is was
    simp [Handed.made, leaves, Handed.line, Payment.from_, at_, is]
  · obtain ⟨who, there, eqKey, eqW, pos, enough, _⟩ := means_sound (me := x.known.me) (Guard.always_means run x hx)
    exact ⟨who, there, eqKey, eqW, pos, enough⟩

end Pay

namespace Account
open Ui OnLedger ChronologLedger ChronologLedger.Window ChronologLedger.Review

/-- What a command takes from what its owner has free. Unless it is a payment it lies in a row then that is still theirs (`stays_mine`). -/
def Command.free : Command → Nat
  | .pay _ much | .offer much _ _ | .allow _ much _ => much
  | .takeBack _ => 0

/-- A row that they take back is one of theirs, of this currency. The ledger refuses it if it isn't. -/
def State.look (s : State) : Look := fun _ => some (s.me.key, s.currency.asset)
def State.takes (s : State) (k : AccountKey) (c : Command) : Nat := if (s.me.key, s.currency.asset) = k then c.free else 0

theorem body_lines {s : State} {c : Command} {once : Digest32} {b : IntentBody} (h : c.body s once = some b) :
    ∃ ls, (∀ tx, Review.lines s.look b.sources (b.gos tx) = some ls) ∧ ∀ k, leaves k ls ≤ s.takes k c := by
  have one (from_ : RowSource) (o : Origin) (is : origin s.look from_ = some o) (much : U256) (to : PrincipalId) (laid : Option Laying) (tx : Digest32) :
      Review.lines s.look (entry s once from_ much to laid).sources ((entry s once from_ much to laid).gos tx) = some [⟨o, much.val, .one to, laid.isNone⟩] := by
    cases laid <;> simp [entry, IntentBody.gos, List.zipIdx, RowTake.go, Review.lines, Review.line, is, bind, pure]
  cases c with
  | takeBack id =>
    simp only [Command.body, Option.bind_eq_some_iff] at h
    obtain ⟨a, _, h⟩ := h
    split at h <;> cases h
    exact ⟨_, one _ (.laid (s.me.key, s.currency.asset)) rfl _ _ _, fun k => by simp [leaves]⟩
  | _ =>
    simp only [Command.body] at h
    split at h <;> cases h
    exact ⟨_, one _ (.free (s.me.key, s.currency.asset)) rfl _ _ _, fun k => by simp [leaves, State.takes, Command.free]⟩

def make (s : State) (c : Command) (once : Digest32) : Option Made :=
  match is : c.body s once with
  | none => none
  | some b => match are : encodeLedgerCbor (encodeIntentBody b) with
    | .error _ => none
    | .ok bytes => some ⟨b, bytes, are, s.look, (Review.lines s.look b.sources (b.gos .empty)).getD [], by obtain ⟨ls, all, _⟩ := body_lines is; rw [all, all]; rfl⟩

def writes : Writes rules where
  make := make
  same s c once := by
    simp only [make, rules, Command.bytes]
    split <;> rename_i e <;> simp only [e, Option.map_none, Option.bind_none, Option.bind_some]
    split <;> rename_i e <;> simp [e, Except.toOption]

/-- **From the press to the ledger**, for any app over these rules: what leaves what somebody has free is at most what the commands take that passed the Guard, with what was taken for entries they wrote (`charged`), and each of them is what the owner says. -/
theorem from_press_to_ledger {p : App rules} {tr : List (TraceEvent rules)} {sent : List (Sent rules)} {k : Known rules} {m : p.Model}
    (run : Guard.Run p tr sent k m) (onces : List Digest32) {s t : LedgerState} {me : PrincipalId} {txs : List Step} {os : List Owed} {ms : Nat}
    (history : ChronologLedger.Run s txs os t) (good : Good s) (timely : Timely s ms) (forward : Forward ms txs) (only : OnlyMade me (writes.all sent onces) txs) :
    (∀ asset, balanceOf s.accounts (me, asset) ≤ balanceOf t.accounts (me, asset) + (sent.map fun x => x.known.state.takes (me, asset) x.command).sum + charged (me, asset) os) ∧
    ∀ x ∈ sent, means x.known.state x.known.me x.command = some x.sentence := by
  refine ⟨fun asset => writes.most asset (fun s c => s.takes (me, asset) c) (fun s c once m e => ?_) sent onces history good timely forward only, fun x hx => Guard.always_means run x hx⟩
  simp only [writes, make] at e
  split at e
  · cases e
  · rename_i b is
    split at e <;> cases e
    obtain ⟨ls, all, most⟩ := body_lines is
    simpa [all] using most (me, asset)

end Account

namespace Pool
open Ui OnLedger ChronologLedger ChronologLedger.Window ChronologLedger.Review

/-- What a pool command takes from `k`: for a `swap`, `brings` of the input asset; for `leave`, `shares` of the pool share asset. -/
def State.takes (s : State) (k : AccountKey) : Command → Nat
  | .swap side brings _ => if k = (s.meKey, if side = 0 then s.assetA.asset else s.assetB.asset) then brings else 0
  | .leave shares => if k = (s.meKey, s.shareAsset) then shares else 0
  | .collect => 0

theorem body_lines {s : State} {c : Command} {once : Digest32} {b : IntentBody} (h : c.body s once = some b) :
    ∃ ls, (∀ tx, Review.lines (fun _ => none) b.sources (b.gos tx) = some ls) ∧ ∀ k, leaves k ls ≤ s.takes k c := by
  cases c with
  | swap side brings least =>
    simp only [Command.body] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨inp, _, rfl⟩ := h
      refine ⟨[⟨.free (s.meKey, if side = 0 then s.assetA.asset else s.assetB.asset), brings, .one s.poolId, true⟩], ?_, ?_⟩
      · intro tx
        simp [IntentBody.gos, List.zipIdx, RowTake.go, Review.lines, Review.line, origin, bind, pure]
      · intro k
        simp only [leaves, List.map, List.sum_cons, List.sum_nil, Nat.add_zero, State.takes]
        by_cases h1 : k = (s.meKey, if side = 0 then s.assetA.asset else s.assetB.asset) <;> simp [h1, eq_comm]
    · cases h
  | leave shares =>
    simp only [Command.body] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨inp, _, rfl⟩ := h
      refine ⟨[⟨.free (s.meKey, s.shareAsset), shares, .supply ⟨s.shareAsset, none⟩, true⟩], ?_, ?_⟩
      · intro tx
        simp [IntentBody.gos, List.zipIdx, RowTake.go, Review.lines, Review.line, origin, bind, pure]
      · intro k
        simp only [leaves, List.map, List.sum_cons, List.sum_nil, Nat.add_zero, State.takes]
        by_cases h1 : k = (s.meKey, s.shareAsset) <;> simp [h1, eq_comm]
    · cases h
  | collect =>
    simp only [Command.body, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨w, _, inp, _, rfl⟩ := h
    exact ⟨[], fun tx => by simp [IntentBody.gos, Review.lines], fun k => by simp [leaves]⟩

def make (s : State) (c : Command) (once : Digest32) : Option Made :=
  match is : c.body s once with
  | none => none
  | some b => match are : encodeLedgerCbor (encodeIntentBody b) with
    | .error _ => none
    | .ok bytes => some ⟨b, bytes, are, fun _ => none, (Review.lines (fun _ => none) b.sources (b.gos .empty)).getD [],
        by obtain ⟨ls, all, _⟩ := body_lines is; rw [all, all]; rfl⟩

def writes : Writes rules where
  make := make
  same s c once := by
    simp only [make, rules, Command.bytes]
    split <;> rename_i e <;> simp only [e, Option.map_none, Option.bind_none, Option.bind_some]
    split <;> rename_i e <;> simp [e, Except.toOption]

/-- **From the press to the ledger, for ANY pool app under the Guard:**
    what leaves any of `me`'s accounts (input assets or pool shares) is at most the sum of swaps and leaves that passed
    the Guard, with what was taken for entries they wrote, and every one carried the owner's truthful `Pool.means` sheet. -/
theorem from_press_to_ledger {p : App rules} {tr : List (TraceEvent rules)} {sent : List (Sent rules)} {k : Known rules} {m : p.Model}
    (run : Guard.Run p tr sent k m) (onces : List Digest32) {s t : LedgerState} {me : PrincipalId} {txs : List Step} {os : List Owed} {ms : Nat}
    (history : ChronologLedger.Run s txs os t) (good : Good s) (timely : Timely s ms) (forward : Forward ms txs) (only : OnlyMade me (writes.all sent onces) txs) :
    (∀ asset, balanceOf s.accounts (me, asset) ≤ balanceOf t.accounts (me, asset) + (sent.map fun x => x.known.state.takes (me, asset) x.command).sum + charged (me, asset) os) ∧
    ∀ x ∈ sent, means x.known.state x.known.me x.command = some x.sentence := by
  refine ⟨fun asset => writes.most asset (fun s c => s.takes (me, asset) c) (fun s c once m e => ?_) sent onces history good timely forward only, fun x hx => Guard.always_means run x hx⟩
  simp only [writes, make] at e
  split at e
  · cases e
  · rename_i b is
    split at e <;> cases e
    obtain ⟨ls, all, most⟩ := body_lines is
    simpa [all] using most (me, asset)

end Pool

namespace Pocket
open Ui OnLedger ChronologLedger ChronologLedger.Window ChronologLedger.Review

/-- What a command takes from the passkey's own balance. A payment that fits the device's right takes nothing from it. -/
def State.free (s : State) : Command → Nat
  | .pay p => if (s.fits p.much).isSome then 0 else p.much
  | .allow much _ _ => much
  | .stop _ | .back => 0
def State.takes (s : State) (k : AccountKey) (c : Command) : Nat := if (s.pay.me.key, s.pay.currency.asset) = k then s.free c else 0

theorem body_lines {s : State} {c : Command} {once : Digest32} {b : IntentBody} (h : c.body s once = some b) (tx : Digest32) :
    ∃ ls, Review.lines (fun _ => none) b.sources (b.gos tx) = some ls ∧ ∀ k, leaves k ls ≤ s.takes k c := by
  have none_ (o : Once) (who : PrincipalId) (from_ : List RowSource) (a : Ask) : Review.lines (fun _ => none) (entry s o who from_ [] a).sources ((entry s o who from_ [] a).gos tx) = some [] := rfl
  have one (o : Once) (who : PrincipalId) (much : U256) (to : Goes) (a : Ask) (d : Dest)
      (is : (match to with | .one p => Dest.one p | .ask i => .one (thingId tx i) | .supply x => .supply x) = d) :
      Review.lines (fun _ => none) (entry s o who [.balance (s.pay.me.key, s.pay.currency.asset)] [⟨0, much, s.pay.me.key, to, none⟩] a).sources
        ((entry s o who [.balance (s.pay.me.key, s.pay.currency.asset)] [⟨0, much, s.pay.me.key, to, none⟩] a).gos tx) = some [⟨.free (s.pay.me.key, s.pay.currency.asset), much.val, d, true⟩] := by
    subst is
    cases to <;> simp [entry, IntentBody.gos, List.zipIdx, RowTake.go, Review.lines, Review.line, origin, bind, pure]
  cases c with
  | pay p =>
    simp only [Command.body] at h
    split at h
    · split at h
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨[], none_ _ _ _ _, fun k => by simp [leaves]⟩
      · rename_i none_fits
        cases h
        refine ⟨[⟨.free (s.pay.me.key, s.pay.currency.asset), p.much, .one p.to, true⟩], ?_, fun k => by simp [leaves, State.takes, State.free, none_fits]⟩
        simp [Pay.Payment.body, Pay.State.at_, IntentBody.gos, List.zipIdx, RowTake.go, Review.lines, Review.line, origin, bind, pure]
    · cases h
  | allow much each days =>
    simp only [Command.body] at h
    split at h
    · split at h
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨_, one _ _ _ _ _ _ rfl, fun k => by simp [leaves, State.takes, State.free]⟩
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
        by_cases nothing : much = 0
        · simp only [nothing, ite_true]
          exact ⟨[], none_ _ _ _ _, fun k => by simp [leaves]⟩
        · simp only [nothing, ite_false]
          exact ⟨_, one _ _ _ _ _ _ rfl, fun k => by simp [leaves, State.takes, State.free]⟩
    · cases h
  | stop id =>
    simp only [Command.body, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨[], none_ _ _ _ _, fun k => by simp [leaves]⟩
  | back =>
    simp only [Command.body, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨[], none_ _ _ _ _, fun k => by simp [leaves]⟩

def make (s : State) (c : Command) (once : Digest32) : Option Made :=
  match is : c.body s once with
  | none => none
  | some b => match are : encodeLedgerCbor (encodeIntentBody b) with
    | .error _ => none
    | .ok bytes => some ⟨b, bytes, are, fun _ => none, (Review.lines (fun _ => none) b.sources (b.gos (nameOf bytes))).getD [], by obtain ⟨ls, all, _⟩ := body_lines is (nameOf bytes); rw [all]; rfl⟩

def writes : Writes rules where
  make := make
  same s c once := by
    simp only [make, rules, Command.bytes]
    split <;> rename_i e <;> simp only [e, Option.map_none, Option.bind_none, Option.bind_some]
    split <;> rename_i e <;> simp [e, Except.toOption]

/-- **From the press to the ledger**, for any app over these rules: what leaves the passkey's balance is at most what they put in for the device, what they paid in the window and what was taken for entries they wrote. What
    the device pays by itself takes nothing from it (`State.free`), and each command is what the owner says of it. How much that is in a day the account's program holds. -/
theorem from_press_to_ledger {p : App rules} {tr : List (TraceEvent rules)} {sent : List (Sent rules)} {k : Known rules} {m : p.Model}
    (run : Guard.Run p tr sent k m) (onces : List Digest32) {s t : LedgerState} {me : PrincipalId} {txs : List Step} {os : List Owed} {ms : Nat}
    (history : ChronologLedger.Run s txs os t) (good : Good s) (timely : Timely s ms) (forward : Forward ms txs) (only : OnlyMade me (writes.all sent onces) txs) :
    (∀ asset, balanceOf s.accounts (me, asset) ≤ balanceOf t.accounts (me, asset) + (sent.map fun x => x.known.state.takes (me, asset) x.command).sum + charged (me, asset) os) ∧
    ∀ x ∈ sent, means x.known.state x.known.me x.command = some x.sentence := by
  refine ⟨fun asset => writes.most asset (fun s c => s.takes (me, asset) c) (fun s c once m e => ?_) sent onces history good timely forward only, fun x hx => Guard.always_means run x hx⟩
  simp only [writes, make] at e
  split at e
  · cases e
  · rename_i b is
    split at e
    · cases e
    · rename_i bytes _
      cases e
      obtain ⟨ls, all, most⟩ := body_lines is (nameOf bytes)
      simpa [all] using most (me, asset)

end Pocket

namespace AgentControl
open Ui OnLedger ChronologLedger ChronologLedger.Window ChronologLedger.Review

/-- What a command takes from `k`: money that is put in, and nothing else. -/
def State.takes (s : State) (k : AccountKey) : Command → Nat
  | .fund much => if k = (s.meKey, s.asset) then much else 0
  | _ => 0

/-- What the owner says to the purse takes nothing from anybody by itself. -/
theorem says_nothing_of_mine (s : State) (once : Digest32) (input : ByteArray) (paid : Bool) (tx : Digest32) :
    Review.lines (fun _ => none) (ownerSays s once input paid).sources ((ownerSays s once input paid).gos tx) = some [] := by
  simp [ownerSays, IntentBody.gos, Review.lines]
theorem body_lines {s : State} {c : Command} {once : Digest32} {b : IntentBody} (h : c.body s once = some b) :
    ∃ ls, (∀ tx, Review.lines (fun _ => none) b.sources (b.gos tx) = some ls) ∧ ∀ k, leaves k ls ≤ s.takes k c := by
  cases c with
  | fund much =>
    simp only [Command.body] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨inp, _, rfl⟩ := h
      refine ⟨[⟨.free (s.meKey, s.asset), much, .one s.thing, true⟩], ?_, ?_⟩
      · intro tx
        simp [IntentBody.gos, List.zipIdx, RowTake.go, Review.lines, Review.line, origin, bind, pure]
      · intro k
        simp only [leaves, List.map, List.sum_cons, List.sum_nil, Nat.add_zero, State.takes]
        by_cases h1 : k = (s.meKey, s.asset) <;> simp [h1, eq_comm]
    · cases h
  | stop =>
    simp only [Command.body] at h
    split at h <;> (simp only [Option.map_eq_some_iff] at h; obtain ⟨inp, _, rfl⟩ := h; exact ⟨[], says_nothing_of_mine s once inp _, fun k => by simp [leaves]⟩)
  | limits each period =>
    simp only [Command.body] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h; obtain ⟨inp, _, rfl⟩ := h; exact ⟨[], says_nothing_of_mine s once inp _, fun k => by simp [leaves]⟩
    · cases h
  | _ =>
    simp only [Command.body, Option.map_eq_some_iff] at h
    obtain ⟨inp, _, rfl⟩ := h
    exact ⟨[], says_nothing_of_mine s once inp _, fun k => by simp [leaves]⟩

def make (s : State) (c : Command) (once : Digest32) : Option Made :=
  match is : c.body s once with
  | none => none
  | some b => match are : encodeLedgerCbor (encodeIntentBody b) with
    | .error _ => none
    | .ok bytes => some ⟨b, bytes, are, fun _ => none, (Review.lines (fun _ => none) b.sources (b.gos .empty)).getD [],
        by obtain ⟨ls, all, _⟩ := body_lines is; rw [all, all]; rfl⟩

def writes : Writes rules where
  make := make
  same s c once := by
    simp only [make, rules, Command.bytes]
    split <;> rename_i e <;> simp only [e, Option.map_none, Option.bind_none, Option.bind_some]
    split <;> rename_i e <;> simp [e, Except.toOption]

/-- **From the press to the ledger, for ANY app over these rules under the Guard:** what leaves `me` is at most the money they put into the purse, with what was taken
    for entries they wrote. Whatever the agent does takes nothing from its owner but what is in the purse already. -/
theorem from_press_to_ledger {p : App rules} {tr : List (TraceEvent rules)} {sent : List (Sent rules)} {k : Known rules} {m : p.Model}
    (run : Guard.Run p tr sent k m) (onces : List Digest32) {s t : LedgerState} {me : PrincipalId} {txs : List Step} {os : List Owed} {ms : Nat}
    (history : ChronologLedger.Run s txs os t) (good : Good s) (timely : Timely s ms) (forward : Forward ms txs) (only : OnlyMade me (writes.all sent onces) txs) :
    (∀ asset, balanceOf s.accounts (me, asset) ≤ balanceOf t.accounts (me, asset) + (sent.map fun x => x.known.state.takes (me, asset) x.command).sum + charged (me, asset) os) ∧
    ∀ x ∈ sent, means x.known.state x.known.me x.command = some x.sentence := by
  refine ⟨fun asset => writes.most asset (fun s c => s.takes (me, asset) c) (fun s c once m e => ?_) sent onces history good timely forward only, fun x hx => Guard.always_means run x hx⟩
  simp only [writes, make] at e
  split at e
  · cases e
  · rename_i b is
    split at e <;> cases e
    obtain ⟨ls, all, most⟩ := body_lines is
    simpa [all] using most (me, asset)

end AgentControl

namespace Shared
open Ui OnLedger ChronologLedger ChronologLedger.Window ChronologLedger.Review

/-- What a command takes from `k`: money that is put in, and nothing else. What the account pays is the account's. -/
def State.takes (s : State) (k : AccountKey) : Command → Nat
  | .putIn much => if k = (s.meKey, s.asset) then much else 0
  | _ => 0

/-- A body in which nobody who signs takes anything. -/
theorem no_lines {b : IntentBody} (h : b.takes = []) (tx : Digest32) : Review.lines (fun _ => none) b.sources (b.gos tx) = some [] := by
  simp [IntentBody.gos, h, Review.lines]
theorem plan_takes {s : State} {word : Option ByteArray} {once to : ByteArray} {much : Nat} {signers : List PrincipalId} {b : IntentBody}
    (h : s.plan word once to much signers = some b) : b.takes = [] := by
  simp only [State.plan, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl
theorem says_takes {s : State} {once : Digest32} {word planOnce to : ByteArray} {much : Nat} {b : IntentBody} (h : s.says once word planOnce to much = some b) : b.takes = [] := by
  simp only [State.says, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h; obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; rfl
theorem body_lines {s : State} {c : Command} {once : Digest32} {b : IntentBody} (h : c.body s once = some b) :
    ∃ ls, (∀ tx, Review.lines (fun _ => none) b.sources (b.gos tx) = some ls) ∧ ∀ k, leaves k ls ≤ s.takes k c := by
  have none_ : b.takes = [] → ∃ ls, (∀ tx, Review.lines (fun _ => none) b.sources (b.gos tx) = some ls) ∧ ∀ k, leaves k ls ≤ s.takes k c := fun h =>
    ⟨[], no_lines h, fun k => by simp [leaves]⟩
  cases c with
  | putIn much =>
    simp only [Command.body] at h
    split at h
    · cases h
      refine ⟨[⟨.free (s.meKey, s.asset), much, .one s.thing, true⟩], ?_, ?_⟩
      · intro tx
        simp [IntentBody.gos, List.zipIdx, RowTake.go, Review.lines, Review.line, origin, bind, pure]
      · intro k
        simp only [leaves, List.map, List.sum_cons, List.sum_nil, Nat.add_zero, State.takes]
        by_cases h1 : k = (s.meKey, s.asset) <;> simp [h1, eq_comm]
    · cases h
  | pay to much =>
    simp only [Command.body] at h
    split at h
    · split at h
      · exact none_ (plan_takes h)
      · exact none_ (says_takes h)
    · cases h
  | agree id =>
    simp only [Command.body, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    · split at h
      · exact none_ (plan_takes h)
      · exact none_ (says_takes h)
    · cases h
  | takeBack id =>
    simp only [Command.body, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    exact none_ rfl

def make (s : State) (c : Command) (once : Digest32) : Option Made :=
  match is : c.body s once with
  | none => none
  | some b => match are : encodeLedgerCbor (encodeIntentBody b) with
    | .error _ => none
    | .ok bytes => some ⟨b, bytes, are, fun _ => none, (Review.lines (fun _ => none) b.sources (b.gos .empty)).getD [],
        by obtain ⟨ls, all, _⟩ := body_lines is; rw [all, all]; rfl⟩

def writes : Writes rules where
  make := make
  same s c once := by
    simp only [make, rules, Command.bytes, encode]
    split <;> rename_i e <;> simp only [e, Option.map_none, Option.bind_none, Option.bind_some]
    split <;> rename_i e <;> simp [e, Except.toOption]

/-- **From the press to the ledger, for ANY app over these rules under the Guard:** what leaves `me` themselves is at most what they put in, with what was taken for
    entries they wrote. Agreeing to what the account pays costs them nothing of their own. -/
theorem from_press_to_ledger {p : App rules} {tr : List (TraceEvent rules)} {sent : List (Sent rules)} {k : Known rules} {m : p.Model}
    (run : Guard.Run p tr sent k m) (onces : List Digest32) {s t : LedgerState} {me : PrincipalId} {txs : List Step} {os : List Owed} {ms : Nat}
    (history : ChronologLedger.Run s txs os t) (good : Good s) (timely : Timely s ms) (forward : Forward ms txs) (only : OnlyMade me (writes.all sent onces) txs) :
    (∀ asset, balanceOf s.accounts (me, asset) ≤ balanceOf t.accounts (me, asset) + (sent.map fun x => x.known.state.takes (me, asset) x.command).sum + charged (me, asset) os) ∧
    ∀ x ∈ sent, means x.known.state x.known.me x.command = some x.sentence := by
  refine ⟨fun asset => writes.most asset (fun s c => s.takes (me, asset) c) (fun s c once m e => ?_) sent onces history good timely forward only, fun x hx => Guard.always_means run x hx⟩
  simp only [writes, make] at e
  split at e
  · cases e
  · rename_i b is
    split at e <;> cases e
    obtain ⟨ls, all, most⟩ := body_lines is
    simpa [all] using most (me, asset)

end Shared

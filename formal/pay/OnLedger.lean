import Account
import Pool
import AgentControl
import Shared
import Pocket
import ChronologLedger.Window

/-!
# From a press to what the ledger does — for ANY app under the Guard (Spec 19 §4)

The Guard lets nothing through but what the owner's `means` says, so all of this holds for any app over these rules, with nothing for its author to prove.
Somebody's money lies in their account (`Person.lean`), so two things are asked here that the ledger's model does not give: that their key signs just what the Guard
hands it (`OnlyMade`), and that their account, a program, gives no more than the words it is asked with say (`Obeys`). `most` is then the part that all rules over a
ledger share: what the commands they let through take from somebody bounds what leaves their account on their key's word, over any history. What else leaves it, a
right that they gave lets go (`without`), and how much that can be the account's program holds (`crates/contracts/rights/proof`).
-/

namespace OnLedger
open Ui ChronologLedger ChronologLedger.Window ChronologLedger.Review

/-- What the rules are told beside these deals: nothing. -/
def NO_OWN : Digest32 := (ownHash {}).toOption.getD .empty
def nameOf (bytes : ByteArray) : Digest32 := prefixedHash "chronolog-ledger/tx/v3" (sha256 bytes ++ NO_OWN)
/-- **What is asked of `account.wasm`**: in a transaction, the account gives no more than the words that it is asked with there say, and nothing where it is not asked. -/
def Obeys (program : Digest32) (mine : PrincipalId) (txs : List Step) : Prop :=
  ∀ x ∈ txs, ∀ (r : ResourceId) (most : Nat), (∀ a ∈ x.tx.deal.asks, a.at_ = mine → a.program = program → ∃ (w : Person.Act) (input : ByteArray),
    Person.written w.value = some input ∧ a.input = some input ∧ w.leaves x.tx.deal.sources (mine, r) ≤ most) → took x (mine, r) ≤ most

/-- What an app's rules say of the states that its commands are read in. `given`: what else they take for granted there, such as that the pool is not their account. -/
structure About (r : Signed) where
  me : r.State → PrincipalId
  /-- The program of accounts. -/
  program : r.State → Digest32
  /-- The most of each asset that a command's words to their account give. -/
  takes : r.State → r.Command → ResourceId → Nat
  given : r.State → Prop := fun _ => True
/-- Their account. -/
def About.mine {r : Signed} (a : About r) (s : r.State) : PrincipalId := (Person.at_ (a.program s) (a.me s)).getD ByteArray.empty

/-- What the Guard hands a key for a command, and what is known of it. -/
structure Made where
  deal : Deal
  bytes : ByteArray
  are : encodeLedgerCbor (encodeDeal deal) = .ok bytes

theorem Made.name (m : Made) : txId m.deal NO_OWN = .ok (nameOf m.bytes) := by simp only [txId, m.are, Except.map, nameOf]

/-- How an owner's commands are written: the transaction that `bytes` encodes, and that where their key signs it, all that it asks their account says `takes` at most. -/
structure Writes (r : Signed) extends About r where
  deal : r.State → r.Command → Digest32 → Option Deal
  bytes_is : ∀ s c once, r.bytes s c once = (deal s c once).bind fun b => (encodeLedgerCbor (encodeDeal b)).toOption
  says : ∀ s c once b, deal s c once = some b → toAbout.given s → toAbout.me s ∈ b.signers → ∀ (asset : ResourceId), ∀ a ∈ b.asks, a.at_ = toAbout.mine s →
    a.program = toAbout.program s → ∃ (w : Person.Act) (input : ByteArray), Person.written w.value = some input ∧ a.input = some input ∧
      w.leaves b.sources (toAbout.mine s, asset) ≤ toAbout.takes s c asset

def Writes.make {r : Signed} (w : Writes r) (s : r.State) (c : r.Command) (once : Digest32) : Option Made :=
  (w.deal s c once).bind fun b => match are : encodeLedgerCbor (encodeDeal b) with
    | .ok bytes => some ⟨b, bytes, are⟩
    | .error _ => none

theorem Writes.make_is {r : Signed} (w : Writes r) {s c once m} (h : w.make s c once = some m) : w.deal s c once = some m.deal := by
  simp only [Writes.make, Option.bind_eq_some_iff] at h
  obtain ⟨b, is, h⟩ := h
  split at h
  · cases h; exact is
  · cases h

/-- What the Guard hands the key is what is made of a command. -/
theorem Writes.same {r : Signed} (w : Writes r) (s c once) : (w.make s c once).map (·.bytes) = r.bytes s c once := by
  rw [w.bytes_is]
  simp only [Writes.make]
  cases w.deal s c once with
  | none => rfl
  | some b =>
    simp only [Option.bind_some]
    split <;> rename_i e <;> simp [e, Except.toOption]

def Writes.all {r : Signed} (w : Writes r) (sent : List (Sent r)) (onces : List Digest32) : List (Made × Sent r) :=
  (sent.zip onces).filterMap fun (x, once) => (w.make x.known.state x.command once).map (·, x)

/-- The one ask that their account's words stand in. -/
theorem told_says {o : Person.Own} {key : PrincipalId} {w : Person.Act} {pays : List Pays} {maxGives : Option (List GivesCap)} {r : PrincipalId × Ask}
    (h : Person.told o key w pays maxGives = some r)
    {sources : List Source} {asset : ResourceId} {most : Nat} (le : w.leaves sources (r.1, asset) ≤ most) :
    ∃ (w : Person.Act) (input : ByteArray), Person.written w.value = some input ∧ r.2.input = some input ∧
      w.leaves sources ((Person.at_ o.program key).getD ByteArray.empty, asset) ≤ most := by
  obtain ⟨first, input, is, written_, e⟩ := Person.told_ok h
  have mine : Person.at_ o.program key = some r.1 := by
    simp only [Person.mine, Option.map_eq_some_iff] at is
    obtain ⟨b, b_, e⟩ := is
    rw [Person.at_, b_, Option.map_some]
    exact congrArg some (congrArg Prod.fst e)
  exact ⟨w, input, written_, by rw [e]; rfl, by rw [mine]; exact le⟩

/-- **Book-capped spend bound on `Person.capOf`**: when `much < 2^128` and both asset IDs are 32-byte digests,
    `capOf` produces a `maxGives` list whose `ChronologLedger.capOf` is `≤ if asset = r then much else 0`. -/
theorem capOf_bounded {asset r : ResourceId} {much : Nat} (hsmall : much < 2^128) (hsa : asset.size = 32) (hsr : r.size = 32) :
    ∃ caps, Person.capOf asset much = some caps ∧ ChronologLedger.capOf caps (assetOf r) ≤ if asset = r then much else 0 := by
  unfold Person.capOf
  by_cases hz : much = 0
  · refine ⟨[], by simp [hz], ?_⟩
    simp [ChronologLedger.capOf]
  · refine ⟨[⟨asset, ⟨much, by omega⟩⟩], by simp [hz, hsmall], ?_⟩
    simp only [ChronologLedger.capOf, List.find?_cons]
    by_cases heq : asset = r
    · subst heq; simp
    · have hne : assetOf asset ≠ assetOf r := fun h => heq (by
        have := congrArg resourceOf h
        rwa [resourceOf_assetOf hsa, resourceOf_assetOf hsr] at this)
      have hbeq : (assetOf asset == assetOf r) = false := beq_false_of_ne hne
      simp [hbeq]

/-- **All that is asked of the Guard's key**: it signs what it is handed, `made`, and nothing else. -/
structure OnlyMade {r : Signed} (me : PrincipalId) (made : List (Made × Sent r)) (txs : List Step) : Prop where
  signs : ∀ x ∈ txs, Used me x → ∃ y ∈ made, nameOf y.1.bytes = x.did.prepared.id
  apart : ∀ x ∈ txs, ∀ y ∈ made, nameOf y.1.bytes = x.did.prepared.id → y.1.deal = x.tx.deal

/-- What left their account in steps that their key did not sign: what it let go by a right. -/
def without (me : PrincipalId) (k : AccountKey) (txs : List Step) : Nat := (txs.map fun x => if me ∈ x.tx.deal.signers then 0 else took x k).sum

theorem Writes.of_all {r : Signed} (w : Writes r) {sent : List (Sent r)} {onces : List Digest32} {m : Made × Sent r} (h : m ∈ w.all sent onces) :
    m.2 ∈ sent ∧ ∃ once, w.make m.2.known.state m.2.command once = some m.1 := by
  simp only [Writes.all, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨⟨x, once⟩, mem, m', is, rfl⟩ := h
  exact ⟨(List.of_mem_zip mem).1, once, is⟩

theorem Writes.bounded {r : Signed} (w : Writes r) (takes : Sent r → Nat) :
    ∀ (sent : List (Sent r)) (onces : List Digest32), ((w.all sent onces).map fun m => takes m.2).sum ≤ (sent.map takes).sum
  | [], _ => Nat.le_refl _
  | _ :: _, [] => Nat.zero_le _
  | x :: sent, once :: onces => by
    have rest := w.bounded takes sent onces
    simp only [Writes.all, List.zip_cons_cons, List.filterMap_cons, List.map_cons, List.sum_cons] at rest ⊢
    split
    · omega
    · rename_i m e
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e
      simp only [List.map_cons, List.sum_cons]
      omega

/-- What a run let through was carried out. -/
theorem carried_in {s t : LedgerState} {txs : List Step} (run : BookRun s txs t) : ∀ x ∈ txs, ∃ before, Carried x.context before x.tx x.did := by
  induction run with
  | nil => intro _ h; cases h
  | step accepted _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, accepted⟩
    · exact ih x hx

/-- **From the press to the ledger, for any app over these rules under the Guard.** Whatever app it is, whatever somebody did there, and whatever anybody else did on
    the ledger meanwhile: what leaves their account is at most what the commands take that passed the Guard, and what a right that they gave let go; and each of those
    commands is what the owner says of it. -/
theorem Writes.from_press {r : Signed} (w : Writes r) {p : App r} {tr : List (TraceEvent r)} {sent : List (Sent r)} {k : Known r} {m : p.Model}
    (run : Guard.Run p tr sent k m) (onces : List Digest32) {me mine : PrincipalId} {program : Digest32} (my : Person.at_ program me = some mine)
    (theirs : ∀ x ∈ sent, w.me x.known.state = me ∧ w.program x.known.state = program ∧ w.given x.known.state)
    {s t : LedgerState} {txs : List Step} {ms : Nat} (history : ChronologLedger.Run s txs t) (good : Good s) (timely : Timely s ms) (forward : Forward ms txs)
    (only : OnlyMade me (w.all sent onces) txs) (obeys : Obeys program mine txs) :
    (∀ asset, balanceOf s.accounts (mine, asset) ≤ balanceOf t.accounts (mine, asset) + (sent.map fun x => w.takes x.known.state x.command asset).sum +
      without me (mine, asset) txs) ∧ ∀ x ∈ sent, r.means x.known.state x.known.me x.command = some x.sentence := by
  refine ⟨fun asset => ?_, fun x hx => Guard.always_means run x hx⟩
  have heeds : Heeds (fun x => me ∈ x.tx.deal.signers) (mine, asset) (fun m : Made × Sent r => nameOf m.1.bytes) (·.1.deal)
      (fun m => w.takes m.2.known.state m.2.command asset) (w.all sent onces) txs := by
    refine ⟨fun x hx signs _ => ?_⟩
    obtain ⟨_, accepted⟩ := carried_in history.book x hx
    have home := (transition_stays_home accepted).1
    have used : Used me x := by
      have := signers_signed accepted me signs
      simpa only [Used, Agreed, home.1, home.2] using this
    obtain ⟨m, hm, name⟩ := only.signs x hx used
    have deal := only.apart x hx m hm name
    obtain ⟨hy, once, made⟩ := w.of_all hm
    obtain ⟨me_, program_, given⟩ := theirs m.2 hy
    have mine_ : w.mine m.2.known.state = mine := by simp only [About.mine, me_, program_, my, Option.getD_some]
    refine ⟨m, hm, name, deal, obeys x hx asset _ fun a ha at_ under => ?_⟩
    have said := w.says _ _ _ _ (w.make_is made) given (by rw [me_, deal]; exact signs) asset a (deal ▸ ha) (mine_ ▸ at_) (program_ ▸ under)
    rwa [deal, mine_] at said
  have most := never_more_than_said history.book good timely forward heeds
  have fewer := w.bounded (fun x => w.takes x.known.state x.command asset) sent onces
  simp only [without]
  omega

/-- **From the press to the ledger WITHOUT trusting `account.wasm` (`Obeys` eliminated via kernel-enforced `maxGives`, Spec 18 §6):**
    when every command's deal has `gives = []` and caps every ask to `mine` with `maxGives` bounded by `takes`,
    the money book itself enforces the spend bound over any history — whatever Wasm code `mine` runs. -/
theorem Writes.from_press_capped {r : Signed} (w : Writes r) {p : App r} {tr : List (TraceEvent r)} {sent : List (Sent r)} {k : Known r} {m : p.Model}
    (run : Guard.Run p tr sent k m) (onces : List Digest32) {me mine : PrincipalId}
    {s t : LedgerState} {txs : List Step} {ms : Nat} (history : ChronologLedger.Run s txs t) (good : Good s) (timely : Timely s ms) (forward : Forward ms txs)
    (only : OnlyMade me (w.all sent onces) txs)
    (capped : ∀ x ∈ sent, ∀ once b, w.deal x.known.state x.command once = some b →
      b.gives = [] ∧ ∀ asset, asset.size = 32 → ∀ a ∈ b.asks, a.at_ = mine →
        ∃ caps, a.maxGives = some caps ∧ ChronologLedger.capOf caps (assetOf asset) ≤ w.takes x.known.state x.command asset) :
    (∀ asset, asset.size = 32 → balanceOf s.accounts (mine, asset) ≤ balanceOf t.accounts (mine, asset) +
      (sent.map fun x => w.takes x.known.state x.command asset).sum + without me (mine, asset) txs) ∧
    ∀ x ∈ sent, r.means x.known.state x.known.me x.command = some x.sentence := by
  refine ⟨fun asset hsz => ?_, fun x hx => Guard.always_means run x hx⟩
  have heeds : Heeds (fun x => me ∈ x.tx.deal.signers) (mine, asset) (fun m : Made × Sent r => nameOf m.1.bytes) (·.1.deal)
      (fun m => w.takes m.2.known.state m.2.command asset) (w.all sent onces) txs := by
    refine ⟨fun x hx signs _ => ?_⟩
    obtain ⟨_, accepted⟩ := carried_in history.book x hx
    have home := (transition_stays_home accepted).1
    have used : Used me x := by
      have := signers_signed accepted me signs
      simpa only [Used, Agreed, home.1, home.2] using this
    obtain ⟨m, hm, name⟩ := only.signs x hx used
    have deal := only.apart x hx m hm name
    obtain ⟨hy, once, made⟩ := w.of_all hm
    obtain ⟨noDirect, capAll⟩ := capped m.2 hy once m.1.deal (w.make_is made)
    refine ⟨m, hm, name, deal, ?_⟩
    have bound := took_bounded_by_maxGives accepted (mine := mine) (asset := asset) (bound := w.takes m.2.known.state m.2.command asset)
      (deal ▸ noDirect) (fun a ha hat => capAll asset hsz a (deal ▸ ha) hat)
    exact bound
  have most := never_more_than_said history.book good timely forward heeds
  have fewer := w.bounded (fun x => w.takes x.known.state x.command asset) sent onces
  simp only [without]
  omega

end OnLedger

namespace Pay
open Ui OnLedger ChronologLedger ChronologLedger.Window ChronologLedger.Review

variable {c : BatchContext} {s : LedgerState} {e : Entry} {a : Accepted}

/-- **The ledger does what stood on the button**, where the account does what it is asked (`answers`). If it carries the payment out, that much goes from their
    account to that of whom they pay, and no other balance changes. -/
theorem does_just_that (h : transition c s e = .accepted a) (good : Good s) {at_ : Where} {payee mine : PrincipalId} {much : U256} {once : Digest32} {ask : Ask}
    (is : e.deal = at_.entry once mine [.account (mine, at_.asset)] [ask])
    (answers : a.heard.flatMap (·.said.gives) = [⟨.account payee, 0, false, much⟩]) (k : AccountKey) :
    balanceOf a.next.accounts k + (if k = (mine, at_.asset) then much.val else 0) = balanceOf s.accounts k + (if k = (payee, at_.asset) then much.val else 0) := by
  have tx : (e.toBookTx a.prepared.ownDigest).deal = at_.entry once mine [.account (mine, at_.asset)] [ask] := is
  have none_ : Review.lines (e.toBookTx a.prepared.ownDigest).deal.sources (e.toBookTx a.prepared.ownDigest).deal.gives = some [] := by rw [tx]; rfl
  have line_ : Review.lines (e.toBookTx a.prepared.ownDigest).deal.sources (a.heard.flatMap (·.said.gives)) =
      some [⟨.account (mine, at_.asset), much.val, .account payee⟩] := by
    rw [tx, answers]; simp [Where.entry, Review.lines, Review.line, origin, bind, pure]
  have all := just_what_was_shown (carried h) good none_ line_ k
  obtain ⟨who, r⟩ := k
  simp only [List.nil_append, arrives, leaves, List.map, List.sum_cons, List.sum_nil, Nat.add_zero, Origin.what, Origin.account.injEq, To.account.injEq, Prod.mk.injEq] at all ⊢
  have e1 : (mine = who ∧ at_.asset = r) = (who = mine ∧ r = at_.asset) := by simp only [eq_comm]
  have e2 : (payee = who ∧ at_.asset = r) = (who = payee ∧ r = at_.asset) := by simp only [eq_comm]
  simp only [e1, e2] at all
  exact all.symm

theorem or_nothing {code : String} {stage fuel : Nat} (h : transition c s e = .rejected code stage fuel) : (transition c s e).state s = s := by rw [h]; rfl

/-- What the words of a payment give of an asset. -/
theorem paying_leaves (much : Nat) (payee mine : PrincipalId) (asset r : ResourceId) :
    (paying much payee).leaves [.account (mine, asset)] (mine, r) = if asset = r then much else 0 := by
  simp [paying, Person.Act.leaves]

def writes : Writes rules where
  me s := s.me.key
  program s := s.own.program
  takes s p r := if s.currency.asset = r then p.much else 0
  deal s p once := if h : p.much < 2^256 then Payment.deal s.at_ p.to ⟨p.much, h⟩ once else none
  bytes_is s p once := by
    simp only [rules, Payment.bytes]
    split <;> rfl
  says s p once b h _ _ r x hx _ _ := by
    split at h
    · obtain ⟨payee, mine, ask, _, told, rfl⟩ := deal_parts h
      cases List.mem_singleton.mp hx
      refine told_says told ?_
      show (paying p.much payee).leaves [.account (mine, s.currency.asset)] (mine, r) ≤ _
      rw [paying_leaves]; exact Nat.le_refl _
    · cases h

/-- **From the press to the ledger**, for any app over these rules: what leaves their account on their key's word is at most the sum of the payments that passed the
    Guard, and each of those is what the owner says of it: this much, of this currency, to this person. -/
theorem from_press_to_ledger {p : App rules} {tr : List (TraceEvent rules)} {sent : List (Sent rules)} {k : Known rules} {m : p.Model}
    (run : Guard.Run p tr sent k m) (onces : List Digest32)
    {me mine : PrincipalId} {program : Digest32} (my : Person.at_ program me = some mine) (theirs : ∀ x ∈ sent, x.known.state.me.key = me ∧ x.known.state.own.program = program)
    {txs : List Step} {s t : LedgerState} {ms : Nat} (history : ChronologLedger.Run s txs t) (good : Good s) (timely : Timely s ms) (forward : Forward ms txs)
    (only : OnlyMade me (writes.all sent onces) txs) (obeys : Obeys program mine txs) :
    (∀ asset, balanceOf s.accounts (mine, asset) ≤ balanceOf t.accounts (mine, asset) +
      (sent.map fun x => if x.known.state.currency.asset = asset then x.command.much else 0).sum + without me (mine, asset) txs) ∧
    ∀ x ∈ sent, ∃ who ∈ x.known.state.others, who.key = x.command.to ∧ x.sentence = ⟨.action, labelOf x.known.state who x.command.much, [], none, "en"⟩ ∧
      0 < x.command.much ∧ x.command.much ≤ x.known.state.me.has := by
  have all := writes.from_press run onces my (fun x hx => ⟨(theirs x hx).1, (theirs x hx).2, trivial⟩) history good timely forward only obeys
  refine ⟨all.1, fun x hx => ?_⟩
  obtain ⟨who, there, eqKey, eqW, pos, enough, _⟩ := means_sound (me := x.known.me) (all.2 x hx)
  exact ⟨who, there, eqKey, eqW, pos, enough⟩

/-- **From the press to the ledger WITHOUT `Obeys` (kernel-enforced `maxGives`, Spec 18 §6):**
    for any payment `< 2^128`, the money book itself bounds what leaves their account on their key's word,
    whatever Wasm code `account.wasm` runs. -/
theorem from_press_to_ledger_capped {p : App rules} {tr : List (TraceEvent rules)} {sent : List (Sent rules)} {k : Known rules} {m : p.Model}
    (run : Guard.Run p tr sent k m) (onces : List Digest32)
    {me mine : PrincipalId}
    (theirs : ∀ x ∈ sent, x.known.state.currency.asset.size = 32 ∧ x.command.much < 2^128)
    {txs : List Step} {s t : LedgerState} {ms : Nat} (history : ChronologLedger.Run s txs t) (good : Good s) (timely : Timely s ms) (forward : Forward ms txs)
    (only : OnlyMade me (writes.all sent onces) txs) :
    (∀ asset, asset.size = 32 → balanceOf s.accounts (mine, asset) ≤ balanceOf t.accounts (mine, asset) +
      (sent.map fun x => if x.known.state.currency.asset = asset then x.command.much else 0).sum + without me (mine, asset) txs) ∧
    ∀ x ∈ sent, ∃ who ∈ x.known.state.others, who.key = x.command.to ∧ x.sentence = ⟨.action, labelOf x.known.state who x.command.much, [], none, "en"⟩ ∧
      0 < x.command.much ∧ x.command.much ≤ x.known.state.me.has := by
  have all := writes.from_press_capped run onces (mine := mine) history good timely forward only fun x hx once b h => by
    simp only [writes] at h
    split at h
    · obtain ⟨payee, mine', ask, _, told, rfl⟩ := deal_parts h
      refine ⟨rfl, fun asset hsz a ha _ => ?_⟩
      cases List.mem_singleton.mp ha
      obtain ⟨first, input, _, _, eqAsk⟩ := _root_.Person.told_ok told
      dsimp only at eqAsk
      obtain ⟨caps, hcap, hle⟩ := capOf_bounded (theirs x hx).2 (theirs x hx).1 hsz
      exact ⟨caps, by rw [eqAsk]; exact hcap, hle⟩
    · cases h
  refine ⟨all.1, fun x hx => ?_⟩
  obtain ⟨who, there, eqKey, eqW, pos, enough, _⟩ := means_sound (me := x.known.me) (all.2 x hx)
  exact ⟨who, there, eqKey, eqW, pos, enough⟩

end Pay

namespace Account
open Ui OnLedger ChronologLedger ChronologLedger.Window ChronologLedger.Review

/-- What a command's words give of what its owner has: a payment to whom they pay, an offer into an account that is theirs under its terms (`tells_its_account`). -/
def Command.free : Command → Nat
  | .pay _ much | .offer much _ _ => much
  | .allow _ _ _ | .takeBack _ => 0
def State.takes (s : State) (c : Command) (r : ResourceId) : Nat := if s.currency.asset = r then c.free else 0

def writes : Writes rules where
  me s := s.me.key
  program s := s.own.program
  takes := State.takes
  -- What is offered lies under another program than their account
  given s := s.termsProgram ≠ s.own.program
  deal s c once := c.deal s once
  bytes_is _ _ _ := rfl
  says s c once b h given _ r x hx _ under := by
    have of (w : _root_.Person.Act) (pays : List Pays) (maxGives : Option (List GivesCap)) (q : PrincipalId × Ask) (is : _root_.Person.told s.own s.me.key w pays maxGives = some q) (x_is : x = q.2)
        (sources : List Source) (le : w.leaves sources (q.1, r) ≤ s.takes c r) :
        ∃ (w : _root_.Person.Act) (input : ByteArray), _root_.Person.written w.value = some input ∧ x.input = some input ∧
          w.leaves sources ((_root_.Person.at_ s.own.program s.me.key).getD ByteArray.empty, r) ≤ s.takes c r := x_is ▸ told_says is le
    -- An account of something offered is not theirs: it is under another program
    have not_lot {at_ first pays input} : x ≠ asideAsk s at_ first pays input := fun e => given (by rw [e] at under; exact under)
    cases c with
    | pay to much =>
      simp only [Command.deal] at h
      split at h
      · obtain ⟨payee, mine, ask, _, is, rfl⟩ := Pay.deal_parts h
        refine of _ _ _ _ is (List.mem_singleton.mp hx) _ ?_
        show (Pay.paying much payee).leaves [.account (mine, s.currency.asset)] (mine, r) ≤ _
        rw [Pay.paying_leaves]; exact Nat.le_refl _
      · cases h
    | offer give least days =>
      simp only [Command.deal] at h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨⟨mine, _⟩, _, terms, _, ⟨mine', own⟩, is, rfl⟩ := h
        rcases List.mem_cons.mp hx with e | e
        · exact absurd e not_lot
        · refine of _ _ _ _ is (List.mem_singleton.mp e) _ ?_
          simp [entry, Pay.Where.entry, _root_.Person.Act.leaves, State.takes, Command.free]
      · cases h
    | allow to much days =>
      simp only [Command.deal] at h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨holder, _, ⟨mine, own⟩, is, rfl⟩ := h
        exact of _ _ _ _ is (List.mem_singleton.mp hx) _ (by simp [_root_.Person.Act.leaves])
      · cases h
    | takeBack id =>
      simp only [Command.deal, Option.bind_eq_some_iff] at h
      obtain ⟨a, _, h⟩ := h
      split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨mine, own⟩, is, rfl⟩ := h
        exact of _ _ _ _ is (List.mem_singleton.mp hx) _ (by simp [_root_.Person.Act.leaves])
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨⟨mine, own⟩, is, input, _, rfl⟩ := h
        rcases List.mem_cons.mp hx with e | e
        · exact of _ _ _ _ is e _ (by simp [_root_.Person.Act.leaves])
        · exact absurd (List.mem_singleton.mp e) not_lot

/-- **From the press to the ledger**, for any app over these rules: what leaves their account on their key's word is at most what the commands give that passed the
    Guard, and each of them is what the owner says. What somebody takes by an allowance is counted apart, and the account's program holds it to that. -/
theorem from_press_to_ledger {p : App rules} {tr : List (TraceEvent rules)} {sent : List (Sent rules)} {k : Known rules} {m : p.Model}
    (run : Guard.Run p tr sent k m) (onces : List Digest32) {me mine : PrincipalId} {program : Digest32} (my : _root_.Person.at_ program me = some mine)
    (theirs : ∀ x ∈ sent, x.known.state.me.key = me ∧ x.known.state.own.program = program ∧ x.known.state.termsProgram ≠ program)
    {s t : LedgerState} {txs : List Step} {ms : Nat} (history : ChronologLedger.Run s txs t) (good : Good s) (timely : Timely s ms) (forward : Forward ms txs)
    (only : OnlyMade me (writes.all sent onces) txs) (obeys : Obeys program mine txs) :
    (∀ asset, balanceOf s.accounts (mine, asset) ≤ balanceOf t.accounts (mine, asset) + (sent.map fun x => x.known.state.takes x.command asset).sum +
      without me (mine, asset) txs) ∧ ∀ x ∈ sent, means x.known.state x.known.me x.command = some x.sentence :=
  writes.from_press run onces my (fun x hx => ⟨(theirs x hx).1, (theirs x hx).2.1, show x.known.state.termsProgram ≠ x.known.state.own.program from
    (theirs x hx).2.1 ▸ (theirs x hx).2.2⟩) history good timely forward only obeys

end Account

namespace Pool
open Ui OnLedger ChronologLedger ChronologLedger.Window ChronologLedger.Review

/-- What a pool command's words give: for a `swap`, `brings` of the input asset; for `leave`, `shares` of the pool share asset. -/
def State.takes (s : State) : Command → ResourceId → Nat
  | .swap side brings _, r => if (if side = 0 then s.assetA.asset else s.assetB.asset) = r then brings else 0
  | .leave shares, r => if s.shareAsset = r then shares else 0
  | .collect, _ => 0

def writes : Writes rules where
  me s := s.meKey
  program s := s.own.program
  takes := State.takes
  -- A pool is another program than their account
  given s := s.poolProgram ≠ s.own.program
  deal s c once := c.deal s once
  bytes_is _ _ _ := rfl
  says s c once b h given _ r x hx _ under := by
    have not_pool {input pays} : x ≠ poolAsk s input pays := fun e => given (by rw [e] at under; exact under)
    cases c with
    | swap side brings least =>
      simp only [Command.deal] at h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨⟨_, _⟩, _, input, _, ⟨mine, own⟩, is, rfl⟩ := h
        rcases List.mem_cons.mp hx with e | e
        · exact absurd e not_pool
        · cases List.mem_singleton.mp e
          refine told_says is ?_
          simp [entry, bringing, _root_.Person.Act.leaves, State.takes]
      · cases h
    | leave shares =>
      simp only [Command.deal] at h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨⟨_, _⟩, _, input, _, ⟨mine, own⟩, is, rfl⟩ := h
        rcases List.mem_cons.mp hx with e | e
        · exact absurd e not_pool
        · cases List.mem_singleton.mp e
          refine told_says is ?_
          simp [entry, bringing, _root_.Person.Act.leaves, State.takes]
      · cases h
    | collect =>
      simp only [Command.deal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, _, ⟨_, _⟩, _, input, _, rfl⟩ := h
      exact absurd (List.mem_singleton.mp hx) not_pool

/-- **From the press to the ledger, for ANY pool app under the Guard:**
    what leaves their account (input assets or pool shares) on their key's word is at most the sum of swaps and leaves that passed
    the Guard, and every one carried the owner's truthful `Pool.means` sheet. -/
theorem from_press_to_ledger {p : App rules} {tr : List (TraceEvent rules)} {sent : List (Sent rules)} {k : Known rules} {m : p.Model}
    (run : Guard.Run p tr sent k m) (onces : List Digest32) {me mine : PrincipalId} {program : Digest32} (my : _root_.Person.at_ program me = some mine)
    (theirs : ∀ x ∈ sent, x.known.state.meKey = me ∧ x.known.state.own.program = program ∧ x.known.state.poolProgram ≠ program)
    {s t : LedgerState} {txs : List Step} {ms : Nat} (history : ChronologLedger.Run s txs t) (good : Good s) (timely : Timely s ms) (forward : Forward ms txs)
    (only : OnlyMade me (writes.all sent onces) txs) (obeys : Obeys program mine txs) :
    (∀ asset, balanceOf s.accounts (mine, asset) ≤ balanceOf t.accounts (mine, asset) + (sent.map fun x => x.known.state.takes x.command asset).sum +
      without me (mine, asset) txs) ∧ ∀ x ∈ sent, means x.known.state x.known.me x.command = some x.sentence :=
  writes.from_press run onces my (fun x hx => ⟨(theirs x hx).1, (theirs x hx).2.1, show x.known.state.poolProgram ≠ x.known.state.own.program from
    (theirs x hx).2.1 ▸ (theirs x hx).2.2⟩) history good timely forward only obeys

end Pool

namespace Pocket
open Ui OnLedger ChronologLedger ChronologLedger.Window ChronologLedger.Review

/-- What a command's words give of their account on the passkey's word: a payment that goes through the window. What a device pays is counted apart. -/
def State.takes (s : State) : Command → ResourceId → Nat
  | .pay p, r => if s.pay.currency.asset = r then p.much else 0
  | .allow _ _ _, _ | .stop _, _ => 0

def writes : Writes rules where
  me s := s.pay.me.key
  program s := s.pay.own.program
  takes := State.takes
  -- The device's key is not their passkey
  given s := s.device ≠ s.pay.me.key
  deal s c once := c.deal s once
  bytes_is _ _ _ := rfl
  says s c once b h given signs r x hx _ _ := by
    -- What the passkey tells the account moves nothing
    have said {w : _root_.Person.Act} (none_ : w.gives = []) (h : tells s once w = some b) :
        ∃ (w : _root_.Person.Act) (input : ByteArray), _root_.Person.written w.value = some input ∧ x.input = some input ∧
          w.leaves b.sources ((_root_.Person.at_ s.pay.own.program s.pay.me.key).getD ByteArray.empty, r) ≤ s.takes c r := by
      simp only [tells, Option.map_eq_some_iff] at h
      obtain ⟨⟨mine, own⟩, is, rfl⟩ := h
      cases List.mem_singleton.mp hx
      exact told_says is (by simp [_root_.Person.Act.leaves, none_])
    cases c with
    | pay p =>
      simp only [Command.deal] at h
      split at h
      · split at h
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          obtain ⟨_, _, _, _, _, _, rfl⟩ := h
          exact absurd (List.mem_singleton.mp signs).symm given
        · obtain ⟨payee, mine, ask, _, is, rfl⟩ := Pay.deal_parts h
          cases List.mem_singleton.mp hx
          refine told_says is ?_
          show (Pay.paying p.much payee).leaves [.account (mine, s.pay.currency.asset)] (mine, r) ≤ _
          rw [Pay.paying_leaves]; exact Nat.le_refl _
      · cases h
    | allow total each days =>
      simp only [Command.deal] at h
      split at h
      · exact said rfl h
      · cases h
    | stop id =>
      simp only [Command.deal, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, h⟩ := h
      exact said rfl h

/-- **From the press to the ledger**, for any app over these rules: what leaves their account on the passkey's word is at most what they paid in the window. What a
    device pays is what `without` counts, and how much that can be the account's program holds; each command is what the owner says of it. -/
theorem from_press_to_ledger {p : App rules} {tr : List (TraceEvent rules)} {sent : List (Sent rules)} {k : Known rules} {m : p.Model}
    (run : Guard.Run p tr sent k m) (onces : List Digest32) {me mine : PrincipalId} {program : Digest32} (my : _root_.Person.at_ program me = some mine)
    (theirs : ∀ x ∈ sent, x.known.state.pay.me.key = me ∧ x.known.state.pay.own.program = program ∧ x.known.state.device ≠ me)
    {s t : LedgerState} {txs : List Step} {ms : Nat} (history : ChronologLedger.Run s txs t) (good : Good s) (timely : Timely s ms) (forward : Forward ms txs)
    (only : OnlyMade me (writes.all sent onces) txs) (obeys : Obeys program mine txs) :
    (∀ asset, balanceOf s.accounts (mine, asset) ≤ balanceOf t.accounts (mine, asset) + (sent.map fun x => x.known.state.takes x.command asset).sum +
      without me (mine, asset) txs) ∧ ∀ x ∈ sent, means x.known.state x.known.me x.command = some x.sentence :=
  writes.from_press run onces my (fun x hx => ⟨(theirs x hx).1, (theirs x hx).2.1, show x.known.state.device ≠ x.known.state.pay.me.key from
    (theirs x hx).1 ▸ (theirs x hx).2.2⟩) history good timely forward only obeys

end Pocket

namespace AgentControl
open Ui OnLedger ChronologLedger ChronologLedger.Window ChronologLedger.Review

/-- What a command's words give of their account: money that is put in, and nothing else. -/
def State.takes (s : State) : Command → ResourceId → Nat
  | .fund much, r => if s.asset = r then much else 0
  | _, _ => 0

def writes : Writes rules where
  me s := s.meKey
  program s := s.own.program
  takes := State.takes
  -- The agent's purse is another program than their account
  given s := s.program ≠ s.own.program
  deal s c once := c.deal s once
  bytes_is _ _ _ := rfl
  says s c once b h given _ r x hx _ under := by
    have not_purse (is : x.program = s.program) : False := given (is.symm.trans under)
    have owners {once' input paid} (e : b = ownerSays s once' input paid) : False := by
      subst e; cases List.mem_singleton.mp hx; exact not_purse rfl
    cases c with
    | fund much =>
      simp only [Command.deal] at h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨input, _, ⟨mine, own⟩, is, rfl⟩ := h
        rcases List.mem_cons.mp hx with e | e
        · exact (not_purse (by rw [e])).elim
        · cases List.mem_singleton.mp e
          refine told_says is ?_
          simp [funding, _root_.Person.Act.leaves, State.takes]
      · cases h
    | stop =>
      simp only [Command.deal] at h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨_, _, _, _, rfl⟩ := h
        exact (owners rfl).elim
      · simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact (owners rfl).elim
    | limits each period =>
      simp only [Command.deal] at h
      split at h
      · simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact (owners rfl).elim
      · cases h
    | pause => simp only [Command.deal, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact (owners rfl).elim
    | resume => simp only [Command.deal, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact (owners rfl).elim

/-- **From the press to the ledger, for ANY app over these rules under the Guard:** what leaves their account on their key's word is at most the money they put into
    the purse. Whatever the agent does takes nothing from its owner but what is in the purse already. -/
theorem from_press_to_ledger {p : App rules} {tr : List (TraceEvent rules)} {sent : List (Sent rules)} {k : Known rules} {m : p.Model}
    (run : Guard.Run p tr sent k m) (onces : List Digest32) {me mine : PrincipalId} {program : Digest32} (my : _root_.Person.at_ program me = some mine)
    (theirs : ∀ x ∈ sent, x.known.state.meKey = me ∧ x.known.state.own.program = program ∧ x.known.state.program ≠ program)
    {s t : LedgerState} {txs : List Step} {ms : Nat} (history : ChronologLedger.Run s txs t) (good : Good s) (timely : Timely s ms) (forward : Forward ms txs)
    (only : OnlyMade me (writes.all sent onces) txs) (obeys : Obeys program mine txs) :
    (∀ asset, balanceOf s.accounts (mine, asset) ≤ balanceOf t.accounts (mine, asset) + (sent.map fun x => x.known.state.takes x.command asset).sum +
      without me (mine, asset) txs) ∧ ∀ x ∈ sent, means x.known.state x.known.me x.command = some x.sentence :=
  writes.from_press run onces my (fun x hx => ⟨(theirs x hx).1, (theirs x hx).2.1, show x.known.state.program ≠ x.known.state.own.program from
    (theirs x hx).2.1 ▸ (theirs x hx).2.2⟩) history good timely forward only obeys

end AgentControl

namespace Shared
open Ui OnLedger ChronologLedger ChronologLedger.Window ChronologLedger.Review

/-- What a command's words give of their account: money that is put in, and nothing else. What the shared account pays is the shared account's. -/
def State.takes (s : State) : Command → ResourceId → Nat
  | .putIn much, r => if s.asset = r then much else 0
  | _, _ => 0

theorem plan_asks {s : State} {word : Option ByteArray} {fuel : Option Nat} {once to : ByteArray} {much : Nat} {signers : List PrincipalId} {b : Deal}
    (h : s.plan word fuel once to much signers = some b) : ∀ a ∈ b.asks, a.at_ = s.account := by
  simp only [State.plan, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  intro a ha; cases List.mem_singleton.mp ha; rfl
theorem says_asks {s : State} {once : Digest32} {word planOnce to : ByteArray} {fuel : Option Nat} {much : Nat} {b : Deal}
    (h : s.says once word fuel planOnce to much = some b) : ∀ a ∈ b.asks, a.at_ = s.account := by
  simp only [State.says, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  intro a ha; cases List.mem_singleton.mp ha; rfl

def writes : Writes rules where
  me s := s.meKey
  program s := s.own.program
  takes := State.takes
  -- The shared account is not theirs alone
  given s := s.account ≠ (_root_.Person.at_ s.own.program s.meKey).getD ByteArray.empty
  deal s c once := c.deal s once
  bytes_is _ _ _ := rfl
  says s c once b h given _ r x hx at_ _ := by
    have shared (is : x.at_ = s.account) : False := given (is.symm.trans at_)
    cases c with
    | pay to much =>
      simp only [Command.deal] at h
      split at h
      · split at h
        · exact (shared (plan_asks h x hx)).elim
        · exact (shared (says_asks h x hx)).elim
      · cases h
    | agree id =>
      simp only [Command.deal, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, h⟩ := h
      split at h
      · split at h
        · exact (shared (plan_asks h x hx)).elim
        · exact (shared (says_asks h x hx)).elim
      · cases h
    | takeBack id =>
      simp only [Command.deal, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, _, _, _, rfl⟩ := h
      cases List.mem_singleton.mp hx
      exact (shared rfl).elim
    | putIn much =>
      simp only [Command.deal] at h
      split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨mine, own⟩, is, rfl⟩ := h
        cases List.mem_singleton.mp hx
        refine told_says is ?_
        simp [_root_.Person.Act.leaves, State.takes]
      · cases h

/-- **From the press to the ledger, for ANY app over these rules under the Guard:** what leaves their own account on their key's word is at most what they put in.
    Agreeing to what the shared account pays costs them nothing of their own. -/
theorem from_press_to_ledger {p : App rules} {tr : List (TraceEvent rules)} {sent : List (Sent rules)} {k : Known rules} {m : p.Model}
    (run : Guard.Run p tr sent k m) (onces : List Digest32) {me mine : PrincipalId} {program : Digest32} (my : _root_.Person.at_ program me = some mine)
    (theirs : ∀ x ∈ sent, x.known.state.meKey = me ∧ x.known.state.own.program = program ∧ x.known.state.account ≠ mine)
    {s t : LedgerState} {txs : List Step} {ms : Nat} (history : ChronologLedger.Run s txs t) (good : Good s) (timely : Timely s ms) (forward : Forward ms txs)
    (only : OnlyMade me (writes.all sent onces) txs) (obeys : Obeys program mine txs) :
    (∀ asset, balanceOf s.accounts (mine, asset) ≤ balanceOf t.accounts (mine, asset) + (sent.map fun x => x.known.state.takes x.command asset).sum +
      without me (mine, asset) txs) ∧ ∀ x ∈ sent, means x.known.state x.known.me x.command = some x.sentence :=
  writes.from_press run onces my (fun x hx => ⟨(theirs x hx).1, (theirs x hx).2.1, show x.known.state.account ≠ (_root_.Person.at_ x.known.state.own.program x.known.state.meKey).getD ByteArray.empty by
    rw [(theirs x hx).2.1, (theirs x hx).1, my]; exact (theirs x hx).2.2⟩) history good timely forward only obeys

end Shared

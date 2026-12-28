import OnLedger
open Ui ChronologLedger ChronologLedger.Window ChronologLedger.Review

/-!
# All of somebody's money, over any number of ledgers (Spec 21 §5)

`Account` for each ledger that somebody has money on, under the name that the page gives it. Nothing is proved of one of them anew: what a ledger is sent is just what `Account` alone would send it
(`App.many_part`). A deal over two ledgers stays two transactions, since no signature makes two logs act as one.
-/

namespace Wallet

def rules : Signed := Account.rules.many

/-- What is said of an account stands on a button or on a sheet. -/
theorem plain : Account.rules.Plain := by
  intro s me c w h
  cases c <;> simp only [Account.rules, Account.means] at h
  case pay to much =>
    split at h
    · cases h
    obtain ⟨p, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> cases h
    split
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl rfl
  case offer give least days => split at h <;> cases h; exact .inl rfl
  case allow to much days =>
    split at h
    · cases h
    obtain ⟨p, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> cases h; exact .inl rfl
  case takeBack id =>
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
    split
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl rfl

/-- **Same words, same transaction**, and on the same ledger: its name is among the words. -/
theorem same_effect : rules.SameEffect := Signed.many_same_effect plain Account.same_effect

def app : App rules := Account.app.many
def promise : HistoryLaw rules := quiet rules
/-- **Nothing goes out by itself**, whatever ledgers there are. -/
theorem keeps : app.KeepsHistory promise := (App.Quiet.many fun k m => Account.silent k m).keeps

/-- What of all that was sent is for the ledger of this name. -/
def sentTo (name : String) (sent : List (Sent rules)) : List (Sent Account.rules) := sent.filterMap (App.manySent name)

/-- **From the press to each ledger:** what leaves what somebody has free on one of them is at most what they pressed under its name, whatever they do on the others. -/
theorem from_press_to_ledger {tr : List (TraceEvent rules)} {sent : List (Sent rules)} {k : Known rules} {m : app.Model} (run : Guard.Run app tr sent k m) (name : String) (one : Known Account.rules)
    (onces : List Digest32) {s t : LedgerState} {me : PrincipalId} {txs : List Step} {ms : Nat}
    (history : ChronologLedger.Run s txs t) (good : Good s) (timely : Timely s ms) (forward : Forward ms txs) (only : OnLedger.OnlyMade me (Account.writes.all (sentTo name sent) onces) txs) :
    (∀ asset, balanceOf s.accounts (me, asset) ≤ balanceOf t.accounts (me, asset) + ((sentTo name sent).map fun x => x.known.state.takes (me, asset) x.command).sum) ∧
    ∀ x ∈ sentTo name sent, Account.means x.known.state x.known.me x.command = some x.sentence :=
  let ⟨_, alone⟩ := (App.many_part plain Account.app name).run run one
  Account.from_press_to_ledger alone onces history good timely forward only

/-- **It is signed for that ledger alone.** The transaction names the ledger under whose name it was pressed, and every other one refuses it. -/
theorem for_that_ledger {s : rules.State} {me : String} {c : rules.Command} {w : Sentence} (h : rules.means s me c = some w) :
    ∃ x, At.find s c.name = some x ∧ ∀ once, rules.bytes s c once = c.it.bytes x.state once ∧ ∀ b, c.it.deal x.state once = some b → b.logId = x.state.currency.logId ∧ b.domainId = x.state.currency.domainId := by
  obtain ⟨_, x, found, _, _, _, bytes⟩ := Signed.many_sound h
  refine ⟨x, found, fun once => ⟨bytes once, fun b is => ?_⟩⟩
  cases h : c.it <;> simp only [h, Account.Command.deal] at is
  case pay => split at is <;> cases is; exact ⟨rfl, rfl⟩
  case takeBack id =>
    obtain ⟨a, _, is⟩ := Option.bind_eq_some_iff.mp is
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp is; exact ⟨rfl, rfl⟩
  all_goals
    split at is
    · simp only [Account.setAside, Option.map_eq_some_iff] at is
      obtain ⟨_, _, rfl⟩ := is; exact ⟨rfl, rfl⟩
    · cases is

end Wallet

/-- info: 'Wallet.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Wallet.keeps
/-- info: 'Wallet.same_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Wallet.same_effect
/-- info: 'Wallet.from_press_to_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Wallet.from_press_to_ledger
/-- info: 'Wallet.for_that_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Wallet.for_that_ledger

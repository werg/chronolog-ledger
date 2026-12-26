import Pocket
import People
import Keeper
open Ui

/-!
# A page with money of its own (Spec 19 §7)

Its owner begins a currency and says who is here, who may join and which version of the app it is, everybody says which passkey is theirs, and people pay one another: small amounts at once, up to a limit that they set, and all else
in the window of their passkey. It is three apps with what is proved of each: `Keeper`, `People` and `Pocket`.
-/

namespace Money

def rules : Together := ⟨Pocket.rules, People.rules, Keeper.acts⟩

/-- **Same words, same effect**, for each of the three. -/
theorem same_effect : rules.SameEffect := ⟨Pocket.same_effect, People.same_effect, Keeper.same_effect⟩

/-- Whether the passkey in use here is already in the directory. -/
def listed (s : People.State) : Bool := s.people.any (·.key = s.mine)
def app : App rules := .together Pocket.app People.app Keeper.app fun k _ =>
  if !k.state.log.money.begun then [.log] else if listed k.state.topic then [.ledger, .log] else [.topic, .ledger, .log]

def promise : HistoryLaw rules := quiet rules
/-- **The app keeps the whole-history law**, since each of the three is quiet. -/
theorem keeps : app.KeepsHistory promise := (App.Quiet.together Pocket.silent People.silent Keeper.silent).keeps

/-- **Nothing can be paid before the owner has begun:** the screen has no more on it than `Begin`. -/
theorem only_begins {k : Known (rules : World)} {m : app.Model} {words : List String} {kind : PlaceKind} {c : (rules : World).Command} {after : Option app.Happens}
    (new : k.state.log.money.begun = false) (did : (app.view k m).Did words (.send kind c after)) : ∀ p, c ≠ .ledger p := by
  rintro p rfl
  simpa [new] using (App.together_did did).1

/-- **Pressing twice pays once**, on this page as in `Pocket`. -/
theorem no_second {k : Known (rules : World)} {m : app.Model} {words : List String} {kind : PlaceKind} {c : Pocket.Command} {after : Option app.Happens}
    (was : m.ledger.pay.last ≠ none) (did : (app.view k m).Did words (.send kind (.ledger c) after)) : False :=
  let ⟨_, _, did⟩ := App.together_did did
  Pocket.no_second was did

end Money

/-- info: 'Money.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Money.keeps
/-- info: 'Money.same_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Money.same_effect

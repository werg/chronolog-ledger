import Begin
import Members
open Ui

/-! # What the owner of a page with money does to the page itself: gives it its money, once, and removes people (Spec 19 §4) -/

namespace Keeper

structure State where
  money : Begin.State
  people : Members.State
inductive Command
  | money (c : Begin.Command)
  | people (c : Members.Command)

/-- Their balance is their passkey's, and nobody takes it. -/
def also : List Field := [⟨"Their money", "It stays theirs, but they can\u2019t pay with it on this page while they are out"⟩]
def acts : Acts where
  State := State
  Command := Command
  means s me
    | .money c => Begin.means s.money me c
    | .people c => Members.means also s.people me c

/-- **Same words, same act**, for both: no words of the one are words of the other. -/
theorem same_effect : acts.SameEffect := by
  intro s me c₁ c₂ w h₁ h₂
  have apart {b : Begin.Command} {c : Members.Command} (hb : Begin.means s.money me b = some w) (hc : Members.means also s.people me c = some w) : False := by
    simp only [Begin.means] at hb
    split at hb <;> try cases hb
    simp only [Members.means] at hc
    split at hc <;> try cases hc
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp hc
    simp [Members.sentence] at e
  cases c₁ <;> cases c₂
  · exact congrArg _ (Begin.same_effect s.money me _ _ w h₁ h₂)
  · exact (apart h₁ h₂).elim
  · exact (apart h₂ h₁).elim
  · exact congrArg _ (Members.same_effect also s.people me _ _ w h₁ h₂)

structure Model where
  money : Begin.Model := {}
  people : Members.Model := {}
inductive Happens
  | money (it : Begin.Happens)
  | people (it : Members.Happens)

/-- Until there is money, that is what stands there. -/
def app : App acts where
  Model := Model
  Happens := Happens
  start := {}
  next k m
    | .money e => { m with money := Begin.app.next ⟨k.state.money, k.me⟩ m.money e }
    | .people e => { m with people := (Members.app also).next ⟨k.state.people, k.me⟩ m.people e }
  answered m c why := match c with
    | .money c => { m with money := Begin.app.answered m.money c why }
    | .people c => { m with people := (Members.app also).answered m.people c why }
  view k m := if k.state.money.begun then ((Members.app also).view ⟨k.state.people, k.me⟩ m.people).map .people .people
    else (Begin.app.view ⟨k.state.money, k.me⟩ m.money).map .money .money

theorem silent : app.Quiet := fun k m => by
  simp only [app]
  split
  · exact ⟨(View.map_links _).trans (Members.silent also _ _).1, (View.map_fetches _).trans (Members.silent also _ _).2⟩
  · exact ⟨(View.map_links _).trans (Begin.silent _ _).1, (View.map_fetches _).trans (Begin.silent _ _).2⟩

end Keeper
/-- info: 'Keeper.same_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Keeper.same_effect

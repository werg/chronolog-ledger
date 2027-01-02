import Begin
import Owner
open Ui

/-! # What the owner of a page with money does to the page itself: gives it its money, once, and all that an owner of any page does (Spec 19 §3) -/

namespace Keeper

structure State where
  money : Begin.State
  page : Owner.State
inductive Command
  | money (c : Begin.Command)
  | page (c : Owner.Command)

/-- Their balance is their passkey's, and nobody takes it. -/
def also : List Field := [⟨"Their money", "It stays theirs, but they can\u2019t pay with it on this page while they are out"⟩]
def acts : Acts where
  State := State
  Command := Command
  means s me
    | .money c => Begin.means s.money me c
    | .page c => Owner.means also s.page me.who c
  why s me
    | .money c => some (Begin.why s.money me c)
    | .page _ => none

/-- **Same words, same act**, for both: no words of the one are words of the other. -/
theorem same_effect : acts.SameEffect := by
  intro s me c₁ c₂ w h₁ h₂
  have apart {b : Begin.Command} {c : Owner.Command} (hb : Begin.means s.money me b = some w) (hc : Owner.means also s.page me.who c = some w) : False := by
    simp only [Begin.means] at hb
    split at hb <;> cases hb
    exact absurd (Owner.titled hc) (show "Give this page its money" ∉ Owner.titles by decide)
  cases c₁ <;> cases c₂
  · exact congrArg _ (Begin.same_effect s.money me _ _ w h₁ h₂)
  · exact (apart h₁ h₂).elim
  · exact (apart h₂ h₁).elim
  · exact congrArg _ (Owner.same_effect also s.page me _ _ w h₁ h₂)

structure Model where
  money : Begin.Model := {}
  page : (Owner.app also).Model := {}
inductive Happens
  | money (it : Begin.Happens)
  | page (it : Owner.Happens)

/-- Until there is money, that is what stands there. -/
def app : App acts where
  Model := Model
  Happens := Happens
  start := {}
  next k m
    | .money e => { m with money := Begin.app.next ⟨k.state.money, k.me⟩ m.money e }
    | .page e => { m with page := (Owner.app also).next ⟨k.state.page, k.me⟩ m.page e }
  answered m c why := match c with
    | .money c => { m with money := Begin.app.answered m.money c why }
    | .page c => { m with page := (Owner.app also).answered m.page c why }
  view k m := if k.state.money.begun then ((Owner.app also).view ⟨k.state.page, k.me⟩ m.page).map .page .page
    else (Begin.app.view ⟨k.state.money, k.me⟩ m.money).map .money .money

theorem silent : app.Quiet := fun k m => by
  simp only [app]
  split
  · exact ⟨(View.map_links _).trans (Owner.silent also _ _).1, (View.map_fetches _).trans (Owner.silent also _ _).2⟩
  · exact ⟨(View.map_links _).trans (Begin.silent _ _).1, (View.map_fetches _).trans (Begin.silent _ _).2⟩

end Keeper
/-- info: 'Keeper.same_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Keeper.same_effect

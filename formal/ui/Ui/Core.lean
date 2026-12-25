/-! # What is on the screen: components, and nothing else -/

namespace Ui

/-- A trusted part of an interface. An app says what it is given (`Props`) and hears what somebody did with it (`Event`). -/
structure Component where
  name : String
  Props : Type
  Event : Type
  /-- The words that somebody finds on it, perhaps after scrolling. -/
  shows : Props → List String
  /-- Whether somebody can do that while it shows this, and then the words on what they acted on. A device asks it of every event before anything comes of that. -/
  acts : Props → Event → Option (List String)

/-- What an app has on the screen. `E` is what can happen in it. -/
inductive View (E : Type) : Type 1
  | nothing
  | both (a b : View E)
  /-- A component, what comes of its events, and what lies in it. -/
  | use (c : Component) (props : c.Props) (on : c.Event → Option E) (inside : View E)
  /-- Among others of its kind it is this one, wherever it stands. -/
  | named (key : String) (a : View E)

variable {E : Type}

def View.all (xs : List (View E)) : View E := xs.foldr .both .nothing
def View.each {A : Type} (xs : List A) (key : A → String) (f : A → View E) : View E := .all (xs.map fun a => .named (key a) (f a))
def View.when (b : Bool) (v : View E) : View E := if b then v else .nothing

/-- A component is somewhere on the screen. -/
inductive View.Has (c : Component) (props : c.Props) (on : c.Event → Option E) : View E → Prop
  | here {i} : Has c props on (.use c props on i)
  | left {a b} : Has c props on a → Has c props on (.both a b)
  | right {a b} : Has c props on b → Has c props on (.both a b)
  | inside {d p o i} : Has c props on i → Has c props on (.use d p o i)
  | named {k a} : Has c props on a → Has c props on (.named k a)

/-- Words are somewhere on the screen. -/
def View.Says (v : View E) (s : String) : Prop := ∃ c props on, v.Has c props on ∧ s ∈ c.shows props

/-- Somebody did something with what is on the screen: `words` stood on what they acted on, and `e` comes of it. -/
inductive View.Did (v : View E) (words : List String) (e : E) : Prop
  | by_ {c props on} (ev : c.Event) (has : v.Has c props on) (acts : c.acts props ev = some words) (on_ : on ev = some e)

-- What somebody can do with a screen is what they can do with its parts. With these `simp only` takes an app's `view` apart
theorem View.did_nothing_iff {words} {e : E} : (View.nothing).Did words e ↔ False := by
  constructor
  · rintro ⟨_, h, _, _⟩; cases h
  · exact False.elim
theorem View.did_both_iff {a b : View E} {words e} : (View.both a b).Did words e ↔ a.Did words e ∨ b.Did words e := by
  constructor
  · rintro ⟨ev, h, x, y⟩
    cases h with
    | left h => exact .inl ⟨ev, h, x, y⟩
    | right h => exact .inr ⟨ev, h, x, y⟩
  · rintro (⟨ev, h, x, y⟩ | ⟨ev, h, x, y⟩)
    · exact ⟨ev, h.left, x, y⟩
    · exact ⟨ev, h.right, x, y⟩
theorem View.did_named_iff {k} {a : View E} {words e} : (View.named k a).Did words e ↔ a.Did words e :=
  by
  constructor
  · rintro ⟨ev, h, x, y⟩; cases h with | named h => exact ⟨ev, h, x, y⟩
  · rintro ⟨ev, h, x, y⟩; exact ⟨ev, h.named, x, y⟩
theorem View.did_use_iff {c : Component} {p o i} {words} {e : E} : (View.use c p o i).Did words e ↔ (∃ ev, c.acts p ev = some words ∧ o ev = some e) ∨ i.Did words e := by
  constructor
  · rintro ⟨ev, h, x, y⟩
    cases h with
    | here => exact .inl ⟨ev, x, y⟩
    | inside h => exact .inr ⟨ev, h, x, y⟩
  · rintro (⟨ev, x, y⟩ | ⟨ev, h, x, y⟩)
    · exact ⟨ev, .here, x, y⟩
    · exact ⟨ev, h.inside, x, y⟩
theorem View.did_all_iff {xs : List (View E)} {words e} : (View.all xs).Did words e ↔ ∃ v ∈ xs, v.Did words e := by
  induction xs with
  | nil =>
    constructor
    · exact fun h => (did_nothing_iff.mp h).elim
    · rintro ⟨_, h, _⟩; cases h
  | cons x xs ih =>
    show (View.both x (View.all xs)).Did words e ↔ _
    rw [did_both_iff, ih]; simp
theorem View.did_each_iff {A : Type} {xs : List A} {key} {f : A → View E} {words e} : (View.each xs key f).Did words e ↔ ∃ a ∈ xs, (f a).Did words e := by
  simp only [View.each, did_all_iff, List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, h, rfl⟩, d⟩; exact ⟨a, h, did_named_iff.mp d⟩
  · rintro ⟨a, h, d⟩; exact ⟨_, ⟨a, h, rfl⟩, did_named_iff.mpr d⟩
theorem View.did_when_iff {b : Bool} {v : View E} {words e} : (View.when b v).Did words e ↔ b = true ∧ v.Did words e := by
  cases b with
  | true => simp [View.when]
  | false => simp [View.when, did_nothing_iff]

-- And what it says is what its parts say
theorem View.says_nothing_iff {s} : (View.nothing : View E).Says s ↔ False := by
  constructor
  · rintro ⟨_, _, _, h, _⟩; cases h
  · exact False.elim
theorem View.says_both_iff {a b : View E} {s} : (View.both a b).Says s ↔ a.Says s ∨ b.Says s := by
  constructor
  · rintro ⟨c, p, o, h, x⟩
    cases h with
    | left h => exact .inl ⟨c, p, o, h, x⟩
    | right h => exact .inr ⟨c, p, o, h, x⟩
  · rintro (⟨c, p, o, h, x⟩ | ⟨c, p, o, h, x⟩)
    · exact ⟨c, p, o, h.left, x⟩
    · exact ⟨c, p, o, h.right, x⟩
theorem View.says_named_iff {k} {a : View E} {s} : (View.named k a).Says s ↔ a.Says s := by
  constructor
  · rintro ⟨c, p, o, h, x⟩; cases h with | named h => exact ⟨c, p, o, h, x⟩
  · rintro ⟨c, p, o, h, x⟩; exact ⟨c, p, o, h.named, x⟩
theorem View.says_use_iff {c : Component} {p o i} {s} : (View.use c p o i : View E).Says s ↔ s ∈ c.shows p ∨ i.Says s := by
  constructor
  · rintro ⟨d, q, o', h, x⟩
    cases h with
    | here => exact .inl x
    | inside h => exact .inr ⟨d, q, o', h, x⟩
  · rintro (x | ⟨d, q, o', h, x⟩)
    · exact ⟨c, p, o, .here, x⟩
    · exact ⟨d, q, o', h.inside, x⟩
theorem View.says_all_iff {xs : List (View E)} {s} : (View.all xs).Says s ↔ ∃ v ∈ xs, v.Says s := by
  induction xs with
  | nil =>
    constructor
    · exact fun h => (says_nothing_iff.mp h).elim
    · rintro ⟨_, h, _⟩; cases h
  | cons x xs ih =>
    show (View.both x (View.all xs)).Says s ↔ _
    rw [says_both_iff, ih]; simp

/-- `shown [view, …]`: that words are somewhere on a screen. It is left to show which component says them, if that isn't plain. -/
syntax "shown" "[" ident,* "]" : tactic
macro_rules
  | `(tactic| shown []) => `(tactic| simp [Ui.View.says_use_iff, Ui.View.says_all_iff, Ui.View.says_both_iff, Ui.View.says_named_iff, Ui.View.says_nothing_iff])
  | `(tactic| shown [$d]) => `(tactic| (unfold $d; shown []))
  | `(tactic| shown [$d, $ds,*]) => `(tactic| (unfold $d; shown [$ds,*]))

/-- `parts [view, …] at h`: what somebody can have done with a screen, one case for each component on it. -/
syntax "parts" "[" ident,* "]" "at" ident : tactic
macro_rules
  | `(tactic| parts [] at $h) => `(tactic| simp only [Ui.View.did_use_iff, Ui.View.did_all_iff, Ui.View.did_each_iff, Ui.View.did_when_iff, Ui.View.did_both_iff, Ui.View.did_named_iff,
      Ui.View.did_nothing_iff, List.mem_cons, List.not_mem_nil, or_false, false_or, exists_eq_or_imp, exists_eq_left] at $h:ident)
  | `(tactic| parts [$d] at $h) => `(tactic| (unfold $d at $h:ident; parts [] at $h))
  | `(tactic| parts [$d, $ds,*] at $h) => `(tactic| (unfold $d at $h:ident; parts [$ds,*] at $h))

end Ui

/-!
# A claim with a false end has a step that nobody can show (Spec 07 §3.1)

Whoever posts a state at a watch claims that the money book comes to it by so many steps. Home runs none of them by itself: it takes one that somebody asks about, and finds out whether it holds.
Here is why that is enough. **If each step of a claim can be shown, the book does come to its end** (`true_end`). So where it doesn't, there is a step that nobody can show (`false_claim`), and a
post about which that one was asked never stands (`never_stands`, proved of the Rust in `crates/contracts/dispute`).

`InTree` and `Shown` are `is_step` and `check_step` of `crates/contracts/watch/src/judge.rs`, rule by rule. What the book does is left open (`Takes`): it may be any at all. Nor is anything assumed of the
hashes: the other way out is two things with one hash, and the theorem has them in hand.
-/

namespace ChronologLedger
namespace Claims

structure Leaf (H : Type) where
  input : H
  after : H
  clock : Nat
  keys : Option H

/-- How a leaf and two halves are hashed. -/
structure Hashing (H : Type) where
  leaf : Leaf H → H
  node : H → H → H

/-- Two things with one hash. -/
inductive Clash {H : Type} (h : Hashing H) : Prop
  | leaf (a b : Leaf H) (apart : a ≠ b) (same : h.leaf a = h.leaf b)
  | node (a b c d : H) (apart : ¬(a = c ∧ b = d)) (same : h.node a b = h.node c d)

variable {H Input : Type}

/-- The root over `x` at place `i`, by what stands beside it on the way up. -/
def up (h : Hashing H) : Nat → H → List H → H
  | _, x, [] => x
  | i, x, s :: rest => up h (i / 2) (if i % 2 = 1 then h.node s x else h.node x s) rest

/-- `is_step`: the tree of `count` steps is as high as it has to be and no higher, and `l` stands in it at `i`. -/
structure InTree (h : Hashing H) (root : H) (count i : Nat) (l : Leaf H) (path : List H) : Prop where
  within : i < count
  wide : count ≤ 2 ^ path.length
  needed : path ≠ [] → 2 ^ (path.length - 1) < count
  root : up h i (h.leaf l) path = root

structure Claim (H : Type) where
  from_ : H
  fromMs : Nat
  to : H
  throughMs : Nat
  count : Nat
  steps : H

/-- What stood before step `i`, and when: the claim's beginning, or the step ahead of it. -/
inductive Before (h : Hashing H) (c : Claim H) : Nat → H → Nat → Prop
  | first : Before h c 0 c.from_ c.fromMs
  | next {i : Nat} (l : Leaf H) (path : List H) (there : InTree h c.steps c.count i l path) : Before h c (i + 1) l.after l.clock

/-- `check_step`: somebody can show step `i`. `Takes r input ms r'`: the book takes `input`, dated `ms`, at the state with root `r`, and comes to `r'`. -/
def Shown (h : Hashing H) (Takes : H → Input → Nat → H → Prop) (c : Claim H) (i : Nat) : Prop :=
  ∃ (l : Leaf H) (path : List H) (r : H) (ms : Nat) (input : Input),
    InTree h c.steps c.count i l path ∧ Before h c i r ms ∧ ms ≤ l.clock ∧ l.clock ≤ c.throughMs ∧ (i + 1 = c.count → l.after = c.to) ∧ Takes r input l.clock l.after

/-- The book comes from one state to the other, by steps whose dates never go back. -/
inductive Comes (Takes : H → Input → Nat → H → Prop) (r : H) (ms : Nat) : H → Nat → Prop
  | here : Comes Takes r ms r ms
  | step {r' r'' : H} {at_ then_ : Nat} (input : Input) (so : Comes Takes r ms r' at_) (later : at_ ≤ then_) (takes : Takes r' input then_ r'') : Comes Takes r ms r'' then_

/-- What a watch asks of every post: one without steps ends where it began. -/
def Formed (c : Claim H) : Prop := c.count = 0 → c.from_ = c.to ∧ c.fromMs ≤ c.throughMs

theorem up_inj {h : Hashing H} : ∀ {p q : List H} {i : Nat} {x y : H}, p.length = q.length → up h i x p = up h i y q → x = y ∨ Clash h
  | [], [], _, _, _, _, same => .inl same
  | s :: p, t :: q, i, x, y, long, same => by
    rcases up_inj (p := p) (q := q) (Nat.succ.inj long) same with e | c
    · by_cases odd : i % 2 = 1
      · simp only [odd, ↓reduceIte] at e
        by_cases both : s = t ∧ x = y
        · exact .inl both.2
        · exact .inr (.node s x t y both e)
      · simp only [odd, ↓reduceIte] at e
        by_cases both : x = y ∧ s = t
        · exact .inl both.1
        · exact .inr (.node x s y t both e)
    · exact .inr c

/-- A tree of so many steps has one height. -/
theorem one_height {h : Hashing H} {root : H} {count i j : Nat} {l m : Leaf H} {p q : List H} (a : InTree h root count i l p) (b : InTree h root count j m q) : p.length = q.length := by
  have no : ∀ {p q : List H}, count ≤ 2 ^ p.length → (q ≠ [] → 2 ^ (q.length - 1) < count) → ¬p.length < q.length := fun {p q} wide needed lt => by
    have some_ : q ≠ [] := by intro e; simp [e] at lt
    have := needed some_
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show p.length ≤ q.length - 1 by omega)
    omega
  have := no a.wide b.needed
  have := no b.wide a.needed
  omega

/-- **One place, one step.** Whoever shows a step shows the one that whoever shows the next has before it. -/
theorem one_step {h : Hashing H} {root : H} {count i : Nat} {l m : Leaf H} {p q : List H} (a : InTree h root count i l p) (b : InTree h root count i m q) : l = m ∨ Clash h := by
  rcases up_inj (one_height a b) (a.root.trans b.root.symm) with e | c
  · by_cases same : l = m
    · exact .inl same
    · exact .inr (.leaf l m same e)
  · exact .inr c

/-- The book comes to what stands at each place. -/
theorem comes_to {h : Hashing H} {Takes : H → Input → Nat → H → Prop} {c : Claim H} (all : ∀ i, i < c.count → Shown h Takes c i) :
    ∀ n, n < c.count → (∃ l path, InTree h c.steps c.count n l path ∧ Comes Takes c.from_ c.fromMs l.after l.clock ∧ l.clock ≤ c.throughMs ∧ (n + 1 = c.count → l.after = c.to)) ∨ Clash h
  | 0, lt => by
    obtain ⟨l, path, r, ms, input, there, before, later, through, last, takes⟩ := all 0 lt
    cases before
    exact .inl ⟨l, path, there, .step input .here later takes, through, last⟩
  | n + 1, lt => by
    obtain ⟨l, path, r, ms, input, there, before, later, through, last, takes⟩ := all (n + 1) lt
    cases before with | next m q ahead =>
    rcases comes_to all n (by omega) with ⟨m', q', there', so, _, _⟩ | c
    · rcases one_step ahead there' with e | c
      · subst e; exact .inl ⟨l, path, there, .step input so later takes, through, last⟩
      · exact .inr c
    · exact .inr c

/-- **If each step can be shown, the book comes to the end of the claim,** by steps dated from its beginning on and not after the state's own time. -/
theorem true_end {h : Hashing H} {Takes : H → Input → Nat → H → Prop} {c : Claim H} (formed : Formed c) (all : ∀ i, i < c.count → Shown h Takes c i) :
    (∃ ms, ms ≤ c.throughMs ∧ Comes Takes c.from_ c.fromMs c.to ms) ∨ Clash h := by
  by_cases none_ : c.count = 0
  · obtain ⟨same, through⟩ := formed none_
    exact .inl ⟨c.fromMs, through, same ▸ .here⟩
  · rcases comes_to all (c.count - 1) (by omega) with ⟨l, _, _, so, through, last⟩ | clash
    · exact .inl ⟨l.clock, through, last (by omega) ▸ so⟩
    · exact .inr clash

/-- **A claim with a false end has a step that nobody can show,** unless two things with one hash are known. Whoever watches asks about that one. -/
theorem false_claim {h : Hashing H} {Takes : H → Input → Nat → H → Prop} {c : Claim H} (formed : Formed c) (false_ : ¬∃ ms, ms ≤ c.throughMs ∧ Comes Takes c.from_ c.fromMs c.to ms) :
    (∃ i, i < c.count ∧ ¬Shown h Takes c i) ∨ Clash h := by
  by_cases all : ∀ i, i < c.count → Shown h Takes c i
  · exact .inr ((true_end formed all).resolve_left false_)
  · simp only [Classical.not_forall] at all
    obtain ⟨i, lt, no⟩ := all
    exact .inl ⟨i, lt, no⟩

end Claims
end ChronologLedger

/-! # One form behind all pools

A pool has so much of each asset, and so many shares are out. A **step** is anything at all: join, leave, trade, lend, pay back, a gift.
Somebody's rule proposes it, and nothing is known of that rule. The pool lets it through only if **one share isn't worth less afterwards**.
A kind of pool is nothing but the meaning of "worth less". -/
namespace Pools
abbrev Holds := Nat → Nat
def times (k : Nat) (h : Holds) : Holds := fun i => k * h i
/-- What "not worth less" may mean: more of everything is never less, and it doesn't depend on the size. -/
structure Kind where
  le : Holds → Holds → Prop
  up : ∀ {h h'}, (∀ i, h i ≤ h' i) → le h h'
  trans : ∀ {a b c}, le a b → le b c → le a c
  size : ∀ {k h h'}, 0 < k → (le (times k h) (times k h') ↔ le h h')
structure Pool where
  has : Holds
  shares : Nat
/-- **The one line.** Each share's part before, against each share's part after, without fractions. If nobody has a share, nobody can lose. -/
def Fair (K : Kind) (a b : Pool) : Prop := a.shares = 0 ∨ K.le (times b.shares a.has) (times a.shares b.has)

theorem times_times (j k h) : times j (times k h) = times (j * k) h := by funext i; simp [times, Nat.mul_assoc]
theorem fair_refl (K : Kind) (a) : Fair K a a := Or.inr (K.up fun _ => Nat.le_refl _)
/-- Fair steps add up, as long as somebody has a share in between. -/
theorem fair_trans {K : Kind} {a b c : Pool} (hb : 0 < b.shares) (x : Fair K a b) (y : Fair K b c) : Fair K a c := by
  rcases Nat.eq_zero_or_pos a.shares with z | ha
  · exact Or.inl z
  rcases Nat.eq_zero_or_pos c.shares with z | hc
  · right; apply K.up; intro i; simp [times, z]
  have x := x.resolve_left (by omega); have y := y.resolve_left (by omega)
  right
  have x := (K.size hc).mpr x
  have y := (K.size ha).mpr y
  rw [times_times, times_times] at x y
  rw [Nat.mul_comm a.shares c.shares] at y
  have := K.trans x y
  rw [Nat.mul_comm c.shares b.shares, ← times_times, Nat.mul_comm a.shares b.shares, ← times_times] at this
  exact (K.size hb).mp this

/-! ## What everybody can count on, whatever rule was submitted -/
/-- Any course of steps while `m` shares stay where they are. -/
inductive Course (K : Kind) (m : Nat) : Pool → Pool → Prop
  | none (a) : Course K m a a
  | step {a b c} : Course K m a b → m ≤ c.shares → Fair K b c → Course K m a c
/-- **Whoever keeps their share: it's never worth less, whatever others do and whatever the rule answers.** -/
theorem my_share_keeps {K : Kind} {m : Nat} (hm : 0 < m) {a b : Pool} (ha : m ≤ a.shares) (c : Course K m a b) : m ≤ b.shares ∧ Fair K a b := by
  induction c with
  | none => exact ⟨ha, fair_refl K a⟩
  | step _ h f ih => obtain ⟨i1, i2⟩ := ih; exact ⟨h, fair_trans (by omega) i2 f⟩
def part (a : Pool) (m i : Nat) : Nat := m * a.has i / a.shares
def leave (a : Pool) (m : Nat) : Pool := ⟨fun i => a.has i - part a m i, a.shares - m⟩
theorem part_le (a : Pool) {m : Nat} (h : m ≤ a.shares) (i) : part a m i ≤ a.has i := by
  rcases Nat.eq_zero_or_pos a.shares with z | p
  · simp [part, z]
  · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ h)
/-- **Taking out one's part of everything passes in every kind and every state.** So no rule is asked for it. -/
theorem can_leave (K : Kind) (a : Pool) (m : Nat) : Fair K a (leave a m) := by
  right; apply K.up; intro i
  have e : a.shares * part a m i ≤ m * a.has i := Nat.mul_div_le _ _
  simp only [times, leave, Nat.mul_sub, Nat.sub_mul]
  omega
/-- Joining with at least one's part of everything passes too. -/
theorem can_join (K : Kind) (a : Pool) (m : Nat) (d : Holds) (h : ∀ i, m * a.has i ≤ a.shares * d i) : Fair K a ⟨fun i => a.has i + d i, a.shares + m⟩ := by
  right; apply K.up; intro i
  have := h i
  simp only [times, Nat.add_mul, Nat.mul_add]; omega

/-! ## The kinds -/
/-- What the first `n` assets count together, if one of asset `i` counts `w i`. -/
def worth (w : Holds) (h : Holds) : Nat → Nat
  | 0 => 0
  | n + 1 => worth w h n + w n * h n
theorem worth_times (w k h) : ∀ n, worth w (times k h) n = k * worth w h n
  | 0 => rfl
  | n + 1 => by simp only [worth, worth_times w k h n, Nat.mul_add, times, Nat.mul_left_comm]
theorem worth_up (w) {h h' : Holds} (u : ∀ i, h i ≤ h' i) : ∀ n, worth w h n ≤ worth w h' n
  | 0 => Nat.le_refl _
  | n + 1 => Nat.add_le_add (worth_up w u n) (Nat.mul_le_mul_left _ (u _))
theorem worth_add (w h d) : ∀ n, worth w (fun i => h i + d i) n = worth w h n + worth w d n
  | 0 => rfl
  | n + 1 => by simp only [worth, worth_add w h d n, Nat.mul_add]; omega
/-- So much of asset `j`, and nothing else. -/
def one (j k : Nat) : Holds := fun i => if i = j then k else 0
theorem worth_one (w : Holds) (j k) : ∀ n, worth w (one j k) n = if j < n then w j * k else 0
  | 0 => rfl
  | n + 1 => by
    rw [worth, worth_one w j k n]; unfold one
    rcases Nat.lt_trichotomy j n with h | h | h
    · simp [h, show j < n + 1 by omega, show ¬ n = j by omega]
    · subst h; simp
    · simp [show ¬ j < n by omega, show ¬ j < n + 1 by omega, show ¬ n = j by omega]
/-- The strictest: of each single asset there is no less for a share. Nobody's price is needed. For a purse, and for a fund. -/
def each : Kind where
  le h h' := ∀ i, h i ≤ h' i
  up u := u
  trans x y := fun i => Nat.le_trans (x i) (y i)
  size hk := ⟨fun x i => Nat.le_of_mul_le_mul_left (x i) hk, fun x i => Nat.mul_le_mul_left _ (x i)⟩
/-- No word about worth. For a mandate, which has its own law below. -/
def silent : Kind := ⟨fun _ _ => True, fun _ => trivial, fun _ _ => trivial, fun _ => Iff.rfl⟩
/-- What is fair of each asset is fair in every kind. -/
theorem each_is_fair (K : Kind) {a b : Pool} (h : Fair each a b) : Fair K a b := h.imp id fun x => K.up x
/-- **A price list.** A purse: ku count 1. A lending pool: ku count 1, and a watch counts what is lent on one. -/
def listed (w : Holds) (n : Nat) : Kind where
  le h h' := worth w h n ≤ worth w h' n
  up u := worth_up w u n
  trans := Nat.le_trans
  size hk := by rw [worth_times, worth_times]; exact Nat.mul_le_mul_left_iff hk
/-- **A market maker** in assets 0 and 1: their product. -/
def product : Kind where
  le h h' := h 0 * h 1 ≤ h' 0 * h' 1
  up u := Nat.mul_le_mul (u 0) (u 1)
  trans := Nat.le_trans
  size {k h h'} hk := by
    have e : ∀ x : Holds, times k x 0 * times k x 1 = (k * k) * (x 0 * x 1) := fun x => by simp only [times]; exact Nat.mul_mul_mul_comm _ _ _ _
    rw [e, e]; exact Nat.mul_le_mul_left_iff (Nat.mul_pos hk hk)
theorem same_shares {w n} {a b : Pool} (e : b.shares = a.shares) (h : worth w a.has n ≤ worth w b.has n) : Fair (listed w n) a b := by
  right; show worth _ _ _ ≤ worth _ _ _
  rw [worth_times, worth_times, e]; exact Nat.mul_le_mul_left _ h
/-- `k` of asset `j` go out, and `q` of asset `i` come in. -/
def swapped (a : Pool) (j i k q : Nat) : Pool := ⟨fun x => a.has x - one j k x + one i q x, a.shares⟩
theorem swap_worth {w n} (a : Pool) {j i k q : Nat} (hj : j < n) (hi : i < n) (there : k ≤ a.has j) :
    worth w (swapped a j i k q).has n + w j * k = worth w a.has n + w i * q := by
  have e : a.has = fun x => (a.has x - one j k x) + one j k x := by
    funext x; simp only [one]
    by_cases z : x = j
    · subst z; simp; omega
    · simp [z]
  have := worth_add w (fun x => a.has x - one j k x) (one j k) n
  rw [← e, worth_one, ite_eq_left hj] at this
  show worth w (fun x => a.has x - one j k x + one i q x) n + _ = _
  rw [worth_add, worth_one, ite_eq_left hi]; omega
theorem swap_passes {w n} (a : Pool) {j i k q : Nat} (hj : j < n) (hi : i < n) (there : k ≤ a.has j) (asks : w j * k ≤ w i * q) :
    Fair (listed w n) a (swapped a j i k q) := by
  refine same_shares rfl ?_
  have := swap_worth (w := w) (q := q) a hj hi there; omega
/-- **When a pledge goes home, the pool needn't be told at once.** It counts by the list exactly what it's bought back for. So a share is worth the same before
the pool hears of it and after, and nobody gains by joining, leaving or keeping quiet in between. -/
theorem no_matter_when {w n} (a : Pool) {j i k q : Nat} (hj : j < n) (hi : i < n) (there : k ≤ a.has j) (same : w j * k = w i * q) :
    Fair (listed w n) a (swapped a j i k q) ∧ Fair (listed w n) (swapped a j i k q) a := by
  have := swap_worth (w := w) (q := q) a hj hi there
  exact ⟨same_shares rfl (by omega), same_shares rfl (by omega)⟩
/-- **Leaving with money alone,** at the list's prices, as far as there is money. What is lent out has to come back first. -/
theorem leave_with_cash {w n} (a : Pool) {m c : Nat} (hc : c ≤ a.has 0) (h : a.shares * (w 0 * c) ≤ m * worth w a.has (n + 1)) :
    Fair (listed w (n + 1)) a ⟨fun i => a.has i - one 0 c i, a.shares - m⟩ := by
  right; show worth _ _ _ ≤ worth _ _ _
  rw [worth_times, worth_times]
  show (a.shares - m) * _ ≤ a.shares * worth w (fun i => a.has i - one 0 c i) (n + 1)
  have e : a.has = fun i => (a.has i - one 0 c i) + one 0 c i := by
    funext i; simp only [one]
    by_cases z : i = 0
    · subst z; simp; omega
    · simp [z]
  have k := worth_add w (fun i => a.has i - one 0 c i) (one 0 c) (n + 1)
  rw [← e, worth_one, ite_eq_left (Nat.succ_pos _)] at k
  generalize worth w (fun i => a.has i - one 0 c i) (n + 1) = y at *
  rw [k] at h ⊢; rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add]
  simp only [Nat.mul_add] at h; omega

/-! ## Losing: only what was announced -/
/-- Settings: how many days before, and how many shares of a hundred have to say yes. A yes is a row: one's shares, bound until that day. -/
structure Rules where
  notice : Nat
  percent : Nat
/-- The plan: since when it's known, and what may be lost at most. -/
structure State where
  pool : Pool
  plan : Option (Nat × Holds) := none
/-- What can happen to a pool on a day. Spending for a trip, a payment to somebody whose window broke, and a round in which others trade with the money are one
thing: a loss that is no more than announced, and is taken off what was announced. -/
inductive Step (K : Kind) (R : Rules) (day : Nat) : State → State → Prop
  | fair {s p} : Fair K s.pool p → Step K R day s ⟨p, s.plan⟩
  | announce {s out} : Step K R day s ⟨s.pool, some (day, out)⟩
  | lose {s : State} {p : Pool} {plan : Option (Nat × Holds)} {since : Nat} {out : Holds} {yes : Nat} {used : Holds} : s.plan = some (since, out) → since + R.notice ≤ day → s.pool.shares * R.percent < 100 * yes →
      p.shares = s.pool.shares → K.le s.pool.has (fun i => p.has i + used i) → (∀ i, used i ≤ out i) →
      (∀ x, plan = some x → x.1 = since ∧ ∀ i, used i + x.2 i ≤ out i) → Step K R day s ⟨p, plan⟩
inductive Days (K : Kind) (R : Rules) (m : Nat) : Nat → State → Nat → State → Prop
  | none (d s) : Days K R m d s d s
  | step {d s d1 s1 d2 s2} : Days K R m d s d1 s1 → d1 ≤ d2 → m ≤ s2.pool.shares → Step K R d2 s1 s2 → Days K R m d s d2 s2
/-- **From the day a plan is made there are `notice` days in which nobody's share is worth less.** Who disagrees takes out their part by then, and it's
no less than before the plan. -/
theorem time_to_leave {K R m d s d' s'} (hm : 0 < m) (hs : m ≤ s.pool.shares) (fresh : ∀ x, s.plan = some x → d ≤ x.1) (c : Days K R m d s d' s') (soon : d' < d + R.notice) :
    m ≤ s'.pool.shares ∧ Fair K s.pool s'.pool ∧ (∀ x, s'.plan = some x → d ≤ x.1) ∧ d ≤ d' := by
  induction c with
  | none => exact ⟨hs, fair_refl K _, fresh, Nat.le_refl _⟩
  | step _ le h st ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
    cases st with
    | fair f => exact ⟨h, fair_trans (by omega) i2 f, i3, by omega⟩
    | announce => exact ⟨h, i2, fun x hx => by simp only [Option.some.injEq] at hx; subst hx; simp only; omega, by omega⟩
    | lose e w => have := i3 _ e; simp only at this; omega

/-! ## A mandate: a strategy trades, with a pool of its own whose shares belong to the fund -/
/-- Since there were `S0` shares that were worth `W0` by its list: every share is worth no less, if what is written down as lost is counted too; and that is at most
`risk` for each share. -/
def Within (w : Holds) (n risk S0 W0 : Nat) (a : Pool) (lost : Nat) : Prop := a.shares * W0 ≤ S0 * (worth w a.has n + lost) ∧ lost ≤ risk * a.shares
/-- A trade: what it's worth less by the list is written down, and that is never more than may be lost. -/
def Trade (w : Holds) (n risk : Nat) (a : Pool) (lost : Nat) (b : Pool) (lost' : Nat) : Prop :=
  b.shares = a.shares ∧ worth w a.has n + lost ≤ worth w b.has n + lost' ∧ lost' ≤ risk * a.shares
theorem within_trade {w n risk S0 W0 a l b l'} (h : Within w n risk S0 W0 a l) (t : Trade w n risk a l b l') : Within w n risk S0 W0 b l' := by
  obtain ⟨e, t1, t2⟩ := t
  exact ⟨by rw [e]; exact Nat.le_trans h.1 (Nat.mul_le_mul_left _ t1), by rw [e]; exact t2⟩
/-- Whoever leaves in the middle takes their part of what was lost along, so nobody else bears more. -/
theorem within_leave {w n risk S0 W0 a l m} (h : Within w n risk S0 W0 a l) (h0 : 0 < a.shares) (hm : m ≤ a.shares) :
    Within w n risk S0 W0 (leave a m) (l - m * l / a.shares) := by
  obtain ⟨h1, h2⟩ := h
  have f : (a.shares - m) * worth w a.has n ≤ a.shares * worth w (leave a m).has n := by
    have := (can_leave (listed w n) a m).resolve_left (by omega)
    have : worth w (times (a.shares - m) a.has) n ≤ worth w (times a.shares (leave a m).has) n := this
    rwa [worth_times, worth_times] at this
  have d := Nat.div_add_mod (m * l) a.shares
  have r := Nat.mod_lt (m * l) h0
  have le : m * l / a.shares ≤ l := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hm)
  have e : a.shares * (l - m * l / a.shares) = a.shares * l - a.shares * (m * l / a.shares) := Nat.mul_sub _ _ _
  have ml : m * l ≤ a.shares * l := Nat.mul_le_mul_right _ hm
  have sl : (a.shares - m) * l = a.shares * l - m * l := Nat.sub_mul _ _ _
  constructor
  · show (a.shares - m) * W0 ≤ _
    apply Nat.le_of_mul_le_mul_left _ h0
    have g : (a.shares - m) * l ≤ a.shares * (l - m * l / a.shares) := by omega
    calc a.shares * ((a.shares - m) * W0) = (a.shares - m) * (a.shares * W0) := by ac_rfl
      _ ≤ (a.shares - m) * (S0 * (worth w a.has n + l)) := Nat.mul_le_mul_left _ h1
      _ = S0 * ((a.shares - m) * worth w a.has n + (a.shares - m) * l) := by rw [← Nat.mul_add]; ac_rfl
      _ ≤ S0 * (a.shares * worth w (leave a m).has n + a.shares * (l - m * l / a.shares)) := Nat.mul_le_mul_left _ (Nat.add_le_add f g)
      _ = a.shares * (S0 * (worth w (leave a m).has n + (l - m * l / a.shares))) := by rw [← Nat.mul_add]; ac_rfl
  · show _ ≤ risk * (a.shares - m)
    have x : (a.shares - m) * l ≤ (a.shares - m) * (risk * a.shares) := Nat.mul_le_mul_left _ h2
    have y : (a.shares - m) * (risk * a.shares) = a.shares * (risk * (a.shares - m)) := by ac_rfl
    have z : a.shares * (l - m * l / a.shares) < a.shares * (risk * (a.shares - m) + 1) := by rw [Nat.mul_add]; omega
    have := Nat.lt_of_mul_lt_mul_left z; omega
/-- **What a strategy can cost:** a share is never more than `risk` below what it was worth at any time before, by the list. -/
theorem within_says {w n risk S0 W0 a l} (h : Within w n risk S0 W0 a l) : a.shares * W0 ≤ S0 * (worth w a.has n + risk * a.shares) :=
  Nat.le_trans h.1 (Nat.mul_le_mul_left _ (Nat.add_le_add_left h.2 _))

/-- **If the list counts only ku,** then so many ku lie there for each share, at any time. Nobody's price is in it. -/
theorem so_many_ku {n risk S0 k : Nat} {a : Pool} {l} (h : Within (one 0 1) (n + 1) risk S0 (S0 * k) a l) (h0 : 0 < S0) : a.shares * k ≤ a.has 0 + risk * a.shares := by
  have e : ∀ n, worth (one 0 1) a.has (n + 1) = a.has 0 := fun n => by
    induction n with
    | zero => simp [worth, one]
    | succ n ih => rw [worth, ih]; simp [one]
  have := within_says h
  rw [e, Nat.mul_left_comm] at this
  exact Nat.le_of_mul_le_mul_left this h0
/-- By its own list, a share of a mandate that began with `k` for each share counts at least `k` less `risk`. So the list of another mandate may count it as that much, and a
strategy may choose strategies. -/
theorem a_share_counts {w n risk S0 k a l} (h : Within w n risk S0 (S0 * k) a l) (h0 : 0 < S0) : a.shares * (k - risk) ≤ worth w a.has n := by
  have := within_says h
  rw [Nat.mul_left_comm] at this
  have := Nat.le_of_mul_le_mul_left this h0
  rw [Nat.mul_sub, Nat.mul_comm _ risk]; omega

/-! ## Seeing through: what a share of the fund stands for, with its part of the mandate

The mandate's shares are the fund's asset number `k`. All of this is counted for each share of the mandate, so without fractions. -/
def through (a M : Pool) (k i : Nat) : Nat := a.has i * M.shares + a.has k * M.has i
/-- **Others join or leave the fund, on any day, also in the middle of a round:** of every asset, one share stands for no less. There is no "as far as it has been
counted", since the mandate counts every trade itself. -/
theorem others_come_and_go {a b M : Pool} {k : Nat} (h : Fair each a b) (h0 : 0 < a.shares) (i) : b.shares * through a M k i ≤ a.shares * through b M k i := by
  have h : ∀ i, b.shares * a.has i ≤ a.shares * b.has i := h.resolve_left (by omega)
  simp only [through, Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (h i)) (Nat.mul_le_mul_right _ (h k))
/-- Somebody who left the fund then takes their part out of the mandate: the same. -/
theorem others_leave_the_mandate {a M M' : Pool} {k : Nat} (h : Fair each M M') (h0 : 0 < M.shares) (i) : M'.shares * through a M k i ≤ M.shares * through a M' k i := by
  have h : ∀ i, M'.shares * M.has i ≤ M.shares * M'.has i := h.resolve_left (by omega)
  simp only [through, Nat.mul_add]
  refine Nat.add_le_add (Nat.le_of_eq (by ac_rfl)) ?_
  rw [Nat.mul_left_comm, Nat.mul_left_comm M.shares]; exact Nat.mul_le_mul_left _ (h i)
def closed (a M : Pool) (k : Nat) : Pool := ⟨fun i => (if i = k then 0 else a.has i) + part M (a.has k) i, a.shares⟩
/-- **The round ends:** the fund has, of every asset, what it stood for before, sold or not. If it alone has shares of the mandate, that's to the unit. -/
theorem the_end_changes_nothing (a M : Pool) {k i : Nat} (h0 : 0 < M.shares) (ik : i ≠ k) :
    (closed a M k).has i * M.shares ≤ through a M k i ∧ through a M k i < ((closed a M k).has i + 1) * M.shares ∧
    (a.has k = M.shares → (closed a M k).has i * M.shares = through a M k i) := by
  simp only [closed, through, part, ik, ite_false]
  have d := Nat.div_add_mod (a.has k * M.has i) M.shares
  have r := Nat.mod_lt (a.has k * M.has i) h0
  have e : ∀ x, (a.has i + x) * M.shares = a.has i * M.shares + M.shares * x := fun x => by rw [Nat.add_mul, Nat.mul_comm x]
  refine ⟨by rw [e]; omega, by rw [Nat.add_mul, e]; omega, fun z => ?_⟩
  rw [z, Nat.mul_div_cancel_left _ h0, e]

/-- **A strategy may choose strategies:** the mandate `a` holds all shares of another one, `M`, and its list counts one of them as what's sure of it, `c - risk`. When that round
ends, `a` keeps its own law, whatever `M` lost or left unsold, if its list counts every asset at least as `M`'s does. -/
theorem may_choose {w w' : Holds} {n risk risk' S0 S1 W1 c k l l' : Nat} {a M : Pool} (h : Within w' n risk' S1 W1 a l') (m : Within w n risk S0 (S0 * c) M l) (h0 : 0 < S0) (h1 : 0 < M.shares)
    (kn : k < n) (all : a.has k = M.shares) (counts : w' k ≤ c - risk) (lists : ∀ i, w i ≤ w' i) : Within w' n risk' S1 W1 (closed a M k) l' := by
  refine ⟨Nat.le_trans h.1 (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _)), h.2⟩
  have e : (closed a M k).has = fun i => (if i = k then 0 else a.has i) + M.has i := by
    funext i; simp only [closed, part, all]; rw [Nat.mul_div_cancel_left _ h1]
  have e2 : a.has = fun i => (if i = k then 0 else a.has i) + one k (a.has k) i := by
    funext i; simp only [one]; by_cases z : i = k
    · subst z; simp
    · simp [z]
  have u := worth_add w' (fun i => if i = k then 0 else a.has i) (one k (a.has k)) n
  rw [← e2, worth_one, ite_eq_left kn] at u
  rw [e, worth_add, u]
  have s := a_share_counts m h0
  have x : ∀ n, worth w M.has n ≤ worth w' M.has n := fun n => by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => exact Nat.add_le_add ih (Nat.mul_le_mul_right _ (lists n))
  have y : w' k * a.has k ≤ M.shares * (c - risk) := by rw [all, Nat.mul_comm]; exact Nat.mul_le_mul_left _ counts
  exact Nat.add_le_add_left (Nat.le_trans y (Nat.le_trans s (x n))) _

/-! ## No share is paid twice -/
def leaves : Pool → List Nat → Pool × Holds
  | a, [] => (a, fun _ => 0)
  | a, m :: ms => let (b, out) := leaves (leave a m) ms; (b, fun i => part a m i + out i)
/-- **One after the other: the shares that are paid are gone, and all payments together are what the pool has less.** The kernel sees to it that nobody hands in
more shares than they have, since a share is a row like any other. -/
theorem paid_once : ∀ (ms : List Nat) (a : Pool), ms.sum ≤ a.shares →
    (leaves a ms).1.shares + ms.sum = a.shares ∧ ∀ i, (leaves a ms).1.has i + (leaves a ms).2 i = a.has i
  | [], a, _ => by simp [leaves]
  | m :: ms, a, h => by
    simp only [List.sum_cons] at h
    have hm : m ≤ a.shares := by omega
    obtain ⟨h1, h2⟩ := paid_once ms (leave a m) (by simp only [leave]; omega)
    have p := part_le a hm
    refine ⟨?_, fun i => ?_⟩
    · simp only [leaves, List.sum_cons]; simp only [leave] at h1 ⊢; omega
    · have := h2 i; have := p i
      simp only [leaves]; simp only [leave] at *; omega
/-- **The last one takes all that is left,** to the unit, in whatever assets it lies. -/
theorem last_takes_all (a : Pool) (h : 0 < a.shares) (i) : part a a.shares i = a.has i := by
  simp only [part]; exact Nat.mul_div_cancel_left _ h
end Pools
#print axioms Pools.my_share_keeps
#print axioms Pools.can_leave
#print axioms Pools.can_join
#print axioms Pools.each_is_fair
#print axioms Pools.swap_passes
#print axioms Pools.no_matter_when
#print axioms Pools.within_leave
#print axioms Pools.within_says
#print axioms Pools.so_many_ku
#print axioms Pools.a_share_counts
#print axioms Pools.others_come_and_go
#print axioms Pools.others_leave_the_mandate
#print axioms Pools.the_end_changes_nothing
#print axioms Pools.may_choose
#print axioms Pools.paid_once
#print axioms Pools.last_takes_all
#print axioms Pools.leave_with_cash
#print axioms Pools.time_to_leave
#print axioms Pools.product
#print axioms Pools.listed

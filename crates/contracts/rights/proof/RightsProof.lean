import Rights
/-! What every account goes by that several decide about, proved about the Rust itself: `Rights` is made from `src/lib.rs`. -/
open Aeneas Aeneas.Std Result
namespace RightsProof

/-! ## Who has decided -/

/-- The weight of those who said yes. -/
def yes : List U64 → List Bool → Nat
  | w :: ws, b :: bs => (if b then w.val else 0) + yes ws bs
  | _, _ => 0

theorem bound : ∀ (ws : List U64) (bs : List Bool), yes ws bs ≤ ws.length * U64.max
  | [], _ => by simp [yes]
  | _ :: _, [] => by simp [yes]
  | w :: ws, b :: bs => by
    have := bound ws bs
    have hw : w.val ≤ U64.max := by scalar_tac
    simp only [yes, List.length_cons, Nat.add_mul]
    split <;> omega
theorem usize_small : Usize.max ≤ U64.max := by
  have := System.Platform.numBits_eq
  simp only [Usize.max, U64.max, UScalarTy.numBits, Usize.numBits, U64.numBits] at *
  rcases this with h | h <;> simp [h]
theorem square : U64.max * U64.max ≤ U128.max := by simp [U64.max, U128.max, U64.numBits, U128.numBits]
/-- The sum has room, however many there are. -/
theorem room (ws : Slice U64) (bs : List Bool) : yes ws.val bs ≤ U128.max :=
  Nat.le_trans (bound _ _) (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans ws.property usize_small)) square)

theorem weight_says (ws : Slice U64) (bs : Slice Bool) : rights.weight ws bs ⦃ t => t.val = yes ws.val bs.val ⦄ := by
  unfold rights.weight rights.weight_loop
  apply loop.spec_decr_nat (measure := fun (p : U128 × Usize) => ws.val.length - p.2.val)
    (inv := fun (p : U128 × Usize) => p.1.val + yes (ws.val.drop p.2.val) (bs.val.drop p.2.val) = yes ws.val bs.val)
  · rintro ⟨t, i⟩ ht
    simp only at ht
    simp only [rights.weight_loop.body]
    have hroom := room ws bs.val
    split
    · rename_i h1
      have l1 : i.val < ws.val.length := by scalar_tac
      split
      · rename_i h2
        have l2 : i.val < bs.val.length := by scalar_tac
        rw [List.drop_eq_getElem_cons l1, List.drop_eq_getElem_cons l2, yes] at ht
        step as ⟨b, hb⟩
        have hb' : bs.val[i.val] = b := by rw [hb]
        rw [hb'] at ht
        split
        · rename_i hy
          simp only [hy, ite_true] at ht
          step as ⟨x, hx⟩
          step as ⟨y, hy2⟩
          have e : y.val = ws.val[i.val].val := by rw [hy2, hx]; simp
          step as ⟨t1, ht1⟩
          step as ⟨j, hj⟩
          rw [hj]
          exact ⟨by omega, by omega⟩
        · rename_i hn
          simp only [hn] at ht
          step as ⟨j, hj⟩
          rw [hj]
          exact ⟨by simpa using ht, by omega⟩
      · rename_i h2
        have l2 : bs.val.length ≤ i.val := by scalar_tac
        rw [List.drop_eq_nil_of_le l2] at ht
        have z : ∀ l : List U64, yes l [] = 0 := by intro l; cases l <;> rfl
        simpa [z] using ht
    · rename_i h1
      have l1 : ws.val.length ≤ i.val := by scalar_tac
      rw [List.drop_eq_nil_of_le l1] at ht
      simpa [yes] using ht
  · simp

/-- It always ends with an answer, and that is yes just when a threshold above nothing is reached. -/
theorem decided_says (ws : Slice U64) (bs : Slice Bool) (n : U64) :
    rights.decided ws bs n ⦃ d => d = true ↔ 0 < n.val ∧ n.val ≤ yes ws.val bs.val ⦄ := by
  unfold rights.decided
  split
  · rename_i h
    step with weight_says as ⟨t, ht⟩
    step as ⟨m, hm⟩
    have : m.val = n.val := by rw [hm]; simp
    have : 0 < n.val := by scalar_tac
    simp only [decide_eq_true_eq, ge_iff_le, UScalar.le_equiv]
    omega
  · rename_i h
    have : n.val = 0 := by scalar_tac
    simp [this]

theorem told {α : Type} {x : Result α} {a : α} {p : α → Prop} (e : x = ok a) (s : WP.spec x p) : p a := by
  rw [e] at s; simpa using s

theorem yes_none : ∀ (ws : List U64) (bs : List Bool), (∀ b ∈ bs, b = false) → yes ws bs = 0
  | [], _, _ => by simp [yes]
  | _ :: _, [], _ => by simp [yes]
  | w :: ws, b :: bs, h => by
    have h1 : b = false := h b (by simp)
    simp [yes, h1, yes_none ws bs (fun c hc => h c (by simp [hc]))]
/-- Where nobody said yes, nothing is decided. -/
theorem nobody_decides_nothing (ws : Slice U64) (bs : Slice Bool) (n : U64) (h : ∀ b ∈ bs.val, b = false) :
    rights.decided ws bs n ≠ ok true := by
  intro e
  have := (told e (decided_says ws bs n)).1 rfl
  rw [yes_none _ _ h] at this
  omega

/-! ## What a right lets its holder take -/

/-- The period in which a time lies. -/
def period (l : rights.Limit) (t : Nat) : Nat := t / l.period_ms.val
/-- What was taken in the latest period, when somebody takes at `t`. -/
def before (l : rights.Limit) (u : rights.Used) (t : Nat) : Nat := if u.period.val < period l t then 0 else u.latest.val

theorem go {α β : Type} (a : α) (f : α → Result β) : (do let b ← ok a; f b) = f a := by simp
/-- It always ends. It says yes just when every limit is kept, and then counts just what was taken. -/
theorem take_says (l : rights.Limit) (u : rights.Used) (t : U64) (n : U128) :
    rights.take l u t n ⦃ r => match r with
      | some v => v.all.val = u.all.val + n.val ∧ v.all.val ≤ l.total.val ∧ n.val ≤ l.once.val ∧
          v.period.val = max u.period.val (period l t.val) ∧ v.latest.val = before l u t.val + n.val ∧ v.latest.val ≤ l.each.val
      | none => ¬ (u.all.val + n.val ≤ l.total.val ∧ n.val ≤ l.once.val ∧ before l u t.val + n.val ≤ l.each.val) ⦄ := by
  have now_says : (if l.period_ms = 0#u64 then ok 0#u64 else t / l.period_ms) ⦃ (x : U64) => x.val = period l t.val ⦄ := by
    split
    · rename_i h; simp [period, h]
    · rename_i h
      have : l.period_ms.val ≠ 0 := by scalar_tac
      step as ⟨x, hx⟩
      simp [period, hx]
  unfold rights.take
  split
  · simp only [WP.spec_ok]; scalar_tac
  split
  · simp only [WP.spec_ok]; scalar_tac
  step as ⟨i, hi⟩
  split
  · simp only [WP.spec_ok]; scalar_tac
  step with now_says as ⟨now, hnow⟩
  split
  · rename_i hp
    have hp' : u.period.val < period l t.val := by scalar_tac
    simp only [before, hp', ite_true]
    rw [go]
    split
    · show WP.spec (ok none) _
      simp only [WP.spec_ok]; scalar_tac
    show WP.spec (do let i1 ← l.each - n; _) _
    step as ⟨i1, h1⟩
    split
    · simp only [WP.spec_ok]; scalar_tac
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> scalar_tac
  · rename_i hp
    have hp' : ¬ u.period.val < period l t.val := by scalar_tac
    simp only [before, hp', ite_false]
    rw [go]
    split
    · show WP.spec (ok none) _
      simp only [WP.spec_ok]; scalar_tac
    show WP.spec (do let i1 ← l.each - n; _) _
    step as ⟨i1, h1⟩
    split
    · simp only [WP.spec_ok]; scalar_tac
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> scalar_tac

/-- Something that was taken: when, for which period it counted, and how much. -/
structure Taken where
  time : Nat
  counted : Nat
  amount : Nat
/-- All that was taken with one right, from when it was given. What is refused changes nothing. -/
inductive History (l : rights.Limit) : List Taken → rights.Used → Prop
  | given (u) : u.all.val = 0 → u.period.val = 0 → u.latest.val = 0 → History l [] u
  | taken {h u v} (t : U64) (n : U128) : History l h u → rights.take l u t n = ok (some v) → History l (h ++ [⟨t.val, v.period.val, n.val⟩]) v
def sum (h : List Taken) : Nat := (h.map (·.amount)).sum
def within (p : Nat) (h : List Taken) : Nat := sum (h.filter (·.counted = p))

/-- Whoever holds a right never takes more with it than its total, whatever they try and in whatever order. -/
theorem never_more_than_the_total {l h u} (y : History l h u) : sum h = u.all.val ∧ sum h ≤ l.total.val := by
  induction y with
  | given u a _ _ => simp [sum, a]
  | taken t n _ e ih =>
    have s := told e (take_says _ _ _ _)
    simp only [sum, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
    omega
theorem never_more_at_once {l h u} (y : History l h u) : ∀ x ∈ h, x.amount ≤ l.once.val := by
  induction y with
  | given => simp
  | taken t n _ e ih =>
    have s := told e (take_says _ _ _ _)
    intro x hx
    rcases List.mem_append.1 hx with h1 | h1
    · exact ih x h1
    · simp at h1; subst h1; exact s.2.2.1

theorem counted_up {l h u} (y : History l h u) : ∀ x ∈ h, x.counted ≤ u.period.val := by
  induction y with
  | given => simp
  | taken t n _ e ih =>
    have s := (told e (take_says _ _ _ _)).2.2.2.1
    intro x hx
    rcases List.mem_append.1 hx with h1 | h1
    · have := ih x h1; omega
    · simp at h1; subst h1; exact Nat.le_refl _
theorem within_later {p h} (a : ∀ x ∈ h, x.counted < p) : within p h = 0 := by
  have : h.filter (·.counted = p) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx; have := a x hx; simp; omega
  simp [within, this, sum]
theorem within_add (p : Nat) (h : List Taken) (x : Taken) : within p (h ++ [x]) = within p h + if x.counted = p then x.amount else 0 := by
  unfold within; rw [List.filter_append]; by_cases c : x.counted = p <;> simp [sum, c]
theorem periods {l h u} (y : History l h u) : within u.period.val h = u.latest.val ∧ ∀ p, within p h ≤ l.each.val := by
  induction y with
  | given u _ _ c => simp [within, sum, c]
  | @taken h u v t n y e ih =>
    obtain ⟨_, _, _, sp, sl, se⟩ := told e (take_says _ _ _ _)
    have up := counted_up y
    have key : within v.period.val h = before l u t.val := by
      unfold before; split
      · rename_i c; exact within_later (fun x hx => by have := up x hx; omega)
      · rename_i c; rw [show v.period.val = u.period.val by omega]; exact ih.1
    refine ⟨by rw [within_add]; simp [key, sl], fun p => ?_⟩
    rw [within_add]
    split
    · rename_i c; simp only at c; subst c; rw [key]; simp only; omega
    · simpa using ih.2 p
/-- Nor more in any period than that allows. A time that lies before the latest period counts for that one. -/
theorem never_more_in_a_period {l h u} (y : History l h u) (p : Nat) : within p h ≤ l.each.val := (periods y).2 p

/-- Where times only go up, as in a log that goes by them, each counts for the period in which it lies. -/
theorem counted_where_it_lies {l h u} (y : History l h u) (up : h.Pairwise (·.time ≤ ·.time)) :
    (∀ x ∈ h, x.counted = period l x.time) ∧ (u.period.val = 0 ∨ ∃ x ∈ h, u.period.val = period l x.time) := by
  induction y with
  | given u _ b _ => simp [b]
  | @taken h u v t n y e ih =>
    have sp := (told e (take_says _ _ _ _)).2.2.2.1
    rw [List.pairwise_append] at up
    obtain ⟨i1, i2⟩ := ih up.1
    have now : u.period.val ≤ period l t.val := by
      rcases i2 with z | ⟨x, hx, hp⟩
      · omega
      · rw [hp]; exact Nat.div_le_div_right (up.2.2 x hx _ (List.mem_singleton.2 rfl))
    have ev : v.period.val = period l t.val := sp.trans (Nat.max_eq_right now)
    refine ⟨fun x hx => ?_, Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), ev⟩⟩
    rcases List.mem_append.1 hx with h1 | h1
    · exact i1 x h1
    · simp at h1; subst h1; exact ev

/-! ## What becomes somebody's over time -/

/-- How much of `total` nobody can have yet, as anybody would write it down. -/
def rest (total start cliff ending now : Nat) : Nat :=
  if ending ≤ now then 0 else if now < cliff ∨ now ≤ start then total else total - total * (now - start) / (ending - start)

theorem parts (t g s : Nat) (h : 0 < s) : t / s * g + t % s * g / s = t * g / s := by
  conv => rhs; rw [← Nat.div_add_mod t s, Nat.add_mul, Nat.mul_assoc, Nat.mul_add_div h]
theorem part_le (t g s : Nat) (h : 0 < s) (l : g ≤ s) : t * g / s ≤ t :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm s t]; exact Nat.mul_le_mul_left t l)

/-- It always ends, for any total and any times, with that number. -/
theorem unvested_says (total : U128) (start cliff ending now : U64) :
    rights.unvested total start cliff ending now ⦃ n => n.val = rest total.val start.val cliff.val ending.val now.val ⦄ := by
  unfold rights.unvested
  split
  · rename_i h
    have : ending.val ≤ now.val := by scalar_tac
    simp [rest, this]
  rename_i h1
  have e1 : ¬ ending.val ≤ now.val := by scalar_tac
  split
  · rename_i h
    have : now.val < cliff.val := by scalar_tac
    simp [rest, e1, this]
  rename_i h2
  have e2 : ¬ now.val < cliff.val := by scalar_tac
  split
  · rename_i h
    have : now.val ≤ start.val := by scalar_tac
    simp [rest, e1, this]
  rename_i h3
  have e3 : ¬ now.val ≤ start.val := by scalar_tac
  have hs : 0 < ending.val - start.val := by omega
  have hg : now.val - start.val ≤ ending.val - start.val := by omega
  have span64 : ending.val - start.val ≤ U64.max := by scalar_tac
  have le := part_le total.val _ _ hs hg
  have eq := parts total.val (now.val - start.val) _ hs
  have small : total.val % (ending.val - start.val) * (now.val - start.val) ≤ U128.max :=
    Nat.le_trans (Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ hs)) span64) (Nat.le_trans hg span64)) square
  have big : total.val ≤ U128.max := by scalar_tac
  have first : total.val / (ending.val - start.val) * (now.val - start.val) ≤ total.val := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_eq eq) le)
  step as ⟨g, hg1⟩
  step as ⟨gone, hgone⟩
  step as ⟨s, hs1⟩
  step as ⟨span, hspan⟩
  have eg : gone.val = now.val - start.val := by rw [hgone, ← hg1]; simp
  have es : span.val = ending.val - start.val := by rw [hspan, ← hs1]; simp
  have nz : span.val ≠ 0 := by omega
  step as ⟨q, hq⟩
  rw [es] at hq
  have room1 : q.val * gone.val ≤ U128.max := by rw [hq, eg]; exact Nat.le_trans first big
  step as ⟨a, ha⟩
  step as ⟨r, hr⟩
  rw [es] at hr
  have room2 : r.val * gone.val ≤ U128.max := by rw [hr, eg]; exact small
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  have sum : a.val + c.val = total.val * (now.val - start.val) / (ending.val - start.val) := by rw [ha, hc, hb, hq, hr, eg, es]; exact eq
  have room3 : a.val + c.val ≤ U128.max := by rw [sum]; exact Nat.le_trans le big
  step as ⟨d, hd⟩
  have under : d.val ≤ total.val := by rw [hd, sum]; exact le
  step as ⟨n, hn⟩
  rw [hn, hd, sum]
  simp [rest, e1, e2, e3]
/-- Never more than there is; all of it at first, and none of it at the end. -/
theorem rest_le (t s c e n) : rest t s c e n ≤ t := by
  unfold rest; split
  · exact Nat.zero_le _
  split
  · exact Nat.le_refl _
  · exact Nat.sub_le ..
theorem locked_before (t s c e n) (h : n < c) (k : n < e) : rest t s c e n = t := by simp [rest, h, Nat.not_le.2 k]
theorem all_at_the_end (t s c e n) (h : e ≤ n) : rest t s c e n = 0 := by simp [rest, h]
/-- What has become theirs stays theirs: as time goes on, nobody can have less. -/
theorem never_back (t s c e : Nat) {n m : Nat} (h : n ≤ m) : rest t s c e m ≤ rest t s c e n := by
  by_cases he : e ≤ m
  · rw [all_at_the_end _ _ _ _ _ he]; exact Nat.zero_le _
  by_cases hn : n < c ∨ n ≤ s
  · have : rest t s c e n = t := by simp [rest, hn, show ¬ e ≤ n by omega]
    rw [this]; exact rest_le ..
  · have hm : ¬ (m < c ∨ m ≤ s) := by omega
    simp only [rest, he, hn, hm, show ¬ e ≤ n by omega, if_false]
    exact Nat.sub_le_sub_left (Nat.div_le_div_right (Nat.mul_le_mul_left t (by omega))) t

theorem cancel_rest_says (total paid unv : U128) :
    rights.cancel_rest total paid unv ⦃ r =>
      r.val = min unv.val (total.val - paid.val) ∧ r.val ≤ unv.val ∧ r.val ≤ total.val - paid.val ∧
      (paid.val ≤ total.val → paid.val ≤ total.val - r.val) ⦄ := by
  unfold rights.cancel_rest
  split <;> rename_i h1
  · have hle : paid.val ≤ total.val := by scalar_tac
    step as ⟨unpaid, hunpaid⟩
    split <;> rename_i h2 <;> simp only [WP.spec_ok] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> scalar_tac
  · have hgt : total.val < paid.val := by scalar_tac
    rw [go]
    split <;> rename_i h2 <;> simp only [WP.spec_ok] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> scalar_tac

theorem may_give_says (buys owed aside burns : Bool) :
    rights.may_give buys owed aside burns ⦃ ok => ok = (buys || owed || aside || burns) ⦄ := by
  unfold rights.may_give
  cases buys <;> cases owed <;> cases aside <;> cases burns <;> simp

/-- Without `buys`, a non-reserved, non-burn give under a right MUST be marked `owed`. -/
theorem no_buys_is_owed (owed : Bool) :
    rights.may_give false owed false false ⦃ ok => ok = true ↔ owed = true ⦄ := by
  refine WP.spec_mono (may_give_says false owed false false) fun ok h => ?_
  cases owed <;> simp [h]

theorem pass_allowed_says (parentBuys childBuys : Bool) (parentDepth childDepth : U32) :
    rights.pass_allowed parentBuys childBuys parentDepth childDepth ⦃ ok =>
      ok = true ↔ (childBuys = true → parentBuys = true) ∧ childDepth.val < parentDepth.val ⦄ := by
  unfold rights.pass_allowed
  cases childBuys <;> cases parentBuys <;> simp [WP.spec_ok, UScalar.lt_equiv]

/-! ## Account authorization and wish-dispatch core (closes `Obeys` over `account/src/lib.rs`) -/

theorem word_holds_says (atMs untilMs : U64) (bodyMatches : Bool) :
    rights.word_holds atMs untilMs bodyMatches ⦃ ok =>
      ok = true ↔ atMs.val < untilMs.val ∧ bodyMatches = true ⦄ := by
  unfold rights.word_holds
  split <;> rename_i h
  · cases bodyMatches <;> simp [WP.spec_ok, UScalar.lt_equiv] <;> scalar_tac
  · simp [WP.spec_ok]; scalar_tac

/-- Once an open word's deadline has passed, it never holds. -/
theorem word_holds_expired (atMs untilMs : U64) (bodyMatches : Bool) (h : untilMs.val ≤ atMs.val) :
    rights.word_holds atMs untilMs bodyMatches ⦃ ok => ok = false ⦄ := by
  refine WP.spec_mono (word_holds_says atMs untilMs bodyMatches) fun ok hok => ?_
  cases ok
  · rfl
  · have := hok.mp rfl; omega

theorem direct_voice_says (isSigner hasStmt inWord hasBearer : Bool) :
    rights.direct_voice isSigner hasStmt inWord hasBearer ⦃ ok =>
      ok = (isSigner || hasStmt || inWord || hasBearer) ⦄ := by
  unfold rights.direct_voice
  cases isSigner <;> cases hasStmt <;> cases inWord <;> cases hasBearer <;> simp

theorem decide_group_says (ws : Slice U64) (direct combined : Slice Bool) (n : U64) :
    rights.decide_group ws direct combined n ⦃ st =>
      (st = 1#u8 ↔ 0 < n.val ∧ n.val ≤ yes ws.val direct.val) ∧
      (st = 2#u8 ↔ ¬(0 < n.val ∧ n.val ≤ yes ws.val direct.val) ∧ (0 < n.val ∧ n.val ≤ yes ws.val combined.val)) ∧
      (st = 0#u8 ↔ ¬(0 < n.val ∧ n.val ≤ yes ws.val direct.val) ∧ ¬(0 < n.val ∧ n.val ≤ yes ws.val combined.val)) ⦄ := by
  unfold rights.decide_group
  step with decided_says as ⟨d1, hd1⟩
  split
  · rename_i h1
    have h1' : 0 < n.val ∧ n.val ≤ yes ws.val direct.val := hd1.mp h1
    simp [WP.spec_ok, h1']
  · rename_i h1
    have h1' : ¬(0 < n.val ∧ n.val ≤ yes ws.val direct.val) := fun c => h1 (hd1.mpr c)
    step with decided_says as ⟨d2, hd2⟩
    split
    · rename_i h2
      have h2' : 0 < n.val ∧ n.val ≤ yes ws.val combined.val := hd2.mp h2
      simp only [WP.spec_ok]
      refine ⟨?_, ?_, ?_⟩
      · constructor
        · intro h; cases h
        · intro h; exact absurd h h1'
      · exact ⟨fun _ => ⟨h1', h2'⟩, fun _ => trivial⟩
      · constructor
        · intro h; cases h
        · intro h; exact absurd h2' h.2
    · rename_i h2
      have h2' : ¬(0 < n.val ∧ n.val ≤ yes ws.val combined.val) := fun c => h2 (hd2.mpr c)
      simp only [WP.spec_ok]
      refine ⟨?_, ?_, ?_⟩
      · constructor
        · intro h; cases h
        · intro h; exact absurd h h1'
      · constructor
        · intro h; cases h
        · intro h; exact absurd h.2 h2'
      · exact ⟨fun _ => ⟨h1', h2'⟩, fun _ => trivial⟩

theorem right_window_active_says (fromMs : U64) (hasUntil : Bool) (untilMs atMs : U64) :
    rights.right_window_active fromMs hasUntil untilMs atMs ⦃ ok =>
      ok = true ↔ fromMs.val ≤ atMs.val ∧ (hasUntil = true → atMs.val < untilMs.val) ⦄ := by
  unfold rights.right_window_active
  split <;> rename_i h1
  · simp [WP.spec_ok]; scalar_tac
  · cases hasUntil
    · simp [WP.spec_ok]; scalar_tac
    · simp only [↓reduceIte]
      split <;> rename_i h2 <;> simp [WP.spec_ok] <;> scalar_tac

theorem reserves_window_ok_says (now maxMs : U64) (isAt : Bool) (untilMs fromMs : U64) :
    rights.reserves_window_ok now maxMs isAt untilMs fromMs ⦃ ok =>
      ok = true ↔ fromMs.val ≤ now.val ∧
        (if isAt = true then untilMs.val ≤ min U64.max (now.val + maxMs.val) else untilMs.val ≤ maxMs.val) ⦄ := by
  unfold rights.reserves_window_ok
  split <;> rename_i h1
  · simp [WP.spec_ok]; scalar_tac
  · cases isAt
    · simp [WP.spec_ok, UScalar.le_equiv]; scalar_tac
    · simp only [↓reduceIte]
      have hmax : core.num.U64.MAX.val = U64.max := by
        simp [core.num.U64.MAX, U64.max, U64.rMax, U64.numBits]
      have hrmax : U64.rMax = U64.max := by
        simp [U64.max, U64.rMax, U64.numBits]
      have hle : now.val ≤ core.num.U64.MAX.val := by rw [hmax]; scalar_tac
      step as ⟨rem, hrem⟩
      rw [hrmax] at hrem
      split <;> rename_i h2
      · rw [go]
        simp only [WP.spec_ok, decide_eq_true_eq, UScalar.le_equiv]
        have hlt : rem.val < maxMs.val := by scalar_tac
        have hmin : min U64.max (now.val + maxMs.val) = U64.max := by omega
        rw [hmax, hmin]
        constructor <;> intro h <;> scalar_tac
      · have hge : maxMs.val ≤ rem.val := by scalar_tac
        have hbound : now.val + maxMs.val ≤ U64.max := by omega
        step as ⟨cap, hcap⟩
        simp only [WP.spec_ok, decide_eq_true_eq, UScalar.le_equiv]
        have hmin : min U64.max (now.val + maxMs.val) = now.val + maxMs.val := by omega
        rw [hcap, hmin]
        constructor <;> intro h <;> scalar_tac

/-- `WishKind.Act` obeys its wish: it is allowed, agrees to the deal, emits only its wish's gives, drops its open word iff `own_ok` holds, and never drops all open words. -/
theorem act_obeys_wish (ownDirect ownOk helpersDirect helpersOk : Bool) (waitMs : U64) (pendingReady rightOk sayOk : Bool) :
    rights.dispatch_wish .Act ownDirect ownOk helpersDirect helpersOk waitMs pendingReady rightOk sayOk ⦃ d =>
      d.allowed = ownOk ∧ d.agrees_deal = ownOk ∧ d.emits_wish_gives = ownOk ∧ d.drops_word = ownOk ∧ d.drops_all_words = false ⦄ := by
  simp [rights.dispatch_wish, WP.spec_ok]

/-- No wish other than `Act` (under `own_ok`) or `Take` (under `right_ok`) may ever emit outgoing gives. -/
theorem only_act_or_take_emits_gives (k : rights.WishKind) (ownDirect ownOk helpersDirect helpersOk : Bool)
    (waitMs : U64) (pendingReady rightOk sayOk : Bool) :
    rights.dispatch_wish k ownDirect ownOk helpersDirect helpersOk waitMs pendingReady rightOk sayOk ⦃ d =>
      d.emits_wish_gives = true → (k = .Act ∧ ownOk = true) ∨ (k = .Take ∧ rightOk = true) ⦄ := by
  cases k <;> unfold rights.dispatch_wish
  · simp [WP.spec_ok]
  · simp [WP.spec_ok]
  · simp [WP.spec_ok]
  · simp [WP.spec_ok]
  · simp [WP.spec_ok]
  · cases ownOk <;> cases helpersOk <;> simp only [↓reduceIte, Bool.false_eq_true, WP.spec_ok] <;>
      first | (intro h; cases h) | (split <;> simp [WP.spec_ok])
  · cases ownDirect <;> cases helpersDirect <;> cases ownOk <;> cases helpersOk <;> simp [WP.spec_ok]
  · cases ownDirect <;> cases helpersDirect <;> cases ownOk <;> cases helpersOk <;> simp [WP.spec_ok]
  · simp [WP.spec_ok]
  · simp [WP.spec_ok]
  · simp [WP.spec_ok]

/-- Helpers alone (when `own_direct = false`, `own_ok = false`, `right_ok = false`) can never agree to a deal or emit outgoing gives. -/
theorem helpers_cannot_spend_or_agree_deal (k : rights.WishKind) (helpersDirect helpersOk : Bool)
    (waitMs : U64) (pendingReady sayOk : Bool) :
    rights.dispatch_wish k false false helpersDirect helpersOk waitMs pendingReady false sayOk ⦃ d =>
      d.emits_wish_gives = false ∧ d.agrees_deal = false ⦄ := by
  cases k <;> simp [rights.dispatch_wish, WP.spec_ok]
  · cases helpersDirect <;> cases helpersOk <;> simp [WP.spec_ok]
  · cases helpersDirect <;> cases helpersOk <;> simp [WP.spec_ok]

/-- `Change` always enforces both `own_ok` and the timelock (`wait_ms = 0` or `helpers_ok`). -/
theorem change_respects_timelock (ownDirect ownOk helpersDirect helpersOk : Bool) (waitMs : U64) (pendingReady rightOk sayOk : Bool) :
    rights.dispatch_wish .Change ownDirect ownOk helpersDirect helpersOk waitMs pendingReady rightOk sayOk ⦃ d =>
      d.allowed = true ↔ ownOk = true ∧ (waitMs.val = 0 ∨ helpersOk = true) ⦄ := by
  unfold rights.dispatch_wish
  cases ownOk <;> cases helpersOk
  · simp [WP.spec_ok]
  · simp [WP.spec_ok]
  · simp only [↓reduceIte, Bool.false_eq_true, or_false]
    split <;> rename_i h <;> simp only [WP.spec_ok] <;> constructor <;> intro hx <;> scalar_tac
  · simp [WP.spec_ok]

/-- `WishKind.Change` agrees to the deal, drops its open word, and drops all open words iff it is allowed, and never emits outgoing gives. -/
theorem change_obeys_wish (ownDirect ownOk helpersDirect helpersOk : Bool) (waitMs : U64) (pendingReady rightOk sayOk : Bool) :
    rights.dispatch_wish .Change ownDirect ownOk helpersDirect helpersOk waitMs pendingReady rightOk sayOk ⦃ d =>
      (d.allowed = true ↔ ownOk = true ∧ (waitMs.val = 0 ∨ helpersOk = true)) ∧
      d.agrees_deal = d.allowed ∧ d.emits_wish_gives = false ∧ d.drops_word = d.allowed ∧ d.drops_all_words = d.allowed ⦄ := by
  unfold rights.dispatch_wish
  cases ownOk <;> cases helpersOk
  · simp [WP.spec_ok]
  · simp [WP.spec_ok]
  · simp only [↓reduceIte, Bool.false_eq_true, or_false]
    split <;> rename_i h <;> simp only [WP.spec_ok]
    · refine ⟨⟨fun _ => ⟨rfl, by scalar_tac⟩, fun _ => rfl⟩, rfl, rfl, rfl, rfl⟩
    · refine ⟨⟨fun hx => by cases hx, fun hx => by exfalso; have := hx.2; scalar_tac⟩, rfl, rfl, rfl, rfl⟩
  · simp [WP.spec_ok]

/-- Only an allowed `Act` or `Change` ever drops the plan's open word. -/
theorem only_act_or_change_drops_word (k : rights.WishKind) (ownDirect ownOk helpersDirect helpersOk : Bool)
    (waitMs : U64) (pendingReady rightOk sayOk : Bool) :
    rights.dispatch_wish k ownDirect ownOk helpersDirect helpersOk waitMs pendingReady rightOk sayOk ⦃ d =>
      d.drops_word = true → (k = .Act ∨ k = .Change) ∧ d.allowed = true ⦄ := by
  cases k <;> unfold rights.dispatch_wish
  · cases ownOk <;> simp [WP.spec_ok]
  · simp [WP.spec_ok]
  · simp [WP.spec_ok]
  · simp [WP.spec_ok]
  · simp [WP.spec_ok]
  · cases ownOk <;> cases helpersOk
    · simp [WP.spec_ok]
    · simp [WP.spec_ok]
    · simp only [↓reduceIte]
      split <;> simp [WP.spec_ok]
    · simp [WP.spec_ok]
  · cases ownDirect <;> cases helpersDirect <;> cases ownOk <;> cases helpersOk <;> simp [WP.spec_ok]
  · cases ownDirect <;> cases helpersDirect <;> cases ownOk <;> cases helpersOk <;> simp [WP.spec_ok]
  · simp [WP.spec_ok]
  · simp [WP.spec_ok]
  · simp [WP.spec_ok]

/-- Only an allowed `Change` or `Finish` (installing new rules) ever drops all open words, and both always do when allowed. -/
theorem rules_change_drops_all_words (k : rights.WishKind) (ownDirect ownOk helpersDirect helpersOk : Bool)
    (waitMs : U64) (pendingReady rightOk sayOk : Bool) :
    rights.dispatch_wish k ownDirect ownOk helpersDirect helpersOk waitMs pendingReady rightOk sayOk ⦃ d =>
      d.drops_all_words = true ↔ (k = .Change ∨ k = .Finish) ∧ d.allowed = true ⦄ := by
  cases k <;> unfold rights.dispatch_wish
  · simp [WP.spec_ok]
  · simp [WP.spec_ok]
  · simp [WP.spec_ok]
  · simp [WP.spec_ok]
  · simp [WP.spec_ok]
  · cases ownOk <;> cases helpersOk
    · simp [WP.spec_ok]
    · simp [WP.spec_ok]
    · simp only [↓reduceIte]
      split <;> simp [WP.spec_ok]
    · simp [WP.spec_ok]
  · cases ownDirect <;> cases helpersDirect <;> cases ownOk <;> cases helpersOk <;> simp [WP.spec_ok]
  · cases ownDirect <;> cases helpersDirect <;> cases ownOk <;> cases helpersOk <;> simp [WP.spec_ok]
  · cases pendingReady <;> simp [WP.spec_ok]
  · simp [WP.spec_ok]
  · simp [WP.spec_ok]

#print axioms unvested_says
#print axioms rest_le
#print axioms locked_before
#print axioms all_at_the_end
#print axioms never_back
#print axioms cancel_rest_says
#print axioms may_give_says
#print axioms no_buys_is_owed
#print axioms pass_allowed_says
#print axioms decided_says
#print axioms nobody_decides_nothing
#print axioms take_says
#print axioms never_more_than_the_total
#print axioms never_more_at_once
#print axioms never_more_in_a_period
#print axioms counted_where_it_lies
#print axioms word_holds_says
#print axioms word_holds_expired
#print axioms direct_voice_says
#print axioms decide_group_says
#print axioms right_window_active_says
#print axioms reserves_window_ok_says
#print axioms act_obeys_wish
#print axioms only_act_or_take_emits_gives
#print axioms helpers_cannot_spend_or_agree_deal
#print axioms change_respects_timelock
#print axioms change_obeys_wish
#print axioms only_act_or_change_drops_word
#print axioms rules_change_drops_all_words
end RightsProof

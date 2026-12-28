import BookStrike
/-!
What `crates/book/strike` reckons, proved over the Lean that Charon and Aeneas make of the Rust that `crates/book` runs. `AsTheKernel.lean` proves that this is
what `Rows` of the kernel says.
-/
open Aeneas Aeneas.Std Result
namespace BookStrikeProof

/-- Lean spec of `Rows.own`. -/
def specOwnedBy (ownerMatches bound untilReached : Bool) : Bool :=
  ownerMatches && (!bound || untilReached)

theorem owned_by_eq (ownerMatches bound untilReached : Bool) :
    book_strike.owned_by ownerMatches bound untilReached ⦃ b => b = specOwnedBy ownerMatches bound untilReached ⦄ := by
  unfold book_strike.owned_by specOwnedBy
  cases ownerMatches <;> cases bound <;> cases untilReached <;> simp

/-- Which takes pay for what is asked (`Rows.pay1`). -/
theorem counts_eq (toOwner owed theirs : Bool) :
    book_strike.counts toOwner owed theirs ⦃ b => b = (!toOwner && !owed && !theirs) ⦄ := by
  unfold book_strike.counts
  cases toOwner <;> cases owed <;> cases theirs <;> simp

/-- Lean spec of `Rows.may` (non-owner clause). -/
def specLetsTake (today from_ : Nat) (untilReached byMatches byAny onlyOk backToOwner laysNew : Bool) : Bool :=
  !laysNew && (if byAny then !backToOwner else byMatches) && (onlyOk || backToOwner) && decide (from_ ≤ today) && !untilReached

theorem lets_take_eq (today from_ : U64) (untilReached byMatches byAny onlyOk backToOwner laysNew : Bool) :
    book_strike.lets_take today from_ untilReached byMatches byAny onlyOk backToOwner laysNew ⦃ b =>
      b = specLetsTake today.val from_.val untilReached byMatches byAny onlyOk backToOwner laysNew ⦄ := by
  unfold book_strike.lets_take specLetsTake
  have hby : (if byAny = true then ok (decide ¬backToOwner = true) else ok byMatches) ⦃ x =>
      x = if byAny then !backToOwner else byMatches ⦄ := by
    cases byAny <;> cases backToOwner <;> simp
  step with hby as ⟨byOk, hbyOk⟩
  subst hbyOk
  cases byAny <;> cases backToOwner <;> cases byMatches <;> cases laysNew <;> cases onlyOk <;> cases untilReached
  all_goals
    simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
      Bool.and_false, Bool.and_true, Bool.or_false, Bool.or_true, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  all_goals
    first
    | (simp only [WP.spec_ok]; done)
    | (split <;> rename_i h <;> rw [WP.spec_ok] <;>
       first
       | rfl
       | exact (decide_eq_true (by scalar_tac)).symm
       | exact (decide_eq_false (by scalar_tac)).symm
       | (simp only [decide_not, not_true_eq_false, decide_false]; rfl))

/-- Lean spec of `Rows.price`: `(n + (piece - 1)) / piece * least`. -/
def specPrice (piece least n : Nat) : Nat :=
  ((n + (piece - 1)) / piece) * least

private theorem ceil_div_eq {n p : Nat} (hn : 0 < n) (hp : 0 < p) :
    1 + (n - 1) / p = (n + (p - 1)) / p := by
  have h1 : n + (p - 1) = (n - 1) + p := by omega
  rw [h1, Nat.add_div_right _ hp]
  omega

theorem piece_price_eq (all : U128) (per : Option U128) (least n : U128) :
    book_strike.piece_price all per least n ⦃ r =>
      let piece := match per with | some p => p.val | none => all.val
      (n.val = 0 ∨ least.val = 0 → r = some 0#u128) ∧
      (0 < n.val → 0 < least.val → piece = 0 → r = none) ∧
      (0 < n.val → 0 < least.val → 0 < piece →
        match r with
        | some v => v.val = specPrice piece least.val n.val
        | none => U128.max < specPrice piece least.val n.val) ⦄ := by
  unfold book_strike.piece_price specPrice
  by_cases hn0 : n = 0#u128
  · have hnv : n.val = 0 := by subst hn0; rfl
    rw [if_pos hn0, WP.spec_ok]
    exact ⟨fun _ => rfl, fun h => by omega, fun h => by omega⟩
  · have hn_pos : 0 < n.val := by scalar_tac
    rw [if_neg hn0]
    by_cases hl0 : least = 0#u128
    · have hlv : least.val = 0 := by subst hl0; rfl
      rw [if_pos hl0, WP.spec_ok]
      exact ⟨fun _ => rfl, fun _ h => by omega, fun _ h => by omega⟩
    · have hl_pos : 0 < least.val := by scalar_tac
      rw [if_neg hl0]
      cases per with
      | none =>
        dsimp only
        by_cases ha0 : all = 0#u128
        · have hav : all.val = 0 := by subst ha0; rfl
          rw [if_pos ha0, WP.spec_ok]
          exact ⟨fun h => by omega, fun _ _ _ => rfl, fun _ _ h => by omega⟩
        · have ha_pos : 0 < all.val := by scalar_tac
          rw [if_neg ha0]
          step as ⟨i, hi⟩
          step as ⟨i1, hi1⟩
          have hi1_bound : i1.val < U128.max := by
            have hdiv : i.val / all.val ≤ i.val := Nat.div_le_self _ _
            have hmax : n.val ≤ U128.max := by scalar_tac
            omega
          step as ⟨pieces, hp⟩
          have hpieces : pieces.val = (n.val + (all.val - 1)) / all.val := by
            rw [hp, hi1, hi]; exact ceil_div_eq hn_pos ha_pos
          have hcm := U128.checked_mul_bv_spec least pieces
          refine ⟨fun h => by omega, fun _ _ h => by omega, fun _ _ _ => ?_⟩
          cases hmul : U128.checked_mul least pieces with
          | none =>
            rw [hmul] at hcm; simp only at hcm
            have : least.val * pieces.val = (n.val + (all.val - 1)) / all.val * least.val := by rw [hpieces, Nat.mul_comm]
            omega
          | some v =>
            rw [hmul] at hcm; simp only at hcm
            dsimp only; rw [hcm.2.1, hpieces, Nat.mul_comm]
      | some p =>
        dsimp only
        by_cases hp0 : p = 0#u128
        · have hpv : p.val = 0 := by subst hp0; rfl
          rw [if_pos hp0, WP.spec_ok]
          exact ⟨fun h => by omega, fun _ _ _ => rfl, fun _ _ h => by omega⟩
        · have hp_pos : 0 < p.val := by scalar_tac
          rw [if_neg hp0]
          step as ⟨i, hi⟩
          step as ⟨i1, hi1⟩
          have hi1_bound : i1.val < U128.max := by
            have hdiv : i.val / p.val ≤ i.val := Nat.div_le_self _ _
            have hmax : n.val ≤ U128.max := by scalar_tac
            omega
          step as ⟨pieces, hp⟩
          have hpieces : pieces.val = (n.val + (p.val - 1)) / p.val := by
            rw [hp, hi1, hi]; exact ceil_div_eq hn_pos hp_pos
          have hcm := U128.checked_mul_bv_spec least pieces
          refine ⟨fun h => by omega, fun _ _ h => by omega, fun _ _ _ => ?_⟩
          cases hmul : U128.checked_mul least pieces with
          | none =>
            rw [hmul] at hcm; simp only at hcm
            have : least.val * pieces.val = (n.val + (p.val - 1)) / p.val * least.val := by rw [hpieces, Nat.mul_comm]
            omega
          | some v =>
            rw [hmul] at hcm; simp only at hcm
            dsimp only; rw [hcm.2.1, hpieces, Nat.mul_comm]

/-- Lean spec of `Rows.Standing.after`. -/
def specStandingAfter (nextMs periodMs nowMs : Nat) : Nat :=
  let p := if periodMs = 0 then 1 else periodMs
  min (nextMs + p * ((nowMs - nextMs) / p + 1)) U64.max

private theorem u64_max_val : (core.num.U64.MAX).val = U64.max := by
  simp [core.num.U64.MAX, U64.rMax, U64.max, U64.numBits]

theorem standing_after_eq (nextMs periodMs nowMs : U64) :
    book_strike.standing_after nextMs periodMs nowMs ⦃ r =>
      r.val = specStandingAfter nextMs.val periodMs.val nowMs.val ⦄ := by
  unfold book_strike.standing_after specStandingAfter
  have hmax := u64_max_val
  have hp_spec : (if periodMs = 0#u64 then ok 1#u64 else ok periodMs) ⦃ p =>
      p.val = (if periodMs.val = 0 then 1 else periodMs.val) ∧ 0 < p.val ⦄ := by
    split <;> rename_i h
    · have hv : periodMs.val = 0 := by subst h; rfl
      rw [WP.spec_ok, if_pos hv]; exact ⟨rfl, by decide⟩
    · have hv : 0 < periodMs.val := by scalar_tac
      have hne : periodMs.val ≠ 0 := by omega
      rw [WP.spec_ok, if_neg hne]; exact ⟨rfl, hv⟩
  step with hp_spec as ⟨p, hp_eq, hp_pos⟩
  have hdiff_spec : (if nowMs >= nextMs then nowMs - nextMs else ok 0#u64) ⦃ d => d.val = nowMs.val - nextMs.val ⦄ := by
    split <;> rename_i hge
    · step as ⟨d, hd⟩; omega
    · rw [WP.spec_ok]; scalar_tac
  step with hdiff_spec as ⟨diff, hdiff⟩
  step as ⟨begun, hbegun⟩
  have hbegun_val : begun.val = (nowMs.val - nextMs.val) / p.val := by rw [hbegun, hdiff]
  step as ⟨o, ho⟩
  have hsteps_spec : (match o with | none => ok core.num.U64.MAX | some v => ok v) ⦃ s =>
      s.val = min (begun.val + 1) U64.max ⦄ := by
    cases o with
    | none => simp only at ho; rw [WP.spec_ok, hmax]; omega
    | some v => simp only at ho; rw [WP.spec_ok]; omega
  step with hsteps_spec as ⟨steps, hsteps⟩
  step as ⟨o1, ho1⟩
  have hspan_spec : (match o1 with | none => ok core.num.U64.MAX | some v => ok v) ⦃ s =>
      s.val = min (p.val * (begun.val + 1)) U64.max ⦄ := by
    cases o1 with
    | none =>
      simp only at ho1; rw [WP.spec_ok, hmax]
      have : p.val * steps.val ≤ p.val * (begun.val + 1) := Nat.mul_le_mul_left p.val (by omega)
      omega
    | some v =>
      simp only at ho1; rw [WP.spec_ok]
      by_cases hb : begun.val + 1 ≤ U64.max
      · have hs : steps.val = begun.val + 1 := by omega
        rw [hs] at ho1; omega
      · have hs : steps.val = U64.max := by omega
        have h1 : U64.max ≤ p.val * U64.max := by simpa using Nat.mul_le_mul_right U64.max hp_pos
        have h2 : p.val * U64.max ≤ p.val * (begun.val + 1) := Nat.mul_le_mul_left _ (by omega)
        rw [hs] at ho1
        omega
  step with hspan_spec as ⟨span, hspan⟩
  step as ⟨o2, ho2⟩
  cases o2 with
  | none =>
    simp only at ho2; rw [WP.spec_ok, hmax, ← hp_eq, ← hbegun_val]; omega
  | some v =>
    simp only at ho2; rw [WP.spec_ok, ← hp_eq, ← hbegun_val]; omega

theorem deduct_eq (left n : U128) :
    book_strike.deduct left n ⦃ r =>
      match r with
      | some v => n.val ≤ left.val ∧ v.val = left.val - n.val
      | none => left.val < n.val ⦄ := by
  unfold book_strike.deduct
  have h := U128.checked_sub_bv_spec left n
  rw [WP.spec_ok]
  cases hsub : U128.checked_sub left n with
  | none => rw [hsub] at h; simp only at h; omega
  | some v => rw [hsub] at h; simp only at h; exact ⟨h.1, h.2.1⟩

theorem settle_balance_eq (balance takenOut paidIn : U128) :
    book_strike.settle_balance balance takenOut paidIn ⦃ r =>
      match r with
      | some v => takenOut.val ≤ balance.val ∧ balance.val - takenOut.val + paidIn.val ≤ U128.max ∧ v.val = balance.val - takenOut.val + paidIn.val
      | none => ¬ (takenOut.val ≤ balance.val ∧ balance.val - takenOut.val + paidIn.val ≤ U128.max) ⦄ := by
  unfold book_strike.settle_balance
  step as ⟨o, ho⟩
  cases o with
  | none => simp only at ho; rw [WP.spec_ok]; omega
  | some after =>
    simp only at ho
    have h := U128.checked_add_bv_spec after paidIn
    rw [WP.spec_ok]
    cases hadd : U128.checked_add after paidIn with
    | none => rw [hadd] at h; simp only at h; omega
    | some v => rw [hadd] at h; simp only at h; exact ⟨by omega, by omega, by omega⟩

/-- Sum of amounts taken from row `k` across a list of moves. -/
def takenFrom (k : Nat) : List book_strike.Move → Nat
  | [] => 0
  | m :: ms => (if m.row.val = k then m.n.val else 0) + takenFrom k ms

/-- Sum of external (non-owner, non-return) amounts taken from row `k` across a list of moves. -/
def usedFrom (k : Nat) : List book_strike.Move → Nat
  | [] => 0
  | m :: ms => (if m.row.val = k ∧ m.own = false ∧ m.to_owner = false then m.n.val else 0) + usedFrom k ms

private theorem takenFrom_append (k : Nat) (a b : List book_strike.Move) :
    takenFrom k (a ++ b) = takenFrom k a + takenFrom k b := by
  induction a with
  | nil => simp [takenFrom]
  | cons m ms ih => simp [takenFrom, ih, Nat.add_assoc]

private theorem usedFrom_append (k : Nat) (a b : List book_strike.Move) :
    usedFrom k (a ++ b) = usedFrom k a + usedFrom k b := by
  induction a with
  | nil => simp [usedFrom]
  | cons m ms ih => simp [usedFrom, ih, Nat.add_assoc]

private theorem list_take_succ_eq {α : Type} (l : List α) {j : Nat} (hj : j < l.length) :
    l.take (j + 1) = l.take j ++ [l[j]] :=
  List.take_succ_eq_append_getElem hj

theorem within_eq (limit : Option U128) (drawn : U128) :
    book_strike.within limit drawn ⦃ b => b = true ↔ ∀ l, limit = some l → drawn.val ≤ l.val ⦄ := by
  unfold book_strike.within
  cases limit with
  | none => rw [WP.spec_ok]; simp
  | some l => rw [WP.spec_ok]; simp only [decide_eq_true_eq, Option.some.injEq]; constructor
              · rintro h _ rfl; scalar_tac
              · intro h; have := h l rfl; scalar_tac

/-- What others draw by one take (`Rows.used1`). -/
def drawnBy (m : book_strike.Move) : Nat := if m.own = false ∧ m.to_owner = false then m.n.val else 0

theorem drawn_le (m : book_strike.Move) : drawnBy m ≤ m.n.val := by unfold drawnBy; split <;> omega
theorem used_le_taken (k : Nat) (ms : List book_strike.Move) : usedFrom k ms ≤ takenFrom k ms := by
  induction ms with
  | nil => simp [usedFrom, takenFrom]
  | cons m ms ih =>
    simp only [usedFrom, takenFrom]
    by_cases hk : m.row.val = k <;> simp only [hk, true_and, false_and, if_true, if_false]
    · split <;> omega
    · omega

/-- What has to hold of the row that `m` takes from, once those of `before` are carried out (`Rows.moves`): there is one, whoever takes may, others stay within
    the limit, and enough is left. -/
def Holds (lots : List book_strike.Lot) (before : List book_strike.Move) (m : book_strike.Move) : Prop :=
  m.allowed = true ∧ ∃ x, lots[m.row.val]? = some x ∧
    (∀ l, x.limit = some l → usedFrom m.row.val before + drawnBy m ≤ l.val) ∧ takenFrom m.row.val before + m.n.val ≤ x.n.val

/-- **The takes go through just when each holds after those before it.** Then each row has left what was in it without all that was taken, and what others drew
    is counted, within its limit. -/
theorem strike_moves_eq (lots : Slice book_strike.Lot) (moves : Slice book_strike.Move) :
    book_strike.strike_moves lots moves ⦃ r =>
      match r with
      | .Done left used =>
        left.val.length = lots.val.length ∧
        used.val.length = lots.val.length ∧
        (∀ (t : Nat) (ht : t < moves.val.length), Holds lots.val (moves.val.take t) moves.val[t]) ∧
        (∀ (k : Nat) (hk : k < lots.val.length) (hl : k < left.val.length) (hu : k < used.val.length),
          (left.val[k]'hl).val + takenFrom k moves.val = (lots.val[k]'hk).n.val ∧
          (used.val[k]'hu).val = usedFrom k moves.val)
      | _ => ∃ (t : Nat) (ht : t < moves.val.length), ¬ Holds lots.val (moves.val.take t) moves.val[t] ⦄ := by
  unfold book_strike.strike_moves
  have hloop0 : book_strike.strike_moves_loop0 lots (alloc.vec.Vec.new U128) (alloc.vec.Vec.new U128) 0#usize
      ⦃ p =>
        p.1.val.length = lots.val.length ∧
        p.2.val.length = lots.val.length ∧
        (∀ (k : Nat) (hk : k < lots.val.length) (hl : k < p.1.val.length) (hu : k < p.2.val.length),
          (p.1.val[k]'hl).val = (lots.val[k]'hk).n.val ∧ (p.2.val[k]'hu).val = 0) ⦄ := by
    unfold book_strike.strike_moves_loop0
    apply loop.spec_decr_nat (measure := fun st : alloc.vec.Vec U128 × alloc.vec.Vec U128 × Usize => lots.val.length - st.2.2.val)
      (inv := fun st =>
        st.2.2.val ≤ lots.val.length ∧
        st.1.val.length = st.2.2.val ∧
        st.2.1.val.length = st.2.2.val ∧
        ∀ (k : Nat) (hk : k < st.2.2.val) (hi : k < lots.val.length) (hl : k < st.1.val.length) (hu : k < st.2.1.val.length),
          (st.1.val[k]'hl).val = (lots.val[k]'hi).n.val ∧ (st.2.1.val[k]'hu).val = 0)
    · rintro ⟨left, used, i⟩ ⟨hi_le, hlen_l, hlen_u, hinv⟩
      dsimp only at hi_le hlen_l hlen_u hinv ⊢
      simp only [book_strike.strike_moves_loop0.body]
      split <;> rename_i hlt
      · have hi_lt : i.val < lots.val.length := by scalar_tac
        have hroom : lots.val.length ≤ Usize.max := by scalar_tac
        step as ⟨x, hx⟩
        step as ⟨left1, hleft1⟩
        step as ⟨used1, hused1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, by simp [hleft1, hlen_l]; omega, by simp [hused1, hlen_u]; omega, fun k hk hi hl hu => ?_, by omega⟩
        by_cases hki : k < i.val
        · have hl_get : left1.val[k]'hl = left.val[k]'(by omega) := by
            simp [hleft1, List.getElem_append_left (by omega : k < left.val.length)]
          have hu_get : used1.val[k]'hu = used.val[k]'(by omega) := by
            simp [hused1, List.getElem_append_left (by omega : k < used.val.length)]
          rw [hl_get, hu_get]; exact hinv k hki hi (by omega) (by omega)
        · have hkeq : k = i.val := by omega
          subst hkeq
          have hl_get : left1.val[i.val]'hl = x.n := by simp [hleft1, hlen_l]
          have hu_get : used1.val[i.val]'hu = 0#u128 := by simp [hused1, hlen_u]
          rw [hl_get, hu_get, hx]; exact ⟨rfl, rfl⟩
      · rw [WP.spec_ok]; dsimp only
        have hi_eq : i.val = lots.val.length := by scalar_tac
        refine ⟨by omega, by omega, fun k hk hl hu => hinv k (by omega) hk hl hu⟩
    · dsimp only; refine ⟨by scalar_tac, by simp, by simp, fun k hk => by scalar_tac⟩
  step with hloop0 as ⟨left0, used0, hlen_l0, hlen_u0, hinit0⟩
  unfold book_strike.strike_moves_loop1
  apply loop.spec_decr_nat (measure := fun st : alloc.vec.Vec U128 × alloc.vec.Vec U128 × Usize => moves.val.length - st.2.2.val)
    (inv := fun st =>
      st.2.2.val ≤ moves.val.length ∧
      st.1.val.length = lots.val.length ∧
      st.2.1.val.length = lots.val.length ∧
      (∀ (t : Nat) (_ : t < st.2.2.val) (hm : t < moves.val.length), Holds lots.val (moves.val.take t) (moves.val[t]'hm)) ∧
      ∀ (k : Nat) (hk : k < lots.val.length) (hl : k < st.1.val.length) (hu : k < st.2.1.val.length),
        (st.1.val[k]'hl).val + takenFrom k (moves.val.take st.2.2.val) = (lots.val[k]'hk).n.val ∧
        (st.2.1.val[k]'hu).val = usedFrom k (moves.val.take st.2.2.val))
  · rintro ⟨left, used, j⟩ ⟨hj_le, hlen_l, hlen_u, hall, hcons⟩
    dsimp only at hj_le hlen_l hlen_u hall hcons ⊢
    simp only [book_strike.strike_moves_loop1.body]
    split <;> rename_i hlt
    · have hj_lt : j.val < moves.val.length := by scalar_tac
      have hroom : moves.val.length ≤ Usize.max := by scalar_tac
      step as ⟨m, hm⟩
      -- Any reason why this one doesn't hold is one why not all of them do
      have fails : ¬ Holds lots.val (moves.val.take j.val) m →
          ∃ (t : Nat) (ht : t < moves.val.length), ¬ Holds lots.val (moves.val.take t) moves.val[t] :=
        fun h => ⟨j.val, hj_lt, by rw [← hm]; exact h⟩
      by_cases hal : m.allowed = true
      · rw [if_pos hal]
        split <;> rename_i hge
        · rw [WP.spec_ok]
          refine fails fun h => ?_
          obtain ⟨_, x, hx, _⟩ := h
          have := (List.getElem?_eq_some_iff.mp hx).1
          scalar_tac
        · have hrow : m.row.val < lots.val.length := by scalar_tac
          have hrow_l : m.row.val < left.val.length := by omega
          have hrow_u : m.row.val < used.val.length := by omega
          obtain ⟨hleft, hused⟩ := hcons m.row.val hrow hrow_l hrow_u
          step as ⟨l, hl⟩
          have hlot : lots.val[m.row.val]? = some l := by rw [List.getElem?_eq_getElem hrow, ← hl]
          have there : Holds lots.val (moves.val.take j.val) m →
              (∀ most, l.limit = some most → usedFrom m.row.val (moves.val.take j.val) + drawnBy m ≤ most.val) ∧
              takenFrom m.row.val (moves.val.take j.val) + m.n.val ≤ l.n.val := by
            rintro ⟨_, x, hx, h⟩
            rw [hlot] at hx; cases hx; exact h
          have hdrawn : (if m.own = true then ok 0#u128 else if m.to_owner = true then ok 0#u128 else ok m.n) ⦃ d => d.val = drawnBy m ⦄ := by
            unfold drawnBy
            cases m.own <;> cases m.to_owner <;> simp
          step with hdrawn as ⟨drawn, hd⟩
          step as ⟨was, hwas⟩
          have hwas' : was.val = usedFrom m.row.val (moves.val.take j.val) := by rw [← hused, hwas]
          step as ⟨o, ho⟩
          cases o with
          | none =>
            simp only at ho
            have big : ¬ Holds lots.val (moves.val.take j.val) m := by
              intro h
              have h2 := (there h).2
              have h3 := used_le_taken m.row.val (moves.val.take j.val)
              have h4 := drawn_le m
              have h5 : l.n.val ≤ U128.max := by scalar_tac
              omega
            cases l.limit <;> · rw [WP.spec_ok]; exact fails big
          | some next =>
            simp only at ho
            have hnext : next.val = usedFrom m.row.val (moves.val.take j.val) + drawnBy m := by omega
            step with within_eq l.limit next as ⟨w, hw⟩
            by_cases hwt : w = true
            · rw [if_pos hwt]
              have hlim := hw.mp hwt
              step as ⟨cur, hcur⟩
              have hcur' : cur.val + takenFrom m.row.val (moves.val.take j.val) = l.n.val := by
                rw [hl, ← hleft, hcur]
              step with deduct_eq cur m.n as ⟨o1, ho1⟩
              cases o1 with
              | none =>
                rw [WP.spec_ok]; simp only at ho1
                refine fails fun h => ?_
                have := (there h).2
                omega
              | some rem =>
                obtain ⟨hle, hrem⟩ := ho1
                step as ⟨_, backL, _, hbackL⟩
                step as ⟨_, backU, _, hbackU⟩
                step as ⟨j1, hj1⟩
                have hthis : Holds lots.val (moves.val.take j.val) m :=
                  ⟨hal, l, hlot, fun most hmost => by have := hlim most hmost; omega, by omega⟩
                refine ⟨by omega, by simp [hbackL, hlen_l], by simp [hbackU, hlen_u], fun t ht hmt => ?_, fun k hk hkl hku => ?_, by omega⟩
                · by_cases htj : t < j.val
                  · exact hall t htj hmt
                  · have hteq : t = j.val := by omega
                    subst hteq; rw [← hm]; exact hthis
                · rw [hj1, list_take_succ_eq moves.val hj_lt, takenFrom_append, usedFrom_append, ← hm]
                  obtain ⟨ht, hu⟩ := hcons k hk (by omega) (by omega)
                  by_cases hkr : m.row.val = k
                  · subst hkr
                    have hgl : (backL rem).val[m.row.val]'hkl = rem := by simp [hbackL]
                    have hgu : (backU next).val[m.row.val]'hku = next := by simp [hbackU]
                    rw [hgl, hgu, hnext, hrem, ← hl]
                    refine ⟨?_, ?_⟩
                    · simp only [takenFrom, if_true]; omega
                    · simp only [usedFrom, drawnBy, true_and]; omega
                  · have hgl : (backL rem).val[k]'hkl = left.val[k]'(by omega) := by simp [hbackL, List.getElem_set_ne hkr]
                    have hgu : (backU next).val[k]'hku = used.val[k]'(by omega) := by simp [hbackU, List.getElem_set_ne hkr]
                    rw [hgl, hgu]
                    simp only [takenFrom, usedFrom, hkr, if_false, false_and, Nat.add_zero]
                    exact ⟨ht, hu⟩
            · rw [if_neg hwt, WP.spec_ok]
              refine fails fun h => hwt (hw.mpr fun most hmost => ?_)
              have := (there h).1 most hmost
              omega
      · rw [if_neg hal, WP.spec_ok]
        exact fails fun h => hal h.1
    · rw [WP.spec_ok]
      have hj_eq : j.val = moves.val.length := by scalar_tac
      have htake : moves.val.take j.val = moves.val := by rw [hj_eq, List.take_length]
      refine ⟨hlen_l, hlen_u, fun t ht => hall t (by omega) ht, fun k hk hl hu => ?_⟩
      have hc := hcons k hk hl hu
      rw [htake] at hc
      exact hc
  · dsimp only
    refine ⟨by scalar_tac, hlen_l0, hlen_u0, fun t ht => by scalar_tac, fun k hk hl hu => ?_⟩
    have h0 : (0#usize).val = 0 := rfl
    rw [h0]; simp only [List.take_zero, takenFrom, usedFrom, Nat.add_zero]
    exact hinit0 k hk hl hu

/-- One obligation is covered iff `due_ok` holds and either `due = 0` or `paid_ok ∧ due ≤ paid`. -/
def obligationCovered (o : book_strike.Obligation) : Prop :=
  o.due_ok = true ∧ (o.due.val = 0 ∨ (o.paid_ok = true ∧ o.due.val ≤ o.paid.val))

theorem all_covered_eq (items : Slice book_strike.Obligation) :
    book_strike.all_covered items ⦃ b =>
      b = true ↔ ∀ (k : Nat) (hk : k < items.val.length), obligationCovered items.val[k] ⦄ := by
  unfold book_strike.all_covered book_strike.all_covered_loop
  apply loop.spec_decr_nat (measure := fun j : Usize => items.val.length - j.val)
    (inv := fun j : Usize => j.val ≤ items.val.length ∧
      ∀ (k : Nat) (hk : k < items.val.length), k < j.val → obligationCovered items.val[k])
  · intro j ⟨hj_le, hj_inv⟩
    simp only [book_strike.all_covered_loop.body]
    split <;> rename_i hlt
    · have hj_lt : j.val < items.val.length := by scalar_tac
      have hroom : items.val.length ≤ Usize.max := by scalar_tac
      step as ⟨item, hitem⟩
      by_cases hdok : item.due_ok = true
      · rw [if_pos hdok]
        split <;> rename_i hpos
        · by_cases hpok : item.paid_ok = true
          · rw [if_pos hpok]
            split <;> rename_i hltp
            · rw [WP.spec_ok]; simp only [Bool.false_eq_true, false_iff]
              intro hall
              have := hall j.val hj_lt
              rw [← hitem] at this
              rcases this.2 with h0 | ⟨_, hge⟩ <;> scalar_tac
            · step as ⟨j1, hj1⟩
              refine ⟨by omega, fun k hk hkj1 => ?_, by omega⟩
              by_cases hkj : k < j.val
              · exact hj_inv k hk hkj
              · have hkeq : k = j.val := by omega
                subst hkeq; rw [← hitem]
                exact ⟨hdok, Or.inr ⟨hpok, by scalar_tac⟩⟩
          · rw [if_neg hpok, WP.spec_ok]; simp only [Bool.false_eq_true, false_iff]
            intro hall
            have := hall j.val hj_lt
            rw [← hitem] at this
            rcases this.2 with h0 | ⟨hp, _⟩
            · scalar_tac
            · exact absurd hp hpok
        · step as ⟨j1, hj1⟩
          refine ⟨by omega, fun k hk hkj1 => ?_, by omega⟩
          by_cases hkj : k < j.val
          · exact hj_inv k hk hkj
          · have hkeq : k = j.val := by omega
            subst hkeq; rw [← hitem]
            exact ⟨hdok, Or.inl (by scalar_tac)⟩
      · rw [if_neg hdok, WP.spec_ok]; simp only [Bool.false_eq_true, false_iff]
        intro hall
        have := hall j.val hj_lt
        rw [← hitem] at this
        exact absurd this.1 hdok
    · rw [WP.spec_ok]
      have hj_eq : j.val = items.val.length := by scalar_tac
      exact ⟨fun _ k hk => hj_inv k hk (by omega), fun _ => rfl⟩
  · exact ⟨by scalar_tac, fun _ _ h => by scalar_tac⟩

#print axioms owned_by_eq
#print axioms counts_eq
#print axioms lets_take_eq
#print axioms piece_price_eq
#print axioms standing_after_eq
#print axioms within_eq
#print axioms deduct_eq
#print axioms settle_balance_eq
#print axioms strike_moves_eq
#print axioms all_covered_eq
end BookStrikeProof

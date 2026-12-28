import BookStrikeProof
import Rows
/-!
What the book reckons in Rust is what Lean's kernel reckons: `Rows` here is the very file of `formal/lean` that the laws of rows are proved about.
A row and a take are given as the kernel has them, and what the Rust is handed about them as `crates/book/src/rows.rs` works it out.
-/
open Aeneas Aeneas.Std Result BookStrikeProof
namespace AsTheKernel

theorem owned_by_is (today : Nat) (r : Rows.Row) (who : Rows.Place) :
    book_strike.owned_by (decide (who = r.owner)) r.bound (decide (r.until_ ≤ today)) ⦃ b => b = Rows.own today r who ⦄ :=
  owned_by_eq _ _ _

/-- What the Rust counts as payment is what the kernel counts: nothing that goes back to whose it was, and nothing that is theirs already. `terms`: whether the row's
terms give it to them for nothing and somebody else only carries it there, as `rows.rs` works it out. -/
theorem counts_is (r : Rows.Row) (t : Rows.Take) (terms : Bool)
    (h : terms = (decide (t.who ≠ r.owner) && decide (r.least = 0) && (decide (r.by_ = none) || decide (r.only = some t.to)))) :
    book_strike.counts (decide (t.to = r.owner)) t.owed terms ⦃ b => b = (decide (r.owner ≠ t.to) && !Rows.theirs r t) ⦄ := by
  refine WP.spec_mono (counts_eq _ _ _) fun b hb => ?_
  subst hb h
  have other : decide (r.owner ≠ t.to) = !decide (t.to = r.owner) := by
    by_cases e : t.to = r.owner
    · simp [e]
    · have : r.owner ≠ t.to := fun x => e x.symm
      simp [e, this]
  rw [other]
  simp only [Rows.theirs, Bool.not_or, Bool.and_assoc]

theorem lets_take_is (today from_ : U64) (r : Rows.Row) (t : Rows.Take) (hf : from_.val = r.from_) :
    book_strike.lets_take today from_ (decide (r.until_ ≤ today.val)) (decide (r.by_ = some t.who)) (decide (r.by_ = none))
      (decide (r.only = none ∨ r.only = some t.to)) (decide (t.to = r.owner)) (decide (t.as_ ≠ none))
    ⦃ b => (Rows.own today.val r t.who || b) = Rows.may today.val r t ⦄ := by
  have h := lets_take_eq today from_ (decide (r.until_ ≤ today.val)) (decide (r.by_ = some t.who)) (decide (r.by_ = none))
      (decide (r.only = none ∨ r.only = some t.to)) (decide (t.to = r.owner)) (decide (t.as_ ≠ none))
  refine WP.spec_mono h fun b hb => ?_
  subst hb
  unfold specLetsTake Rows.may
  congr 1
  rw [hf]
  have day : (today.val < r.until_) = ¬ (r.until_ ≤ today.val) := by simp
  simp only [day]
  by_cases h1 : t.as_ = none <;> by_cases h2 : r.by_ = none <;> by_cases h3 : t.to = r.owner <;> by_cases h4 : r.from_ ≤ today.val <;>
    by_cases h5 : r.until_ ≤ today.val <;> simp [h1, h2, h3, h4, h5] <;> (try split) <;> simp_all

private theorem price_of {piece least n : Nat} {x : Option U128} {r : Rows.Row} (hp : r.per = piece) (hpos : 0 < r.per) (hl : r.least = least)
    (free : n = 0 ∨ least = 0 → x = some 0#u128)
    (priced : 0 < n → 0 < least → 0 < piece → match (generalizing := false) x with | some v => v.val = specPrice piece least n | none => U128.max < specPrice piece least n) :
    match (generalizing := false) x with | some v => v.val = Rows.price r n | none => U128.max < Rows.price r n := by
  subst hp hl
  by_cases h : n = 0 ∨ r.least = 0
  · rw [free h]
    unfold Rows.price
    rcases h with h | h
    · have : (n + (r.per - 1)) / r.per = 0 := Nat.div_eq_of_lt (by omega)
      simp [this]
    · simp [h]
  · exact priced (by omega) (by omega) hpos

theorem price_is (all : U128) (per : Option U128) (least n : U128) (r : Rows.Row)
    (hp : r.per = match per with | some p => p.val | none => all.val) (hpos : 0 < r.per) (hl : r.least = least.val) :
    book_strike.piece_price all per least n ⦃ x => match x with
      | some v => v.val = Rows.price r n.val
      | none => U128.max < Rows.price r n.val ⦄ :=
  WP.spec_mono (piece_price_eq all per least n) fun _ ⟨free, _, priced⟩ => price_of hp hpos hl free priced

theorem standing_is (nextMs periodMs nowMs : U64) (st : Rows.Standing) (hn : st.nextMs = nextMs.val) (hp : st.periodMs = periodMs.val) (hpos : 0 < st.periodMs) :
    book_strike.standing_after nextMs periodMs nowMs ⦃ x => x.val = (st.after nowMs.val).nextMs ⦄ := by
  refine WP.spec_mono (standing_after_eq nextMs periodMs nowMs) fun x hx => ?_
  rw [hx]
  unfold specStandingAfter Rows.Standing.after
  have : periodMs.val ≠ 0 := by omega
  simp [this, hn, hp, U64.max, U64.numBits]

/-! ## The takes of a deal -/

/-- What the Rust is told of a row. -/
def LotIs (r : Rows.Row) (x : book_strike.Lot) : Prop := x.n.val = r.n ∧ x.limit.map (·.val) = r.standing.map (·.perPeriod)
/-- What it is told of a take: who takes may do it at all, and a standing order's time has come, but for what goes back to the owner. -/
def MoveIs (nowMs : Nat) (rows : Rows.State) (t : Rows.Take) (m : book_strike.Move) : Prop :=
  m.row.val = t.row ∧ m.n.val = t.n ∧ 0 < t.n ∧ ∃ r, rows[t.row]? = some r ∧ m.own = Rows.own (nowMs / 86400000) r t.who ∧ m.to_owner = decide (t.to = r.owner) ∧
    m.allowed = (m.own || (m.to_owner || decide (∀ st, r.standing = some st → st.nextMs ≤ nowMs)) && Rows.may (nowMs / 86400000) r t)

/-- What the kernel asks of the takes themselves: that all may, that standing orders are kept to, and that enough is there. -/
def Goes (nowMs : Nat) (rows : Rows.State) (ts : List Rows.Take) (after : Rows.State) : Prop :=
  (∀ t ∈ ts, ∃ r, rows[t.row]? = some r ∧ Rows.may (nowMs / 86400000) r t = true) ∧
  (∀ i r, rows[i]? = some r → Rows.standingOk nowMs r (Rows.all (Rows.used1 (nowMs / 86400000) r i) ts) = true) ∧
  Rows.moves (nowMs / 86400000) rows ts = some after

/-- What is taken from a row, as the kernel's takes have it. -/
def T (k : Nat) (ts : List Rows.Take) : Nat := (ts.map fun t => if t.row = k then t.n else 0).sum
@[simp] theorem T_nil (k) : T k [] = 0 := rfl
@[simp] theorem T_cons (k t ts) : T k (t :: ts) = (if t.row = k then t.n else 0) + T k ts := by simp [T]

theorem T_upto (k : Nat) : ∀ (ts : List Rows.Take) (j : Nat) (hj : j < ts.length), ts[j].row = k → T k (ts.take j) + ts[j].n ≤ T k ts
  | t :: ts, 0, _, h => by simp only [List.getElem_cons_zero] at h ⊢; simp [h]
  | t :: ts, j + 1, hj, h => by
    have := T_upto k ts j (by simpa using hj) (by simpa using h)
    simp only [List.take_succ_cons, T_cons, List.getElem_cons_succ]; omega

theorem moves_left {today : Nat} : ∀ {ts : List Rows.Take} {s s' : Rows.State}, Rows.moves today s ts = some s' →
    ∀ k r, s[k]? = some r → ∃ r', s'[k]? = some r' ∧ r'.n + T k ts = r.n := by
  intro ts
  induction ts with
  | nil => intro s s' h k r hr; cases h; exact ⟨r, hr, by simp⟩
  | cons t ts ih =>
    intro s s' h k r hr
    simp only [Rows.moves] at h
    split at h
    · rename_i s1 h1
      unfold Rows.move at h1
      split at h1
      · rename_i x hx
        split at h1
        · rename_i hle
          cases h1
          have hk := (List.getElem?_eq_some_iff.mp hr).1
          by_cases hkt : t.row = k
          · subst hkt
            rw [hr] at hx; cases hx
            obtain ⟨r', h2, h3⟩ := ih h t.row { r with n := r.n - t.n } (by
              rw [List.getElem?_append_left (by simpa using hk)]; simp [hk])
            exact ⟨r', h2, by simp only at h3; simp; omega⟩
          · obtain ⟨r', h2, h3⟩ := ih h k r (by
              rw [List.getElem?_append_left (by simpa using hk), List.getElem?_set_ne hkt]; exact hr)
            exact ⟨r', h2, by simp [hkt]; exact h3⟩
        · cases h1
      · cases h1
    · cases h

theorem moves_go {today : Nat} : ∀ {ts : List Rows.Take} {s : Rows.State},
    (∀ j (hj : j < ts.length), ∃ r, s[ts[j].row]? = some r ∧ T ts[j].row (ts.take j) + ts[j].n ≤ r.n) → ∃ s', Rows.moves today s ts = some s' := by
  intro ts
  induction ts with
  | nil => intro s _; exact ⟨s, rfl⟩
  | cons t ts ih =>
    intro s h
    obtain ⟨r, hr, hle⟩ := h 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, T_nil, Nat.zero_add] at hr hle
    have hk := (List.getElem?_eq_some_iff.mp hr).1
    simp only [Rows.moves, Rows.move, hr, hle, if_true]
    refine ih fun j hj => ?_
    obtain ⟨x, hx, hxle⟩ := h (j + 1) (by simpa using hj)
    simp only [List.getElem_cons_succ, List.take_succ_cons, T_cons] at hx hxle
    have hk' := (List.getElem?_eq_some_iff.mp hx).1
    by_cases hkt : t.row = ts[j].row
    · rw [← hkt, hr] at hx; cases hx
      refine ⟨{ r with n := r.n - t.n }, ?_, ?_⟩
      · rw [List.getElem?_append_left (by simpa using hk'), ← hkt]; simp [hk]
      · simp only [hkt, if_true] at hxle; simp only; omega
    · refine ⟨x, ?_, ?_⟩
      · rw [List.getElem?_append_left (by simpa using hk'), List.getElem?_set_ne hkt]; exact hx
      · simp only [hkt, if_false, Nat.zero_add] at hxle; exact hxle

section
variable {nowMs : Nat} {rows : Rows.State}

theorem taken_same (k : Nat) : ∀ {ts ms}, List.Forall₂ (MoveIs nowMs rows) ts ms → takenFrom k ms = T k ts
  | _, _, .nil => rfl
  | _, _, .cons h t => by obtain ⟨h1, h2, _⟩ := h; simp only [takenFrom, T_cons, h1, h2, taken_same k t]

theorem drawn_same {k r t m} (hr : rows[k]? = some r) (h : MoveIs nowMs rows t m) :
    (if m.row.val = k then drawnBy m else 0) = Rows.used1 (nowMs / 86400000) r k t := by
  obtain ⟨h1, h2, _, x, hx, ho, hto, _⟩ := h
  unfold Rows.used1 drawnBy
  by_cases hk : t.row = k
  · subst hk; rw [hr] at hx; cases hx
    simp only [h1, if_true, ho, hto, h2, true_and]
    by_cases a : t.to = r.owner <;> cases b : Rows.own (nowMs / 86400000) r t.who <;> simp [a]
  · simp [h1, hk]

theorem used_same {k r} (hr : rows[k]? = some r) : ∀ {ts ms}, List.Forall₂ (MoveIs nowMs rows) ts ms →
    usedFrom k ms = Rows.all (Rows.used1 (nowMs / 86400000) r k) ts
  | _, _, .nil => rfl
  | _, _, .cons (a := t) (b := m) h rest => by
    have := drawn_same hr h
    simp only [usedFrom, Rows.all, List.map_cons, List.sum_cons]
    rw [used_same hr rest, ← this]
    unfold drawnBy Rows.all
    by_cases hk : m.row.val = k <;> simp [hk]
end

theorem prefix_used (k : Nat) (ms : List book_strike.Move) : ∀ j, usedFrom k (ms.take j) ≤ usedFrom k ms := by
  induction ms with
  | nil => intro j; simp
  | cons m ms ih =>
    intro j
    cases j with
    | zero => simp [usedFrom]
    | succ j => simp only [List.take_succ_cons, usedFrom]; have := ih j; omega
theorem step_used (k : Nat) (ms : List book_strike.Move) {j : Nat} (hj : j < ms.length) :
    usedFrom k (ms.take (j + 1)) = usedFrom k (ms.take j) + (if ms[j].row.val = k then drawnBy ms[j] else 0) := by
  rw [List.take_succ_eq_append_getElem hj]
  generalize ms.take j = a
  induction a with
  | nil => simp only [List.nil_append, usedFrom, drawnBy]; by_cases h : ms[j].row.val = k <;> simp [h]
  | cons x a ih => simp only [List.cons_append, usedFrom, ih]; omega

/-- **The takes of a deal go through in Rust just when they do in Lean's kernel,** and leave as much in every row. What is drawn from each is the kernel's too, so
    that its price is that of `price_is`. -/
theorem strike_is (nowMs : Nat) (rows : Rows.State) (ts : List Rows.Take) (lots : Slice book_strike.Lot) (moves : Slice book_strike.Move)
    (hl : List.Forall₂ LotIs rows lots.val) (hm : List.Forall₂ (MoveIs nowMs rows) ts moves.val) :
    book_strike.strike_moves lots moves ⦃ x => match x with
      | .Done left used => ∃ after, Goes nowMs rows ts after ∧ ∀ (k : Nat) (r : Rows.Row), rows[k]? = some r →
          ∃ n u r', left.val[k]? = some n ∧ used.val[k]? = some u ∧ after[k]? = some r' ∧ n.val = r'.n ∧ u.val = Rows.all (Rows.used1 (nowMs / 86400000) r k) ts
      | _ => ∀ after, ¬ Goes nowMs rows ts after ⦄ := by
  have len := hl.length_eq
  have mlen := hm.length_eq
  have lot : ∀ {k : Nat} {r : Rows.Row}, rows[k]? = some r → ∃ x, lots.val[k]? = some x ∧ LotIs r x := by
    intro k r hr
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hr
    exact ⟨lots.val[k]'(by omega), List.getElem?_eq_getElem _, (List.forall₂_iff_get.mp hl).2 k hk (by omega)⟩
  have mv : ∀ {j} (hj : j < ts.length), MoveIs nowMs rows ts[j] (moves.val[j]'(by omega)) := fun hj => (List.forall₂_iff_get.mp hm).2 _ hj (by omega)
  have pre : ∀ j, List.Forall₂ (MoveIs nowMs rows) (ts.take j) (moves.val.take j) := fun j => List.forall₂_take j hm
  refine WP.spec_mono (strike_moves_eq lots moves) fun x hx => ?_
  -- What the kernel asks gives each take what it needs
  have needs : ∀ after, Goes nowMs rows ts after → ∀ (j : Nat) (hj : j < moves.val.length), Holds lots.val (moves.val.take j) moves.val[j] := by
    intro after ⟨may, standing, go⟩ j hj
    have hjt : j < ts.length := by omega
    have hmv := mv hjt
    obtain ⟨h1, h2, h0, r, hr, ho, hto, hal⟩ := hmv
    obtain ⟨x, hx, hxn, hxl⟩ := lot hr
    have total := used_same (nowMs := nowMs) hr hm
    have st := standing _ r hr
    rw [← total] at st
    have here : usedFrom ts[j].row (moves.val.take j) + drawnBy moves.val[j] ≤ usedFrom ts[j].row moves.val := by
      have a := step_used ts[j].row moves.val hj
      have b := prefix_used ts[j].row moves.val (j + 1)
      simp only [h1, if_true] at a; omega
    refine ⟨?_, x, by rw [h1]; exact hx, ?_, ?_⟩
    · rw [hal]
      obtain ⟨r2, hr2, hmay⟩ := may _ (List.getElem_mem hjt)
      rw [hr] at hr2; cases hr2
      rw [hmay]
      by_cases a : moves.val[j].own = true
      · simp [a]
      · by_cases b : moves.val[j].to_owner = true
        · simp [b]
        · have : drawnBy moves.val[j] = moves.val[j].n.val := by simp [drawnBy, a, b]
          have pos : usedFrom ts[j].row moves.val ≠ 0 := by omega
          simp only [Rows.standingOk, pos, if_false] at st
          simp only [Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
          refine Or.inr (Or.inr fun s hs => ?_)
          rw [hs] at st; simp at st; exact st.1
    · intro l hlim
      rw [hlim] at hxl
      obtain ⟨s, hs, hsl⟩ : ∃ s, r.standing = some s ∧ s.perPeriod = l.val := by
        cases h : r.standing with
        | none => rw [h] at hxl; cases hxl
        | some s => rw [h] at hxl; simp at hxl; exact ⟨s, rfl, hxl.symm⟩
      rw [h1]
      by_cases pos : usedFrom ts[j].row moves.val = 0
      · omega
      · simp only [Rows.standingOk, pos, if_false, hs, decide_eq_true_eq] at st
        omega
    · obtain ⟨r', _, hsum⟩ := moves_left go _ r hr
      rw [h1, taken_same _ (pre j), h2, hxn]
      have := T_upto ts[j].row ts j hjt rfl
      omega
  cases x with
  | NotAllowed => obtain ⟨t, ht, no⟩ := hx; exact fun after ok => no (needs after ok t ht)
  | TooLittle => obtain ⟨t, ht, no⟩ := hx; exact fun after ok => no (needs after ok t ht)
  | Done left used =>
    obtain ⟨hll, hlu, holds, sums⟩ := hx
    have go : ∃ s', Rows.moves (nowMs / 86400000) rows ts = some s' := by
      refine moves_go fun j hj => ?_
      obtain ⟨h1, h2, _, r, hr, _⟩ := mv hj
      obtain ⟨_, x, hx, _, enough⟩ := holds j (by omega)
      obtain ⟨y, hy, hyn, _⟩ := lot hr
      rw [h1, hy] at hx; cases hx
      refine ⟨r, hr, ?_⟩
      rw [h1, taken_same _ (pre j), h2, hyn] at enough
      exact enough
    obtain ⟨after, go⟩ := go
    refine ⟨after, ⟨?_, ?_, go⟩, ?_⟩
    · intro t ht
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
      obtain ⟨_, _, _, r, hr, ho, _, hal⟩ := mv hj
      refine ⟨r, hr, ?_⟩
      have := (holds j (by omega)).1
      rw [hal] at this
      by_cases a : (moves.val[j]'(by omega)).own = true
      · rw [ho] at a; simp [Rows.may, a]
      · simp only [a, Bool.false_or, Bool.and_eq_true] at this; exact this.2
    · intro k r hr
      obtain ⟨x, hx, _, hxl⟩ := lot hr
      rw [← used_same (nowMs := nowMs) hr hm]
      by_cases pos : usedFrom k moves.val = 0
      · simp [Rows.standingOk, pos]
      · simp only [Rows.standingOk, pos, if_false]
        cases hs : r.standing with
        | none => rfl
        | some s =>
          -- Something is drawn, so there is a first take that draws, and by its turn the time had come; and each stays within the limit
          have both : ∀ j, j ≤ moves.val.length → usedFrom k (moves.val.take j) = 0 ∨ (s.nextMs ≤ nowMs ∧ usedFrom k (moves.val.take j) ≤ s.perPeriod) := by
            intro j
            induction j with
            | zero => intro _; left; simp [usedFrom]
            | succ j ih =>
              intro hj
              have hjm : j < moves.val.length := by omega
              rw [step_used k moves.val hjm]
              by_cases hk : (moves.val[j]).row.val = k
              · simp only [hk, if_true]
                by_cases hd : drawnBy moves.val[j] = 0
                · rw [hd, Nat.add_zero]; exact ih (by omega)
                · right
                  obtain ⟨al, y, hy, lim, _⟩ := holds j hjm
                  rw [hk, hx] at hy; cases hy
                  rw [hs] at hxl
                  obtain ⟨l, hl1, hl2⟩ : ∃ l, x.limit = some l ∧ l.val = s.perPeriod := by
                    cases h : x.limit with
                    | none => rw [h] at hxl; cases hxl
                    | some l => rw [h] at hxl; simp at hxl; exact ⟨l, rfl, hxl⟩
                  have := lim l hl1
                  rw [hk] at this
                  refine ⟨?_, by omega⟩
                  obtain ⟨h1, _, _, r2, hr2, _, _, hal⟩ := mv (j := j) (by omega)
                  rw [← h1, hk, hr] at hr2; cases hr2
                  rw [hal] at al
                  unfold drawnBy at hd
                  have hno : moves.val[j].own = false ∧ moves.val[j].to_owner = false := by
                    by_cases h : moves.val[j].own = false ∧ moves.val[j].to_owner = false
                    · exact h
                    · simp [h] at hd
                  simp only [hno.1, hno.2, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at al
                  exact al.1 s hs
              · simp only [hk, if_false, Nat.add_zero]; exact ih (by omega)
          have := both moves.val.length (Nat.le_refl _)
          rw [List.take_length] at this
          simp only [decide_eq_true_eq]
          rcases this with h | h
          · exact absurd h pos
          · exact h
    · intro k r hr
      have hk := (List.getElem?_eq_some_iff.mp hr).1
      obtain ⟨x, hx, hxn, _⟩ := lot hr
      obtain ⟨r', hr', hsum⟩ := moves_left go k r hr
      obtain ⟨a, b⟩ := sums k (by omega) (by omega) (by omega)
      refine ⟨left.val[k]'(by omega), used.val[k]'(by omega), r', List.getElem?_eq_getElem _, List.getElem?_eq_getElem _, hr', ?_, ?_⟩
      · rw [taken_same k hm] at a
        have : (lots.val[k]'(by omega)) = x := by rw [List.getElem?_eq_getElem (by omega)] at hx; exact Option.some.inj hx
        rw [this, hxn] at a; omega
      · rw [b, used_same hr hm]

#print axioms owned_by_is
#print axioms counts_is
#print axioms lets_take_is
#print axioms price_is
#print axioms standing_is
#print axioms strike_is
end AsTheKernel

/-!
# Free units per window (`spend`)

Models Chronolog's `rust/core/tree/src/allowance.rs` (`packages/kernel/src/allowance.ts`) and proves its laws.
No rule of the ledger uses it yet: it is there for the free payments of Spec 13 §8 and Spec 14 §3.
- Each call grants at most `units` and never exceeds `most` in its window (`spend_bounds`).
- Asking with `0` units leaves the stored row unchanged (`spend_zero_unchanged`).
- Splitting or combining spends inside one window grants the exact same total free units (`spend_same_window_additive`).
- Across any non-decreasing sequence of calls from an empty row, the total free units granted in any window `w` never
  exceed `most` (`spend_window_cap`).
- Once time reaches `again`, the new window starts fresh with all `most` units available (`spend_next_window_resets`).
- The 16-byte little-endian row encoding round-trips losslessly (`row_roundtrip`).
-/

namespace ChronologLedger.Allowance

/-- 366 days in milliseconds (`MAX_WINDOW`). -/
def maxWindow : Nat := 31622400000
/-- Last moment a JS date can name (`MAX_TIME`). -/
def maxTime : Nat := 8640000000000000
/-- Largest exact JS integer (`MAX_UNITS`). -/
def maxUnits : Nat := 2 ^ 53 - 1

/-- The stored counter: window number and units spent in that window. -/
structure Row where
  window : Nat
  used : Nat
  deriving DecidableEq, Repr

/-- The outcome of `spend`. -/
structure Spent where
  row : Option Row
  free : Nat
  left : Nat
  again : Nat
  deriving DecidableEq, Repr

/-- Units already spent in `number`, as `row` records it. -/
def usedIn (row : Option Row) (number : Nat) : Nat :=
  match row with
  | some r => if r.window = number then r.used else 0
  | none => 0

/-- Exact model of `chronolog_tree::allowance::spend`. -/
def spend (row : Option Row) (at_ units window most : Nat) : Option Spent :=
  if at_ > maxTime ∨ units > maxUnits ∨ most > maxUnits ∨ window = 0 ∨ window > maxWindow then
    none
  else
    let number := at_ / window
    let used := usedIn row number
    let left := most - used
    let free := min units left
    let nextRow := if free = 0 then row else some ⟨number, used + free⟩
    some ⟨nextRow, free, left - free, (number + 1) * window⟩

/-- Little-endian `k`-byte encoding of a natural number. -/
def encodeLe : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n % 256) :: encodeLe k (n / 256)

/-- Little-endian decoding of bytes. -/
def decodeLe : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * decodeLe bs

/-- 16-byte little-endian row encoding matching `allowance.rs`. -/
def encodeRow (r : Row) : List UInt8 := encodeLe 8 r.window ++ encodeLe 8 r.used

/-- 16-byte little-endian row decoding matching `allowance.rs`. -/
def decodeRow (bs : List UInt8) : Option Row :=
  if bs.length = 16 then some ⟨decodeLe (bs.take 8), decodeLe (bs.drop 8)⟩ else none

private theorem encodeLe_length : ∀ k n, (encodeLe k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [encodeLe, encodeLe_length k (n / 256)]

private theorem decodeLe_encodeLe : ∀ k n, n < 256 ^ k → decodeLe (encodeLe k n) = n
  | 0, n, h => by simp [encodeLe, decodeLe]; omega
  | k + 1, n, h => by
    have hpow : 256 ^ (k + 1) = 256 * 256 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hlt : n / 256 < 256 ^ k := by omega
    have hbyte : (UInt8.ofNat (n % 256)).toNat = n % 256 :=
      UInt8.toNat_ofNat_of_lt (n := n % 256) (by show n % 256 < 256; omega)
    simp only [encodeLe, decodeLe, hbyte, decodeLe_encodeLe k (n / 256) hlt]
    omega

/-- The 16-byte little-endian encoding of an allowance row round-trips for all `u64` fields. -/
theorem row_roundtrip {r : Row} (hw : r.window < 2 ^ 64) (hu : r.used < 2 ^ 64) :
    decodeRow (encodeRow r) = some r := by
  have hlen : (encodeLe 8 r.window).length = 8 := encodeLe_length 8 r.window
  have hlen2 : (encodeLe 8 r.used).length = 8 := encodeLe_length 8 r.used
  have hw' : r.window < 256 ^ 8 := by omega
  have hu' : r.used < 256 ^ 8 := by omega
  unfold decodeRow encodeRow
  rw [List.length_append, hlen, hlen2]
  simp only [List.take_left' hlen, List.drop_left' hlen, decodeLe_encodeLe 8 r.window hw', decodeLe_encodeLe 8 r.used hu', ↓reduceIte]

/-- Core bounds of a single `spend` call. -/
theorem spend_bounds {row : Option Row} {at_ units window most : Nat} {s : Spent}
    (h : spend row at_ units window most = some s) :
    s.free ≤ units ∧ s.free + s.left ≤ most ∧ at_ < s.again ∧ s.again ≤ at_ + window ∧
    usedIn s.row (at_ / window) = usedIn row (at_ / window) + s.free := by
  unfold spend at h
  split at h
  · cases h
  · rename_i ok
    simp only [Option.some.injEq] at h
    subst h
    simp only
    have hw : 0 < window := by omega
    have hdiv : at_ = window * (at_ / window) + at_ % window := (Nat.div_add_mod at_ window).symm
    have hmod : at_ % window < window := Nat.mod_lt at_ hw
    refine ⟨Nat.min_le_left _ _, ?_, ?_, ?_, ?_⟩
    · omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (at_ / window) window]; omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (at_ / window) window]; omega
    · split
      · rename_i hzero; omega
      · simp [usedIn]

/-- Asking with 0 units leaves the stored row untouched and grants 0 free units. -/
theorem spend_zero_unchanged {row : Option Row} {at_ window most : Nat} {s : Spent}
    (h : spend row at_ 0 window most = some s) :
    s.row = row ∧ s.free = 0 := by
  unfold spend at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    subst h
    simp

/-- Two spends in the same window grant the exact same total free units as one combined spend. -/
theorem spend_same_window_additive {row : Option Row} {at₁ at₂ u₁ u₂ window most : Nat} {s₁ s₂ : Spent}
    (same : at₁ / window = at₂ / window)
    (h₁ : spend row at₁ u₁ window most = some s₁)
    (h₂ : spend s₁.row at₂ u₂ window most = some s₂) :
    s₁.free + s₂.free = min (u₁ + u₂) (most - usedIn row (at₁ / window)) ∧
    s₂.left = most - (usedIn row (at₁ / window) + s₁.free + s₂.free) := by
  have b₁ := spend_bounds h₁
  unfold spend at h₁ h₂
  split at h₁
  · cases h₁
  · split at h₂
    · cases h₂
    · simp only [Option.some.injEq] at h₁ h₂
      subst h₁; subst h₂
      have hu : usedIn (if min u₁ (most - usedIn row (at₁ / window)) = 0 then row else some ⟨at₁ / window, usedIn row (at₁ / window) + min u₁ (most - usedIn row (at₁ / window))⟩) (at₂ / window) =
          usedIn row (at₁ / window) + min u₁ (most - usedIn row (at₁ / window)) := by
        rw [← same]
        exact b₁.2.2.2.2
      simp only at hu ⊢
      rw [hu]
      omega

/-- Once time reaches `s₁.again`, the next window resets and grants up to `most` fresh units. -/
theorem spend_next_window_resets {row : Option Row} {at₁ at₂ u₁ u₂ window most : Nat} {s₁ s₂ : Spent}
    (h₁ : spend row at₁ u₁ window most = some s₁)
    (h₂ : spend s₁.row at₂ u₂ window most = some s₂)
    (fresh : s₁.again ≤ at₂)
    (prev : (row.map Row.window).getD 0 ≤ at₁ / window) :
    s₂.free = min u₂ most ∧ s₂.left = most - min u₂ most := by
  unfold spend at h₁ h₂
  split at h₁
  · cases h₁
  · split at h₂
    · cases h₂
    · rename_i ok₁ ok₂
      simp only [Option.some.injEq] at h₁ h₂
      subst h₁; subst h₂
      have hw : 0 < window := by omega
      have hgt : at₁ / window < at₂ / window := by
        have h1 : (at₁ / window + 1) * window ≤ at₂ := fresh
        have h2 : at₁ / window + 1 ≤ at₂ / window := (Nat.le_div_iff_mul_le hw).mpr h1
        omega
      have hzero : usedIn (if min u₁ (most - usedIn row (at₁ / window)) = 0 then row else some ⟨at₁ / window, usedIn row (at₁ / window) + min u₁ (most - usedIn row (at₁ / window))⟩) (at₂ / window) = 0 := by
        split
        · cases row with
          | none => rfl
          | some r =>
            simp only [Option.map_some, Option.getD_some] at prev
            have hne : r.window ≠ at₂ / window := by omega
            simp [usedIn, hne]
        · have hne : at₁ / window ≠ at₂ / window := by omega
          simp [usedIn, hne]
      simp only at hzero ⊢
      rw [hzero]
      omega

/-- A sequence of `spend` calls from `row`, recording the `(window, free)` pair of each call. -/
inductive Run (window most : Nat) : Option Row → Nat → List (Nat × Nat) → Option Row → Prop where
  | nil {row minAt} : Run window most row minAt [] row
  | step {row minAt at_ units s rest endRow} :
      minAt ≤ at_ →
      spend row at_ units window most = some s →
      Run window most s.row at_ rest endRow →
      Run window most row minAt ((at_ / window, s.free) :: rest) endRow

/-- Total free units granted in window `w` over a recorded trace. -/
def grantedIn (w : Nat) (trace : List (Nat × Nat)) : Nat :=
  ((trace.filter fun e => e.1 = w).map Prod.snd).sum

private theorem run_window_bound {window most : Nat} {row endRow : Option Row} {minAt : Nat} {trace : List (Nat × Nat)}
    (run : Run window most row minAt trace endRow)
    (inv : ∀ r, row = some r → r.window ≤ minAt / window ∧ r.used ≤ most)
    (w : Nat) :
    (minAt / window ≤ w → usedIn row w + grantedIn w trace ≤ most) ∧
    (w < minAt / window → grantedIn w trace = 0) := by
  induction run with
  | @nil row minAt =>
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    cases row with
    | none => simp [usedIn, grantedIn]
    | some r =>
      have ⟨_, hu⟩ := inv r rfl
      simp only [usedIn, grantedIn, List.filter_nil, List.map_nil, List.sum_nil, Nat.add_zero]
      split <;> omega
  | @step row minAt at_ units s rest endRow hle hs _ ih =>
    have hdiv : minAt / window ≤ at_ / window := Nat.div_le_div_right hle
    have b := spend_bounds hs
    have nextInv : ∀ r, s.row = some r → r.window ≤ at_ / window ∧ r.used ≤ most := by
      intro r hr
      unfold spend at hs
      split at hs
      · cases hs
      · simp only [Option.some.injEq] at hs
        subst hs
        simp only at hr
        split at hr
        · have ⟨h1, h2⟩ := inv r hr
          exact ⟨Nat.le_trans h1 hdiv, h2⟩
        · simp only [Option.some.injEq] at hr
          subst hr
          refine ⟨Nat.le_refl _, ?_⟩
          cases row with
          | none => simp [usedIn]; omega
          | some r₀ =>
            have ⟨_, h2⟩ := inv r₀ rfl
            simp only [usedIn]
            split <;> omega
    have ⟨ihGe, ihLt⟩ := ih nextInv
    refine ⟨fun hmw => ?_, fun hlt => ?_⟩
    · by_cases heq : at_ / window = w
      · subst heq
        have hstep := ihGe (Nat.le_refl _)
        have hused := b.2.2.2.2
        simp only [grantedIn, List.filter_cons, decide_true, ↓reduceIte, List.map_cons, List.sum_cons] at hstep ⊢
        omega
      · simp only [grantedIn, List.filter_cons, heq, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hgt : at_ / window < w
        · have hstep := ihGe (Nat.le_of_lt hgt)
          have hsame : usedIn s.row w = usedIn row w := by
            unfold spend at hs
            split at hs
            · cases hs
            · simp only [Option.some.injEq] at hs
              subst hs
              simp only
              split
              · rfl
              · have hne : at_ / window ≠ w := by omega
                have hrow0 : usedIn row w = 0 := by
                  cases row with
                  | none => rfl
                  | some r =>
                    have ⟨hrw, _⟩ := inv r rfl
                    have : r.window ≠ w := by omega
                    simp [usedIn, this]
                rw [hrow0]
                simp [usedIn, hne]
          rw [← hsame]; exact hstep
        · have hlt2 : w < at_ / window := by omega
          have hz := ihLt hlt2
          unfold grantedIn at hz
          rw [hz, Nat.add_zero]
          cases row with
          | none => simp [usedIn]
          | some r =>
            have ⟨_, hu⟩ := inv r rfl
            simp only [usedIn]
            split <;> omega
    · have hne : at_ / window ≠ w := by omega
      simp only [grantedIn, List.filter_cons, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ihLt (by omega)

/-- **Window cap.** Over any non-decreasing sequence of `spend` calls starting from an empty row,
    the total free units granted in any window `w` never exceed `most`. -/
theorem spend_window_cap {window most : Nat} {endRow : Option Row} {trace : List (Nat × Nat)}
    (run : Run window most none 0 trace endRow) (w : Nat) :
    grantedIn w trace ≤ most := by
  have ⟨h, _⟩ := run_window_bound run (fun _ hr => by cases hr) w
  have := h (by simp [Nat.zero_div])
  simpa [usedIn] using this

end ChronologLedger.Allowance

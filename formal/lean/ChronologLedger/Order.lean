import ChronologLedger.Rules

/-! # Strictly sorted lists repeat nothing -/

namespace ChronologLedger

private instance : Trans (· < · : UInt8 → UInt8 → Prop) (· < ·) (· < ·) := ⟨UInt8.lt_trans⟩
private instance : Std.Asymm (· < · : UInt8 → UInt8 → Prop) := ⟨fun _ _ => UInt8.lt_asymm⟩

theorem bytesLT_irrefl (a : ByteArray) : bytesLT a a = false := by
  simp only [bytesLT, decide_eq_false_iff_not]
  exact fun h => List.lt_asymm h h

theorem bytesLT_trans {a b c : ByteArray} (ab : bytesLT a b = true) (bc : bytesLT b c = true) :
    bytesLT a c = true := by
  simp only [bytesLT, decide_eq_true_eq] at *
  exact List.lt_trans ab bc

variable {α : Type}

private theorem sorted_cons {lt : α → α → Bool} {a b : α} {rest : List α} :
    strictlySorted lt (a :: b :: rest) = (lt a b && strictlySorted lt (b :: rest)) := by
  simp [strictlySorted]

private theorem sorted_tail {lt : α → α → Bool} {a : α} : ∀ {xs : List α},
    strictlySorted lt (a :: xs) = true → strictlySorted lt xs = true
  | [], _ => rfl
  | _ :: _, h => by rw [sorted_cons, Bool.and_eq_true] at h; exact h.2

private theorem sorted_head (lt : α → α → Bool)
    (trans : ∀ {a b c}, lt a b = true → lt b c = true → lt a c = true) :
    ∀ (a : α) (xs : List α), strictlySorted lt (a :: xs) = true → ∀ y ∈ xs, lt a y = true
  | _, [], _, y, mem => by cases mem
  | a, b :: rest, h, y, mem => by
    rw [sorted_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp mem with e | e
    · exact e ▸ h.1
    · exact trans h.1 (sorted_head lt trans b rest h.2 y e)

theorem sorted_nodup (lt : α → α → Bool) (irrefl : ∀ a, lt a a = false)
    (trans : ∀ {a b c}, lt a b = true → lt b c = true → lt a c = true) :
    ∀ (xs : List α), strictlySorted lt xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | a :: xs, h => by
    refine List.nodup_cons.mpr ⟨fun mem => ?_, sorted_nodup lt irrefl trans xs (sorted_tail h)⟩
    have := sorted_head lt trans a xs h a mem
    rw [irrefl] at this
    contradiction

theorem sortedIds_nodup {ids : List Digest32} (h : sortedIds ids) : ids.Nodup :=
  sorted_nodup bytesLT bytesLT_irrefl bytesLT_trans ids h

end ChronologLedger

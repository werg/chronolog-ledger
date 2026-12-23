import ChronologLedger.Rows

/-! # What a deal leaves, row by row (Spec 17 §2)

`Rows.nothing_is_made` says that no sum changes. For the ledger's books that isn't enough: they also have to know which of the rows holds how much. -/
namespace Rows

/-- What takes take out of row `i`. -/
def takenFrom (i : Nat) (ts : List Take) : Nat := all (fun t => if t.row = i then t.n else 0) ts
/-- Row `i` once they are carried out. -/
def left (ts : List Take) (x : Row × Nat) : Row := { x.1 with n := x.1.n - takenFrom x.2 ts }

theorem takenFrom_cons (i t ts) : takenFrom i (t :: ts) = (if t.row = i then t.n else 0) + takenFrom i ts := rfl

/-- What a take leaves of its row depends on whose and what it is alone. -/
theorem laid_alike {today t} {r r' : Row} (o : r'.owner = r.owner) (w : r'.what = r.what) : laid today t r' = laid today t r := by
  unfold laid; split <;> simp [o, w]

/-- **What a deal leaves:** every row there was, less what was taken from it, and one new row for each take, in their order. -/
theorem moves_is {today : Nat} : ∀ {ts : List Take} {s x s' : State}, (∀ t ∈ ts, t.row < s.length) → moves today (s ++ x) ts = some s' →
    s' = s.zipIdx.map (left ts) ++ x ++ ts.map (fun t => laid today t (s[t.row]?.getD (plain 0 0 0))) ∧ ∀ i r, s[i]? = some r → takenFrom i ts ≤ r.n
  | [], s, x, s', _, h => by
    simp only [moves, Option.some.injEq] at h
    subst h
    have : s.zipIdx.map (left []) = s := by
      have : left [] = Prod.fst := by funext x; simp [left, takenFrom, all]
      rw [this, List.zipIdx_map_fst]
    simp [this, takenFrom, all]
  | t :: ts, s, x, s', small, h => by
    have here : t.row < s.length := small t List.mem_cons_self
    simp only [moves, move, List.getElem?_append_left here, List.getElem?_eq_getElem here] at h
    split at h
    · rename_i m e
      split at e
      · rename_i le
        simp only [Option.some.injEq] at e
        subst e
        rw [List.set_append_left _ _ here, List.append_assoc] at h
        have ih := moves_is (s := s.set t.row { s[t.row] with n := s[t.row].n - t.n }) (fun u hu => by simpa using small u (List.mem_cons_of_mem _ hu)) h
        obtain ⟨rfl, most⟩ := ih
        constructor
        · have olds : (s.set t.row { s[t.row] with n := s[t.row].n - t.n }).zipIdx.map (left ts) = s.zipIdx.map (left (t :: ts)) := by
            apply List.ext_getElem?
            intro i
            simp only [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_set, Option.map_map]
            by_cases e : t.row = i
            · subst e
              simp only [↓reduceIte, here, List.getElem?_eq_getElem here, Option.map_some, Function.comp, left, takenFrom_cons, Nat.zero_add, Nat.sub_sub]
            · simp only [ite_eq_right e]
              cases s[i]? <;> simp [left, takenFrom_cons, e]
          have news : ts.map (fun u => laid today u ((s.set t.row { s[t.row] with n := s[t.row].n - t.n })[u.row]?.getD (plain 0 0 0))) =
              ts.map (fun u => laid today u (s[u.row]?.getD (plain 0 0 0))) := by
            refine List.map_congr_left fun u hu => ?_
            have := small u (List.mem_cons_of_mem _ hu)
            by_cases e : t.row = u.row
            · rw [← e, List.getElem?_set_self here, List.getElem?_eq_getElem here]; exact laid_alike rfl rfl
            · rw [List.getElem?_set_ne e]
          rw [olds, news]
          simp [List.getElem?_eq_getElem here]
        · intro i r hr
          rw [takenFrom_cons]
          by_cases e : t.row = i
          · subst e
            have := most t.row _ (List.getElem?_set_self here)
            rw [List.getElem?_eq_getElem here, Option.some.injEq] at hr
            subst hr
            simp only [↓reduceIte] at this ⊢; omega
          · have := most i r (by rw [List.getElem?_set_ne e]; exact hr)
            rw [ite_eq_right e]; omega
      · simp at e
    · simp at h

theorem sum_add (f g : α → Nat) (l : List α) : (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega
theorem sum_zero {f : α → Nat} {l : List α} (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- **Counted by rows or by takes, it is the same.** `c`: which rows are looked at. -/
theorem by_rows (c : β → Bool) : ∀ (ts : List Take) (s : List β) (k : Nat), (∀ t ∈ ts, k ≤ t.row) →
    ((s.zipIdx k).map fun x => if c x.1 then takenFrom x.2 ts else 0).sum = (ts.map fun t => if (s[t.row - k]?).any c then t.n else 0).sum
  | [], s, k, _ => by rw [sum_zero fun x _ => by simp [takenFrom, all]]; rfl
  | t :: ts, s, k, h => by
    have ih := by_rows c ts s k fun u hu => h u (List.mem_cons_of_mem _ hu)
    have one : ∀ (s : List β) (k : Nat), k ≤ t.row → ((s.zipIdx k).map fun x => if c x.1 ∧ t.row = x.2 then t.n else 0).sum = if (s[t.row - k]?).any c then t.n else 0 := by
      intro s
      induction s with
      | nil => simp
      | cons b s ih =>
        intro k le
        simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
        by_cases e : t.row = k
        · subst e
          rw [sum_zero fun x hx => ?_]
          · simp
          · have := List.le_snd_of_mem_zipIdx hx
            rw [ite_eq_right]; rintro ⟨_, h⟩; omega
        · rw [ih (k + 1) (by omega), show t.row - k = (t.row - (k + 1)) + 1 by omega]
          simp [e]
    rw [List.map_cons, List.sum_cons, ← ih, ← one s k (h t List.mem_cons_self), ← sum_add]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    rw [takenFrom_cons]
    by_cases h1 : c x.1 = true <;> by_cases h2 : t.row = x.2 <;> simp [h1, h2]

end Rows

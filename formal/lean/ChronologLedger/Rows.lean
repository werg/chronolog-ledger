/-! # Things hold nothing: the kernel keeps who has what, and under which condition it may leave

A **row**: so much of something belongs to somebody. Besides the owner it may name one who can let it go (a thing, a person, or anybody),
until a day, for at least so much, only to somebody. A **deal**: takes from rows, said by those who sign and by the things that are asked.
All together are carried out, or none. Things see rows and answer; they own nothing unless they are a pool. -/
namespace Rows
abbrev Place := Nat
abbrev Asset := Nat
/-- How something may leave. -/
structure Cond where
  /-- Who may let it go within the condition, besides the owner. `none`: anybody. -/
  by_ : Option Place
  /-- The condition: for each *begun* `per` of it the owner gets at least `least` of `pay`, from others, in the same deal … -/
  pay : Asset := 0
  least : Nat := 0
  /-- … so `per` is the size of a piece, and who takes less pays for a whole one. 0: the whole row is one piece. The kernel puts the amount in when the row is laid. -/
  per : Nat := 0
  /-- … it goes only there (or back to the owner) … -/
  only : Option Place := none
  /-- … not before this day … -/
  from_ : Nat := 0
  /-- … and before this one. From then on only the owner may touch it. Nobody can move it. -/
  until_ : Nat
  /-- Written instead of a day, before the row is laid: so many days from then. The kernel puts the day in. -/
  days : Nat := 0
  /-- Whether the owner has to wait for that day too. -/
  bound : Bool := false
deriving DecidableEq, Repr
structure Row extends Cond where
  owner : Place
  what : Asset
  n : Nat
  /-- In which form the owner takes what they are paid: free, or under just this condition. A pledge arrives with "the borrower may have it back". -/
  form : Option Cond := none
deriving DecidableEq, Repr
/-- Somebody's own, with nothing attached. -/
def plain (p : Place) (a : Asset) (n : Nat) : Row := { owner := p, what := a, n := n, by_ := some p, per := 1, until_ := 0 }
structure Take where
  who : Place
  row : Nat
  n : Nat
  to : Place
  /-- With which conditions it lies there. `none`: free. Only its owner may say any. -/
  as_ : Option Row := none
deriving DecidableEq, Repr
/-- The name that stands for "whoever lays this". The kernel writes the real one in when the row is laid. No place has it. -/
def layer : Place := 0
def fill (me : Place) (p : Option Place) : Option Place := if p = some layer then some me else p
/-- What was written, once it's laid: by whom, and until which day. This is the only place where anything is filled in. -/
def filled (today : Nat) (me : Place) (n : Nat) (c : Cond) : Cond :=
  let day := if c.days = 0 then c.until_ else today + c.days
  { c with per := if c.per = 0 then n else c.per, by_ := fill me c.by_, only := fill me c.only, until_ := day, days := 0 }
/-- The row that a take leaves. `src`: the row it came from. -/
def laid (today : Nat) (t : Take) (src : Row) : Row := match t.as_ with
  | none => plain t.to src.what t.n
  | some c => { filled today src.owner t.n c.toCond with owner := t.to, what := src.what, n := t.n, form := c.form }
@[simp] theorem laid_owner (today t src) : (laid today t src).owner = t.to := by unfold laid; split <;> rfl
@[simp] theorem laid_what (today t src) : (laid today t src).what = src.what := by unfold laid; split <;> rfl
@[simp] theorem laid_n (today t src) : (laid today t src).n = t.n := by unfold laid; split <;> rfl
abbrev State := List Row

/-- The owner lets go of their own: whenever they like, or once the day has come. No condition holds them. -/
def own (today : Nat) (r : Row) (who : Place) : Bool := who = r.owner && (!r.bound || r.until_ ≤ today)
/-- What arrives free has the form `none`. What arrives under a condition that itself takes back something unfree has no form that anybody could write. -/
def formOf : Option Row → Option (Option Cond)
  | none => some none
  | some c => if c.form = none then some (some c.toCond) else none
/-- Who is named may also hand it back early. Who isn't may not, or any stranger could take down everybody's offers. -/
def may (today : Nat) (r : Row) (t : Take) : Bool :=
  own today r t.who ||
  (t.as_ = none && (r.by_ = some t.who || (r.by_ = none && t.to ≠ r.owner)) && r.from_ ≤ today && today < r.until_ && (r.only = none || r.only = some t.to || t.to = r.owner))
/-- What the owner is due for `n`: `least` for each piece, and for a begun one too. -/
def price (r : Row) (n : Nat) : Nat := (n + (r.per - 1)) / r.per * r.least
/-- What a take lets go from row `i` under its condition: not what goes back to the owner, nor what the owner lets go of freely. -/
def used1 (today : Nat) (r : Row) (i : Nat) (t : Take) : Nat := if t.row = i ∧ t.to ≠ r.owner ∧ own today r t.who = false then t.n else 0
def all (f : Take → Nat) (ts : List Take) : Nat := (ts.map f).sum
/-- What row `i` is owed. -/
def dueRow (today : Nat) (ts : List Take) (p : Place) (a : Asset) (c : Option Cond) (i : Nat) (r : Row) : Nat :=
  if r.owner = p ∧ r.pay = a ∧ r.form = c then price r (all (used1 today r i) ts) else 0
def dueFrom (today : Nat) (ts : List Take) (p : Place) (a : Asset) (c : Option Cond) : Nat → List Row → Nat
  | _, [] => 0
  | i, r :: rs => dueRow today ts p a c i r + dueFrom today ts p a c (i + 1) rs
def due (today : Nat) (s : State) (p : Place) (a : Asset) (c : Option Cond) (ts : List Take) : Nat := dueFrom today ts p a c 0 s
/-- What one take pays `p` in the form `c`. Else somebody could pay with what they take back. -/
def pay1 (s : State) (p : Place) (a : Asset) (c : Option Cond) (t : Take) : Nat :=
  match s[t.row]? with | some r => if t.to = p ∧ r.owner ≠ p ∧ r.what = a ∧ formOf t.as_ = some c then t.n else 0 | none => 0
/-- What one take brings `p` from others, and what it takes from them to others. -/
def in1 (s : State) (p : Place) (a : Asset) (t : Take) : Nat :=
  match s[t.row]? with | some r => if t.to = p ∧ r.owner ≠ p ∧ r.what = a then t.n else 0 | none => 0
def out1 (s : State) (p : Place) (a : Asset) (t : Take) : Nat :=
  match s[t.row]? with | some r => if t.to ≠ p ∧ r.owner = p ∧ r.what = a then t.n else 0 | none => 0
def earned (s p a ts) := all (in1 s p a) ts
def paid (s p a c ts) := all (pay1 s p a c) ts
def gone (s p a ts) := all (out1 s p a) ts

/-- One take. What is taken belongs to whom it goes, with nothing attached. -/
def move (today : Nat) (s : State) (t : Take) : Option State :=
  match s[t.row]? with
  | some r => if t.n ≤ r.n then some (s.set t.row { r with n := r.n - t.n } ++ [laid today t r]) else none
  | none => none
def moves (today : Nat) : State → List Take → Option State
  | s, [] => some s
  | s, t :: ts => match move today s t with | some s' => moves today s' ts | none => none

/-- **The kernel's whole check.** `said`: who signed and which things were asked. `wants`: what one of them must get, beside the rows' conditions. -/
structure Ok (today : Nat) (s : State) (said : List Place) (wants : Place → Asset → Option Cond → Nat) (ts : List Take) (s' : State) : Prop where
  allowed : ∀ t ∈ ts, t.who ∈ said ∧ ∃ r, s[t.row]? = some r ∧ may today r t = true
  /-- One line for everybody: all that is due to them for *all* their rows together, from others, in the form they wrote. -/
  paid : ∀ p a c, due today s p a c ts + wants p a c ≤ paid s p a c ts
  done_ : moves today s ts = some s'

def have_ (s : State) (p : Place) (a : Asset) : Nat := (s.map fun r => if r.owner = p ∧ r.what = a then r.n else 0).sum
def total (s : State) (a : Asset) : Nat := (s.map fun r => if r.what = a then r.n else 0).sum

/-! ## Laws for every thing that will ever be submitted: they speak of any takes, whoever says them and why -/
theorem sum_set (f : Row → Nat) (x r : Row) : ∀ (l : List Row) (i : Nat), l[i]? = some r →
    ((l.set i x).map f).sum + f r = (l.map f).sum + f x
  | [], _, h => by simp at h
  | y :: l, 0, h => by simp at h; subst h; simp; omega
  | y :: l, i + 1, h => by
    have := sum_set f x r l i (by simpa using h)
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons] at this ⊢; omega

theorem move_total {s s' t} (h : move today s t = some s') (a) : total s' a = total s a := by
  unfold move at h
  split at h
  · rename_i r hr
    split at h
    · rename_i le
      simp only [Option.some.injEq] at h; subst h
      have := sum_set (fun r => if r.what = a then r.n else 0) { r with n := r.n - t.n } r s t.row hr
      simp only [total, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this ⊢
      split at this <;> simp_all <;> omega
    · simp at h
  · simp at h
/-- **Nothing is made and nothing is lost.** -/
theorem nothing_is_made {s s' ts} (h : moves today s ts = some s') (a) : total s' a = total s a := by
  induction ts generalizing s with
  | nil => simp only [moves, Option.some.injEq] at h; rw [h]
  | cons t ts ih =>
    simp only [moves] at h
    split at h
    · rename_i m; rw [ih h, move_total m]
    · simp at h

/-- Everything but the amount of an old row stays as it was. -/
def Alike (r r' : Row) : Prop := r' = { r with n := r'.n }
theorem move_have {s s' t} (h : move today s t = some s') (p a) : have_ s' p a + out1 s p a t = have_ s p a + in1 s p a t := by
  unfold move at h
  split at h
  · rename_i r hr
    split at h
    · rename_i le
      simp only [Option.some.injEq] at h; subst h
      have := sum_set (fun r => if r.owner = p ∧ r.what = a then r.n else 0) { r with n := r.n - t.n } r s t.row hr
      simp only [have_, out1, in1, hr, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this ⊢
      by_cases h1 : r.owner = p <;> by_cases h2 : t.to = p <;> by_cases h3 : r.what = a <;> simp_all <;> omega
    · simp at h
  · simp at h
theorem move_rows {s s' t} (h : move today s t = some s') : ∀ i r, s[i]? = some r → ∃ r', s'[i]? = some r' ∧ Alike r r' ∧ r'.n ≤ r.n ∧ (i ≠ t.row → r' = r) := by
  unfold move at h
  split at h
  · rename_i q hq
    split at h
    · simp only [Option.some.injEq] at h; subst h
      intro i r hr
      have hi : i < s.length := (List.getElem?_eq_some_iff.mp hr).1
      rw [List.getElem?_append_left (by simpa using hi)]
      by_cases e : i = t.row
      · subst e
        rw [hq] at hr
        simp only [Option.some.injEq] at hr; subst hr
        exact ⟨_, List.getElem?_set_self hi, rfl, Nat.sub_le _ _, fun x => absurd rfl x⟩
      · exact ⟨r, by rw [List.getElem?_set_ne (Ne.symm e)]; exact hr, rfl, Nat.le_refl _, fun _ => rfl⟩
    · simp at h
  · simp at h
theorem one_alike {f : State → Take → Nat} (hf : ∀ s s' t, (∀ r, s[t.row]? = some r → ∃ r', s'[t.row]? = some r' ∧ Alike r r') → (s[t.row]?).isSome → f s' t = f s t)
    {s s' u} (h : move today s u = some s') (t : Take) (ok : (s[t.row]?).isSome) : f s' t = f s t :=
  hf s s' t (fun r hr => by obtain ⟨r', h1, h2, _⟩ := move_rows h _ r hr; exact ⟨r', h1, h2⟩) ok
theorem in_alike (p a) : ∀ s s' t, (∀ r, s[t.row]? = some r → ∃ r', s'[t.row]? = some r' ∧ Alike r r') → (s[t.row]?).isSome → in1 s' p a t = in1 s p a t := by
  intro s s' t h ok
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨r', h1, h2⟩ := h r hr
  have o : r'.owner = r.owner := by rw [h2]
  have w : r'.what = r.what := by rw [h2]
  simp only [in1, hr, h1, o, w]
theorem out_alike (p a) : ∀ s s' t, (∀ r, s[t.row]? = some r → ∃ r', s'[t.row]? = some r' ∧ Alike r r') → (s[t.row]?).isSome → out1 s' p a t = out1 s p a t := by
  intro s s' t h ok
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨r', h1, h2⟩ := h r hr
  have o : r'.owner = r.owner := by rw [h2]
  have w : r'.what = r.what := by rw [h2]
  simp only [out1, hr, h1, o, w]

/-- What everybody has afterwards, to the unit. -/
theorem all_have {s s' ts} (h : moves today s ts = some s') (there : ∀ t ∈ ts, (s[t.row]?).isSome) (p a) :
    have_ s' p a + gone s p a ts = have_ s p a + earned s p a ts := by
  induction ts generalizing s with
  | nil => simp only [moves, Option.some.injEq] at h; subst h; simp [gone, earned, all]
  | cons t ts ih =>
    simp only [moves] at h
    split at h
    · rename_i s1 m
      have there' : ∀ u ∈ ts, (s1[u.row]?).isSome := fun u hu => by
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (there u (List.mem_cons_of_mem _ hu))
        obtain ⟨r', h1, _⟩ := move_rows m _ r hr; simp [h1]
      have e := ih h there'
      have m1 := move_have m p a
      have g : gone s1 p a ts = gone s p a ts := congrArg List.sum (List.map_congr_left fun u hu =>
        one_alike (f := fun s => out1 s p a) (out_alike p a) m u (there u (List.mem_cons_of_mem _ hu)))
      have i : earned s1 p a ts = earned s p a ts := congrArg List.sum (List.map_congr_left fun u hu =>
        one_alike (f := fun s => in1 s p a) (in_alike p a) m u (there u (List.mem_cons_of_mem _ hu)))
      rw [g, i] at e
      simp only [gone, earned, all, List.map_cons, List.sum_cons] at e ⊢; omega
    · simp at h

/-- One payment serves for one form only. -/
theorem paid_le (s p a) (cs : List (Option Cond)) (nd : cs.Nodup) : ∀ ts, (cs.map fun c => paid s p a c ts).sum ≤ earned s p a ts
  | [] => by
    have : ∀ l : List (Option Cond), (l.map fun c => paid s p a c []).sum = 0 := by intro l; induction l <;> simp_all [paid, all]
    rw [this]; exact Nat.zero_le _
  | t :: ts => by
    have ih := paid_le s p a cs nd ts
    have split_ : ∀ l : List (Option Cond), (l.map fun c => paid s p a c (t :: ts)).sum = (l.map fun c => pay1 s p a c t).sum + (l.map fun c => paid s p a c ts).sum := by
      intro l; induction l with
      | nil => rfl
      | cons c l ih =>
        have e : paid s p a c (t :: ts) = pay1 s p a c t + paid s p a c ts := by simp [paid, all]
        rw [List.map_cons, List.sum_cons, ih, e, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]; omega
    have zeros_ : ∀ l : List (Option Cond), (∀ c ∈ l, pay1 s p a c t = 0) → (l.map fun c => pay1 s p a c t).sum = 0 := by
      intro l h; induction l with
      | nil => rfl
      | cons c l ih => simp only [List.map_cons, List.sum_cons, h c List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem _ hd)]
    have le1 : ∀ c, pay1 s p a c t ≤ in1 s p a t := by
      intro c; unfold pay1 in1; split
      · split <;> split <;> simp_all
      · exact Nat.le_refl _
    have one : ∀ l : List (Option Cond), l.Nodup → (l.map fun c => pay1 s p a c t).sum ≤ in1 s p a t := by
      intro l nd; induction l with
      | nil => exact Nat.zero_le _
      | cons c l ih =>
        rw [List.nodup_cons] at nd
        simp only [List.map_cons, List.sum_cons]
        by_cases f : formOf t.as_ = some c
        · rw [zeros_ l fun d hd => ?_]; · exact le1 c
          have : formOf t.as_ ≠ some d := by rw [f]; intro e; cases e; exact nd.1 hd
          unfold pay1; split
          · rw [ite_eq_right]; rintro ⟨_, _, _, h⟩; exact this h
          · rfl
        · have : pay1 s p a c t = 0 := by
            unfold pay1; split
            · rw [ite_eq_right]; rintro ⟨_, _, _, h⟩; exact f h
            · rfl
          rw [this]; have := ih nd.2; omega
    have := one cs nd
    rw [split_]
    simp only [earned, all, List.map_cons, List.sum_cons] at ih ⊢; omega

/-- **Whatever things answer and whoever signs: for all that leaves me I get at least what my own rows say, all of it together, from others.**
`cs`: any forms, each once. In every single form I get what I wrote (`Ok.paid`), and nothing counts for two of them. -/
theorem nobody_loses {today s said wants ts s'} (k : Ok today s said wants ts s') (p a) (cs : List (Option Cond)) (nd : cs.Nodup) :
    have_ s p a + (cs.map fun c => due today s p a c ts + wants p a c).sum ≤ have_ s' p a + gone s p a ts := by
  have e := all_have k.done_ (fun t ht => by obtain ⟨_, r, hr, _⟩ := k.allowed t ht; simp [hr]) p a
  have l := paid_le s p a cs nd ts
  have : ∀ l : List (Option Cond), (l.map fun c => due today s p a c ts + wants p a c).sum ≤ (l.map fun c => paid s p a c ts).sum := by
    intro l; induction l with
    | nil => exact Nat.le_refl _
    | cons c l ih => simp only [List.map_cons, List.sum_cons]; have := k.paid p a c; omega
  have := this cs
  omega

/-- What "at least `least` for each `per`" comes to: never less than that ratio, and for whole pieces exactly that. -/
theorem price_covers {r : Row} (n : Nat) (h : 0 < r.per) : n * r.least ≤ price r n * r.per ∧ (r.per ∣ n → price r n * r.per = n * r.least) := by
  unfold price
  constructor
  · rw [Nat.mul_right_comm]
    refine Nat.mul_le_mul_right _ ?_
    have := Nat.div_add_mod (n + (r.per - 1)) r.per
    have := Nat.mod_lt (n + (r.per - 1)) h
    rw [Nat.mul_comm r.per] at *; omega
  · rintro ⟨k, rfl⟩
    rw [Nat.mul_add_div h, Nat.div_eq_of_lt (by omega), Nat.add_zero, Nat.mul_right_comm, Nat.mul_comm k]
/-- **Lanes are rows,** each with its part of the amount and its own price. Whoever takes from two pays never less than for the same out of one. -/
theorem lanes_are_rows (r : Row) (m n : Nat) (h : 0 < r.per) : price r (m + n) ≤ price r m + price r n := by
  unfold price
  rw [← Nat.add_mul]
  refine Nat.mul_le_mul_right _ ?_
  have a := Nat.div_add_mod (m + (r.per - 1)) r.per
  have b := Nat.div_add_mod (n + (r.per - 1)) r.per
  have a' := Nat.mod_lt (m + (r.per - 1)) h
  have b' := Nat.mod_lt (n + (r.per - 1)) h
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h).mpr ?_)
  rw [Nat.succ_mul, Nat.add_mul, Nat.mul_comm _ r.per, Nat.mul_comm _ r.per]; omega
/-- No row that anybody lays has pieces of size 0, or nothing would be due for it. -/
theorem laid_piece (today t src) (h : 0 < t.n) (c : Row) (e : t.as_ = some c) : 0 < (laid today t src).per := by
  simp only [laid, e, filled]; split <;> omega
theorem price_zero (r : Row) : price r 0 = 0 := by
  simp only [price, Nat.zero_add]
  rcases Nat.eq_zero_or_pos r.per with h | h
  · simp [h]
  · rw [Nat.div_eq_of_lt (by omega), Nat.zero_mul]
theorem zeros {f : Take → Nat} : ∀ {ts : List Take}, (∀ t ∈ ts, f t = 0) → all f ts = 0 := by
  intro ts h
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [all, List.map_cons, List.sum_cons] at ih ⊢
    rw [h t List.mem_cons_self, ih fun u hu => h u (List.mem_cons_of_mem _ hu)]
/-- Nothing is due to `p` in `a` if no row of theirs with that price is used under its condition. -/
theorem no_due {today ts p a c} : ∀ (rs : List Row) (i : Nat),
    (∀ j r, rs[j]? = some r → r.owner = p → r.pay = a → r.form = c → ∀ t ∈ ts, used1 today r (i + j) t = 0) → dueFrom today ts p a c i rs = 0
  | [], _, _ => rfl
  | r :: rs, i, h => by
    have ih := no_due rs (i + 1) fun j q hq o y f t ht => by
      have := h (j + 1) q (by simpa using hq) o y f t ht
      rwa [show i + (j + 1) = i + 1 + j by omega] at this
    have z : dueRow today ts p a c i r = 0 := by
      unfold dueRow; split
      · rename_i e; rw [zeros fun t ht => by simpa using h 0 r (by simp) e.1 e.2.1 e.2.2 t ht, price_zero]
      · rfl
    rw [dueFrom, z, ih]

/-- **I can always leave, alone, and no thing is asked.** From the day that I wrote down myself, and at once if I didn't bind myself. -/
theorem always_leave {today : Nat} {s : State} {i : Nat} {r : Row} (hr : s[i]? = some r) (free : r.bound = false ∨ r.until_ ≤ today) :
    ∃ s', Ok today s [r.owner] (fun _ _ _ => 0) [⟨r.owner, i, r.n, r.owner, none⟩] s' ∧ have_ s' r.owner r.what = have_ s r.owner r.what := by
  have m : ∃ s', moves today s [⟨r.owner, i, r.n, r.owner, none⟩] = some s' := by simp [moves, move, hr]
  obtain ⟨s', m⟩ := m
  have z : ∀ (p a : Nat) (c : Option Cond), gone s p a [⟨r.owner, i, r.n, r.owner, none⟩] = 0 ∧ earned s p a [⟨r.owner, i, r.n, r.owner, none⟩] = 0 ∧ due today s p a c [⟨r.owner, i, r.n, r.owner, none⟩] = 0 := by
    intro p a c
    have d : due today s p a c [⟨r.owner, i, r.n, r.owner, none⟩] = 0 := no_due s 0 fun j q hq _ _ _ t ht => by
      simp only [List.mem_singleton] at ht; subst ht
      unfold used1; rw [ite_eq_right]; rintro ⟨e, h1, _⟩
      simp only [Nat.zero_add] at e; subst e
      rw [hr] at hq; cases hq; exact h1 rfl
    refine and_assoc.mp ⟨?_, d⟩
    simp only [Nat.add_zero, gone, earned, all, out1, in1, hr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    refine ⟨?_, ?_⟩
    · rw [ite_eq_right]; rintro ⟨h1, h2, _⟩; exact h1 h2
    · rw [ite_eq_right]; rintro ⟨h1, h2, _⟩; exact h2 h1
  refine ⟨s', ⟨fun t ht => ?_, fun p a c => by have := z p a c; omega, m⟩, ?_⟩
  · simp only [List.mem_singleton] at ht; subst ht
    refine ⟨List.mem_singleton.mpr rfl, r, hr, ?_⟩
    simp only [may, own]; rcases free with f | f <;> simp [f]
  · have := all_have m (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; simp [hr]) r.owner r.what
    have := z r.owner r.what none; omega

/-- A row that names none of those who spoke stays exactly as it was. So does everybody's, once its day has come. -/
theorem untouched {today : Nat} {s s' : State} {said wants ts} {i : Nat} {r : Row} (k : Ok today s said wants ts s') (hr : s[i]? = some r) (no : r.owner ∉ said)
    (h : r.until_ ≤ today ∨ (r.by_ ≠ none ∧ ∀ w ∈ said, r.by_ ≠ some w)) : s'[i]? = some r := by
  have ne : ∀ t ∈ ts, t.row ≠ i := by
    intro t ht e
    obtain ⟨hw, q, hq, m⟩ := k.allowed t ht
    rw [e, hr] at hq; cases hq
    have no' : t.who ≠ r.owner := fun x => no (x ▸ hw)
    simp only [may, own, no', decide_false, Bool.false_and, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at m
    rcases h with d | ⟨n1, n2⟩
    · omega
    · rcases m.1.1.1.2 with x | x
      · exact n2 _ hw x
      · exact n1 x.1
  have main : ∀ ts (s s' : State), moves today s ts = some s' → (∀ t ∈ ts, t.row ≠ i) → s[i]? = some r → s'[i]? = some r := by
    intro ts
    induction ts with
    | nil => intro s s' h _ hr; simp only [moves, Option.some.injEq] at h; rw [← h]; exact hr
    | cons t ts ih =>
      intro s s' h ne hr
      simp only [moves] at h
      split at h
      · rename_i m
        obtain ⟨r', h1, _, _, h4⟩ := move_rows m i r hr
        rw [h4 (Ne.symm (ne t List.mem_cons_self))] at h1
        exact ih _ _ h (fun u hu => ne u (List.mem_cons_of_mem _ hu)) h1
      · simp at h
  exact main ts s s' k.done_ ne hr

/-- Each of my rows is paid its own price, however many of them one deal uses. -/
theorem each_row_is_paid {today ts p a c} : ∀ (rs : List Row) (i j : Nat) (r : Row), rs[j]? = some r → r.owner = p → r.pay = a → r.form = c →
    price r (all (used1 today r (i + j)) ts) ≤ dueFrom today ts p a c i rs
  | [], _, _, _, h, _, _, _ => by simp at h
  | q :: rs, i, 0, r, h, o, y, f => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp [dueFrom, dueRow, o, y, f]
  | q :: rs, i, j + 1, r, h, o, y, f => by
    have := each_row_is_paid (today := today) (ts := ts) rs (i + 1) j r (by simpa using h) o y f
    rw [show i + 1 + j = i + (j + 1) by omega] at this
    simp only [dueFrom]; omega

/-! ## The order doesn't matter: all are asked at once and see the same rows, and only sums count -/
def taken (i : Nat) (ts : List Take) : Nat := all (fun t => if t.row = i then t.n else 0) ts
theorem can {ts : List Take} : ∀ {s : State}, (∀ t ∈ ts, (s[t.row]?).isSome) →
    ((∃ s', moves today s ts = some s') ↔ ∀ i r, s[i]? = some r → taken i ts ≤ r.n) := by
  induction ts with
  | nil => intro s _; simp [moves, taken, all]
  | cons t ts ih =>
    intro s there
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (there t List.mem_cons_self)
    have cons_ : ∀ i, taken i (t :: ts) = (if t.row = i then t.n else 0) + taken i ts := fun i => by simp [taken, all]
    by_cases le : t.n ≤ r.n
    · have m : move today s t = some (s.set t.row { r with n := r.n - t.n } ++ [laid today t r]) := by simp [move, hr, le]
      simp only [moves, m]
      have th : ∀ u ∈ ts, u.row < s.length := fun u hu => by
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (there u (List.mem_cons_of_mem _ hu))
        exact (List.getElem?_eq_some_iff.mp hq).1
      rw [ih (fun u hu => by have := th u hu; simp; omega)]
      have hl := (List.getElem?_eq_some_iff.mp hr).1
      constructor
      · intro h i q hq
        have hi := (List.getElem?_eq_some_iff.mp hq).1
        rw [cons_]
        by_cases e : t.row = i
        · subst e; rw [hr] at hq; cases hq
          have := h t.row { r with n := r.n - t.n } (by rw [List.getElem?_append_left (by simpa using hl), List.getElem?_set_self hl])
          simp only at this; simp only [ite_true]; omega
        · have := h i q (by rw [List.getElem?_append_left (by simpa using hi), List.getElem?_set_ne e]; exact hq)
          simp only [e, ite_false]; omega
      · intro h i q hq
        by_cases hi : i < s.length
        · rw [List.getElem?_append_left (by simpa using hi)] at hq
          by_cases e : t.row = i
          · subst e; rw [List.getElem?_set_self hl] at hq
            simp only [Option.some.injEq] at hq; subst hq
            have := h t.row r hr; rw [cons_] at this; simp only [ite_true] at this; simp only; omega
          · rw [List.getElem?_set_ne e] at hq
            have := h i q hq; rw [cons_] at this; omega
        · have : taken i ts = 0 := zeros fun u hu => by have := th u hu; rw [ite_eq_right]; omega
          omega
    · constructor
      · rintro ⟨s', h⟩; simp [moves, move, hr, le] at h
      · intro h; have := h t.row r hr; rw [cons_] at this; simp only [ite_true] at this; omega
theorem all_perm (f : Take → Nat) {x y : List Take} (h : x.Perm y) : all f x = all f y := (h.map f).sum_nat
theorem due_perm {today x y p a c} (h : x.Perm y) : ∀ (rs : List Row) i, dueFrom today x p a c i rs = dueFrom today y p a c i rs
  | [], _ => rfl
  | r :: rs, i => by simp only [dueFrom, dueRow, all_perm _ h, due_perm h rs]
/-- **In whatever order they are asked and their answers are put together: all orders are carried out or none, and everybody has the same.** -/
theorem no_order {today s said wants x y s'} (h : x.Perm y) (k : Ok today s said wants x s') :
    ∃ s'', Ok today s said wants y s'' ∧ ∀ p a, have_ s'' p a = have_ s' p a := by
  have tx : ∀ t ∈ x, (s[t.row]?).isSome := fun t ht => by obtain ⟨_, r, hr, _⟩ := k.allowed t ht; simp [hr]
  have ty : ∀ t ∈ y, (s[t.row]?).isSome := fun t ht => tx t (h.mem_iff.mpr ht)
  obtain ⟨s'', m⟩ := (can ty).mpr fun i r hr => by rw [taken, ← all_perm _ h]; exact (can tx).mp ⟨_, k.done_⟩ i r hr
  refine ⟨s'', ⟨fun t ht => k.allowed t (h.mem_iff.mpr ht), fun p a c => ?_, m⟩, fun p a => ?_⟩
  · have := k.paid p a c
    simp only [due, paid, due_perm h, all_perm _ h] at this ⊢; exact this
  · have e1 := all_have k.done_ tx p a
    have e2 := all_have m ty p a
    simp only [gone, earned, all_perm _ h] at e1 e2; omega

/-! ## Over any course of deals by others -/
/-- Deals to which `p` said nothing, by whomever and with whatever things, on any days. -/
inductive Others (p : Place) : State → State → Prop
  | none (s) : Others p s s
  | step {s s1 s2 today said wants ts} : Others p s s1 → p ∉ said → Ok today s1 said wants ts s2 → Others p s s2
theorem moves_rows {s s' : State} {ts : List Take} (h : moves today s ts = some s') : ∀ (i : Nat) (r : Row), s[i]? = some r → ∃ r', s'[i]? = some r' ∧ Alike r r' ∧ r'.n ≤ r.n := by
  induction ts generalizing s with
  | nil => simp only [moves, Option.some.injEq] at h; subst h; exact fun i r hr => ⟨r, hr, rfl, Nat.le_refl _⟩
  | cons t ts ih =>
    simp only [moves] at h
    split at h
    · rename_i m
      intro i r hr
      obtain ⟨r1, h1, a1, l1, _⟩ := move_rows m i r hr
      obtain ⟨r2, h2, a2, l2⟩ := ih h i r1 h1
      exact ⟨r2, h2, by rw [Alike, a2, a1], Nat.le_trans l2 l1⟩
    · simp at h
/-- **What a thing has counted, lies there.** A free row of mine that others can't take stays as it is through all their deals, and they can only add to it. So a pool that counts
in its own steps never counts more than there is, and what somebody sends it beside them is a gift. -/
theorem counted_lies_there {p : Place} {s s' : State} (o : Others p s s') {i : Nat} {r : Row} (hr : s[i]? = some r) (mine : r.owner = p) (free : r.by_ = some p) : s'[i]? = some r := by
  induction o with
  | none => exact hr
  | step _ no k ih => exact untouched k ih (by rw [mine]; exact no) (Or.inr ⟨by rw [free]; simp, fun w hw e => no (by rw [free] at e; cases e; exact hw)⟩)
/-- **Nobody can change my conditions or move my day.** What is left of my row I can take back alone, whatever has happened. -/
theorem my_day_stays {p : Place} {s s' : State} (o : Others p s s') {i : Nat} {r : Row} (hr : s[i]? = some r) (mine : r.owner = p) :
    ∃ r', s'[i]? = some r' ∧ Alike r r' ∧ r'.n ≤ r.n ∧ ∀ today, r.bound = false ∨ r.until_ ≤ today →
      ∃ s'', Ok today s' [p] (fun _ _ _ => 0) [⟨p, i, r'.n, p, none⟩] s'' ∧ have_ s'' p r.what = have_ s' p r.what := by
  have : ∃ r', s'[i]? = some r' ∧ Alike r r' ∧ r'.n ≤ r.n := by
    induction o with
    | none => exact ⟨r, hr, rfl, Nat.le_refl _⟩
    | step _ _ k ih =>
      obtain ⟨r1, h1, a1, l1⟩ := ih
      obtain ⟨r2, h2, a2, l2⟩ := moves_rows k.done_ i r1 h1
      exact ⟨r2, h2, by rw [Alike, a2, a1], Nat.le_trans l2 l1⟩
  obtain ⟨r', h1, a1, l1⟩ := this
  refine ⟨r', h1, a1, l1, fun today f => ?_⟩
  have e1 : r'.owner = p := by rw [a1]; exact mine
  have e2 : r'.what = r.what := by rw [a1]
  have := always_leave (today := today) h1 (by rw [a1]; exact f)
  rwa [e1, e2] at this

/-! ## Six uses, checked by the kernel's own line

People and things: 1 Ada, 2 Ben, 3 Cem, 7 to 9 things. Assets: 0 ku, 1 apples, 2 a painting, 3 a watch. -/
/-- The check as a calculation. Only pairs that occur can be due anything. -/
def okB (today : Nat) (s : State) (said : List Place) (wants : List (Place × Asset × Option Cond × Nat)) (ts : List Take) : Option State :=
  let keys := (ts.filterMap fun t => (s[t.row]?).map fun r => (r.owner, r.pay, r.form)) ++ wants.map fun w => (w.1, w.2.1, w.2.2.1)
  let want p a c := ((wants.filter fun w => w.1 = p ∧ w.2.1 = a ∧ w.2.2.1 = c).map (·.2.2.2)).sum
  if (ts.all fun t => said.contains t.who && match s[t.row]? with | some r => may today r t | none => false) &&
     (keys.all fun q => due today s q.1 q.2.1 q.2.2 ts + want q.1 q.2.1 q.2.2 ≤ paid s q.1 q.2.1 q.2.2 ts)
  then moves today s ts else none
/-- What the calculation lets through is what the laws above speak of. -/
theorem okB_is_ok {today s said wants ts s'} (h : okB today s said wants ts = some s') : ∃ w, Ok today s said w ts s' := by
  unfold okB at h
  simp only at h
  split at h
  case isFalse => simp at h
  rename_i c
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at c
  obtain ⟨c1, c2⟩ := c
  refine ⟨fun p a c => ((wants.filter fun w => w.1 = p ∧ w.2.1 = a ∧ w.2.2.1 = c).map (·.2.2.2)).sum, ⟨fun t ht => ?_, fun p a c => ?_, h⟩⟩
  · have := c1 t ht
    rw [Bool.and_eq_true] at this
    refine ⟨by simpa using this.1, ?_⟩
    have h2 := this.2
    split at h2
    · rename_i r hr; exact ⟨r, hr, h2⟩
    · simp at h2
  · by_cases q : (p, a, c) ∈ (ts.filterMap fun t => (s[t.row]?).map fun r => (r.owner, r.pay, r.form)) ++ wants.map fun w => (w.1, w.2.1, w.2.2.1)
    · simpa using c2 _ q
    · rw [List.mem_append, not_or] at q
      have d : due today s p a c ts = 0 := no_due s 0 fun j r hr h1 h2 h3 t ht => by
        unfold used1; rw [ite_eq_right]; rintro ⟨e, _⟩
        rw [Nat.zero_add] at e; subst e
        exact q.1 (List.mem_filterMap.mpr ⟨t, ht, by simp [hr, h1, h2, h3]⟩)
      have w : (wants.filter fun w => w.1 = p ∧ w.2.1 = a ∧ w.2.2.1 = c) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx hh
        simp only [decide_eq_true_eq] at hh
        exact q.2 (List.mem_map.mpr ⟨x, hx, by rw [hh.1, hh.2.1, hh.2.2]⟩)
      rw [d, w]; exact Nat.zero_le _
def holds (o : Option State) (l : List (Place × Asset × Nat)) : Bool := match o with | some s => l.all fun x => have_ s x.1 x.2.1 = x.2.2 | none => false

/-- *Shelf.* Ada's ten apples, at least 5 each; thing 7 may act till day 30. Ben's 16 ku for this one deal: at least 3 apples for 16. -/
def shelf : State := [{ owner := 1, what := 1, n := 10, by_ := some 7, pay := 0, least := 5, per := 1, until_ := 30 },
  { owner := 2, what := 0, n := 16, by_ := some 7, pay := 1, least := 3, per := 16, until_ := 2 }]
theorem sale : holds (okB 1 shelf [2, 7] [] [⟨7, 0, 3, 2, none⟩, ⟨7, 1, 15, 1, none⟩, ⟨7, 1, 1, 9, none⟩]) [(1, 0, 15), (1, 1, 7), (2, 1, 3), (2, 0, 0), (9, 0, 1)] := by decide
/-- Whatever thing 7 answers instead: not for 14, not without Ben's three, and nothing of Ada's to itself. -/
theorem no_sale : okB 1 shelf [2, 7] [] [⟨7, 0, 3, 2, none⟩, ⟨7, 1, 14, 1, none⟩] = none ∧ okB 1 shelf [2, 7] [] [⟨7, 0, 2, 2, none⟩, ⟨7, 1, 15, 1, none⟩] = none ∧
  okB 1 shelf [2, 7] [] [⟨7, 0, 1, 7, none⟩] = none ∧ okB 30 shelf [2, 7] [] [⟨7, 0, 3, 2, none⟩, ⟨7, 1, 15, 1, none⟩] = none := by decide

/-- *Matcher.* Two standing offers that name nobody. Cem signs and keeps the one that is over. No program is asked. -/
def offers : State := [{ owner := 1, what := 1, n := 10, by_ := none, pay := 0, least := 5, per := 1, until_ := 30 },
  { owner := 2, what := 0, n := 60, by_ := none, pay := 1, least := 1, per := 6, until_ := 30 }]
theorem matched : holds (okB 1 offers [3] [] [⟨3, 0, 1, 2, none⟩, ⟨3, 1, 5, 1, none⟩, ⟨3, 1, 1, 3, none⟩]) [(1, 0, 5), (2, 1, 1), (3, 0, 1)] := by decide

/-- *Auction.* The painting from 10 up; bids that are bound until the day after. Ben bid 30 and pays Cem's 20. The losers' rows aren't touched. -/
def auction : State := [{ owner := 1, what := 2, n := 1, by_ := some 8, pay := 0, least := 10, per := 1, until_ := 6, bound := true },
  { owner := 2, what := 0, n := 30, by_ := some 8, pay := 2, least := 1, per := 30, until_ := 6, bound := true },
  { owner := 3, what := 0, n := 20, by_ := some 8, pay := 2, least := 1, per := 20, until_ := 6, bound := true }]
theorem sold : holds (okB 5 auction [8] [] [⟨8, 0, 1, 2, none⟩, ⟨8, 1, 20, 1, none⟩]) [(1, 0, 20), (2, 2, 1), (2, 0, 10), (3, 0, 20)] := by decide
/-- Before the day nobody runs off with a bid; from the day on Cem has it back, and may spend it at once. -/
theorem bids_bind : okB 5 auction [3] [] [⟨3, 2, 20, 3, none⟩] = none ∧ (okB 6 auction [3] [] [⟨3, 2, 20, 1, none⟩]).isSome := by decide
/-- **What the rows don't see: the painting may go to the lower bid.** Nobody loses by their own word, and still it's unfair. -/
theorem lower_bid_wins : (okB 5 auction [8] [] [⟨8, 0, 1, 3, none⟩, ⟨8, 2, 20, 1, none⟩]).isSome := by decide

/-- *Rental.* Ben's deposit of 500: thing 9 may give it to Ada or back, until day 60. *Ride:* the fare belongs to the driver already;
thing 9 can only give it back to Ben, until day 3. So silence pays the driver. -/
def deposit : State := [{ owner := 2, what := 0, n := 500, by_ := some 9, only := some 1, per := 1, until_ := 60, bound := true }]
theorem rental : holds (okB 40 deposit [9] [] [⟨9, 0, 80, 1, none⟩, ⟨9, 0, 420, 2, none⟩]) [(1, 0, 80), (2, 0, 420)] ∧ okB 40 deposit [9] [] [⟨9, 0, 1, 9, none⟩] = none ∧
  okB 40 deposit [2] [] [⟨2, 0, 500, 2, none⟩] = none ∧ (okB 60 deposit [2] [] [⟨2, 0, 500, 2, none⟩]).isSome := by decide
def ride : State := [{ owner := 1, what := 0, n := 20, by_ := some 9, only := some 2, per := 1, until_ := 3, bound := true }]
theorem fare : (okB 2 ride [9] [] [⟨9, 0, 20, 2, none⟩]).isSome ∧ okB 2 ride [1] [] [⟨1, 0, 20, 1, none⟩] = none ∧ (okB 3 ride [1] [] [⟨1, 0, 20, 1, none⟩]).isSome := by decide

/-- *A loan against a pledge is one row, and no program.* Ada lent Ben 100. His watch is hers, and until day 90 he alone may have it for 110. -/
def loan : State := [{ owner := 1, what := 3, n := 1, by_ := some 2, only := some 2, pay := 0, least := 110, per := 1, until_ := 90, bound := true }, plain 2 0 110]
theorem paid_back : holds (okB 80 loan [2] [] [⟨2, 0, 1, 2, none⟩, ⟨2, 1, 110, 1, none⟩]) [(2, 3, 1), (1, 0, 110)] ∧ okB 80 loan [2] [] [⟨2, 0, 1, 2, none⟩, ⟨2, 1, 100, 1, none⟩] = none ∧
  okB 80 loan [1] [] [⟨1, 0, 1, 1, none⟩] = none ∧ okB 90 loan [2] [] [⟨2, 0, 1, 2, none⟩, ⟨2, 1, 110, 1, none⟩] = none ∧ (okB 90 loan [1] [] [⟨1, 0, 1, 1, none⟩]).isSome := by decide

/-- *A subscription,* or an agent's purse: a row for each month. Two are never taken at once, and what wasn't taken goes back. -/
def subscription : State := [{ owner := 1, what := 0, n := 10, by_ := some 9, only := some 9, from_ := 0, per := 1, until_ := 30 },
  { owner := 1, what := 0, n := 10, by_ := some 9, only := some 9, from_ := 30, per := 1, until_ := 60 }]
theorem monthly : (okB 5 subscription [9] [] [⟨9, 0, 10, 9, none⟩]).isSome ∧ okB 5 subscription [9] [] [⟨9, 0, 10, 9, none⟩, ⟨9, 1, 10, 9, none⟩] = none ∧
  okB 35 subscription [9] [] [⟨9, 0, 10, 9, none⟩] = none ∧ (okB 35 subscription [9] [] [⟨9, 1, 10, 9, none⟩]).isSome := by decide

/-- **Two holes that the one line closes.** One payment doesn't serve for two rows of Ada's, and her own money doesn't pay her. -/
def two : State := [{ owner := 1, what := 1, n := 5, by_ := none, pay := 0, least := 2, per := 1, until_ := 9 }, { owner := 1, what := 1, n := 5, by_ := none, pay := 0, least := 2, per := 1, until_ := 9 },
  plain 3 0 20, { owner := 1, what := 0, n := 50, by_ := none, only := some 1, per := 1, until_ := 9 }]
theorem no_double : okB 1 two [3] [] [⟨3, 0, 5, 3, none⟩, ⟨3, 1, 5, 3, none⟩, ⟨3, 2, 10, 1, none⟩] = none ∧ (okB 1 two [3] [] [⟨3, 0, 5, 3, none⟩, ⟨3, 1, 5, 3, none⟩, ⟨3, 2, 20, 1, none⟩]).isSome ∧
  okB 1 two [3] [] [⟨3, 0, 5, 3, none⟩, ⟨3, 3, 10, 1, none⟩] = none := by decide

/-- **What an agent found** when a price was a mere ratio: Ben put in 20 for at least 3 apples, and got 1 for 6. A begun piece costs the whole price, so that's refused now.
Who wants a rate writes `per` 1. -/
def rate : State := [{ owner := 1, what := 1, n := 10, by_ := some 7, pay := 0, least := 5, per := 1, until_ := 30 },
  { owner := 2, what := 0, n := 20, by_ := some 7, pay := 1, least := 3, per := 20, until_ := 2 }]
theorem no_mere_ratio : okB 1 rate [2, 7] [] [⟨7, 0, 1, 2, none⟩, ⟨7, 1, 6, 1, none⟩] = none ∧ (okB 1 rate [2, 7] [] [⟨7, 0, 3, 2, none⟩, ⟨7, 1, 15, 1, none⟩]).isSome := by decide
/-- **A strategy buys while the seller sleeps.** 8 is its mandate, a pool with ku of its own; it answers for itself, so no condition of anybody else has to be attached. A stranger gets
nothing out of it. -/
def trade : State := [plain 8 0 500, { owner := 2, what := 5, n := 40, by_ := none, pay := 0, least := 10, per := 1, until_ := 30 }]
theorem seller_sleeps : holds (okB 10 trade [8] [] [⟨8, 0, 50, 2, none⟩, ⟨8, 1, 5, 8, none⟩]) [(8, 0, 450), (8, 5, 5), (2, 0, 50), (2, 5, 35)] ∧
  okB 10 trade [9] [] [⟨9, 0, 50, 9, none⟩] = none := by decide
/-- And: nobody who isn't named takes down an open offer. The kernel of that trial let them. -/
theorem offers_stand : okB 1 offers [3] [] [⟨3, 0, 10, 1, none⟩] = none ∧ (okB 1 offers [1] [] [⟨1, 0, 10, 1, none⟩]).isSome := by decide

/-! ## Laying a row with conditions -/
/-- **Only the owner attaches conditions.** What anybody else takes, arrives free, also when it goes back. -/
theorem only_owner_binds {today s said wants ts s'} (k : Ok today s said wants ts s') : ∀ t ∈ ts, ∀ r, s[t.row]? = some r → t.who ≠ r.owner → t.as_ = none := by
  intro t ht r hr ne
  obtain ⟨_, q, hq, m⟩ := k.allowed t ht
  rw [hr] at hq; cases hq
  simp only [may, own, ne, decide_false, Bool.false_and, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at m
  exact m.1.1.1.1
/-- *The loan is made.* Ben signs his watch over, with the condition that he may have it back; Ada signs the 100. Both stand in the entry. -/
def before : State := [plain 1 0 100, plain 2 3 1]
def back : Row := { owner := 1, what := 3, n := 1, by_ := some 2, only := some 2, pay := 0, least := 110, until_ := 90, bound := true }
theorem lent : (okB 1 before [1, 2] [] [⟨1, 0, 100, 2, none⟩, ⟨2, 1, 1, 1, some back⟩]).bind (·[3]?) = some { back with per := 1 } := by decide
/-- *False money.* Cem pays Ada's shelf with 5 that he may take back for nothing. It doesn't count as paid. -/
def trick : State := [{ owner := 1, what := 1, n := 1, by_ := none, pay := 0, least := 5, per := 1, until_ := 30 }, plain 3 0 5]
def mineAgain : Row := { owner := 1, what := 0, n := 5, by_ := some 3, until_ := 999, bound := true }
theorem false_money : okB 1 trick [3] [] [⟨3, 0, 1, 3, none⟩, ⟨3, 1, 5, 1, some mineAgain⟩] = none ∧ (okB 1 trick [3] [] [⟨3, 0, 1, 3, none⟩, ⟨3, 1, 5, 1, none⟩]).isSome := by decide
/-- *Round about "only to".* Thing 9 may give Ben's deposit to Ada alone. It can't give it to her so that thing 9 may take it on, nor tie it up on its way back to Ben. -/
def tied (p : Place) : Row := { owner := p, what := 0, n := 500, by_ := some 9, until_ := 999, bound := true }
theorem no_way_round : okB 40 deposit [9] [] [⟨9, 0, 500, 1, some (tied 1)⟩] = none ∧ okB 40 deposit [9] [] [⟨9, 0, 500, 2, some (tied 2)⟩] = none := by decide

/-! ## The uses from their first day to their last, with laying

Everybody starts with rows that are simply theirs. A life: day, who said something, what they want, the takes. -/
def live : State → List (Nat × List Place × List (Place × Asset × Option Cond × Nat) × List Take) → Option State
  | s, [] => some s
  | s, (day, said, wants, ts) :: l => (okB day s said wants ts).bind fun s' => live s' l
/-- **Loan.** The watch comes to Ada in the form that she wrote into her want: Ben may have it back for 110 until day 90. Two signatures, no program. -/
def terms : Cond := { by_ := some 2, only := some 2, pay := 0, least := 110, until_ := 90, bound := true }
def lend (c : Row) : Nat × List Place × List (Place × Asset × Option Cond × Nat) × List Take :=
  (0, [1, 2], [(1, 3, some terms, 1), (2, 0, none, 100)], [⟨1, 0, 100, 2, none⟩, ⟨2, 1, 1, 1, some c⟩])
def start : State := [plain 1 0 100, plain 2 3 1, plain 2 0 10]
theorem loan_paid : holds (live start [lend back, (80, [2], [], [⟨2, 4, 1, 2, none⟩, ⟨2, 3, 100, 1, none⟩, ⟨2, 2, 10, 1, none⟩])]) [(1, 0, 110), (2, 3, 1), (2, 0, 0)] := by decide
theorem loan_not_paid : live start [lend back, (89, [1], [], [⟨1, 4, 1, 1, none⟩])] = none ∧
  live start [lend back, (90, [2], [], [⟨2, 4, 1, 2, none⟩, ⟨2, 3, 100, 1, none⟩, ⟨2, 2, 10, 1, none⟩])] = none ∧
  holds (live start [lend back, (90, [1], [], [⟨1, 4, 1, 1, none⟩])]) [(1, 3, 1), (2, 0, 110)] := by decide
/-- Ben can't slip in other terms: for 1, or for 110 "for each 0". -/
theorem no_other_terms : live start [lend { back with least := 1 }] = none ∧ live start [lend { back with per := 2 }] = none ∧ live start [lend { back with by_ := none }] = none := by decide
/-- **A loan as a standing offer,** which "only what arrives free counts" couldn't say: Ada lays her 100 for whoever brings a watch *in this form*.
Whoever comes signs alone, and Ada is asleep. Here the terms name nobody: whoever pays 110 gets the watch. `pledger_only` closes that. -/
def anyone : Cond := { by_ := none, pay := 0, least := 110, until_ := 90, bound := true }
def offer : Row := { owner := 1, what := 0, n := 100, by_ := none, pay := 3, least := 1, per := 100, until_ := 50, form := some anyone }
def pledged (c : Cond) : Row := { c with owner := 1, what := 3, n := 1 }
theorem standing_loan : (live start [(0, [1], [], [⟨1, 0, 100, 1, some offer⟩]), (5, [2], [], [⟨2, 3, 100, 2, none⟩, ⟨2, 1, 1, 1, some (pledged anyone)⟩])]).isSome ∧
  live start [(0, [1], [], [⟨1, 0, 100, 1, some offer⟩]), (5, [2], [], [⟨2, 3, 100, 2, none⟩, ⟨2, 1, 1, 1, some (pledged { anyone with least := 1 })⟩])] = none ∧
  live start [(0, [1], [], [⟨1, 0, 100, 1, some offer⟩]), (5, [2], [], [⟨2, 3, 100, 2, none⟩])] = none := by decide
/-- **The same offer, and the watch may go back only to whoever pledged it.** The terms say "whoever lays this", since Ada doesn't know who will come.
The row names Ben from then on, so Cem (3) can't buy it for the 110. -/
def pledger : Cond := { by_ := some layer, only := some layer, pay := 0, least := 110, until_ := 90, bound := true }
theorem pledger_only :
    let s := [plain 1 0 100, plain 2 3 1, plain 3 0 110, plain 2 0 10]
    let l := [(0, [1], [], [⟨1, 0, 100, 1, some { offer with form := some pledger }⟩]), (5, [2], [], [⟨2, 4, 100, 2, none⟩, ⟨2, 1, 1, 1, some (pledged pledger)⟩])]
    ((live s l).bind (·[6]?)).map (fun r => (r.owner, r.by_, r.only)) = some (1, some 2, some 2) ∧
    live s (l ++ [(6, [3], [], [⟨3, 6, 1, 3, none⟩, ⟨3, 2, 110, 1, none⟩])]) = none ∧
    live s (l ++ [(6, [2], [], [⟨2, 6, 1, 2, none⟩, ⟨2, 5, 100, 1, none⟩, ⟨2, 3, 10, 1, none⟩])]) ≠ none ∧
    -- nor may the terms name somebody else as the one who laid it
    live s [(0, [1], [], [⟨1, 0, 100, 1, some { offer with form := some pledger }⟩]), (5, [2], [], [⟨2, 4, 100, 2, none⟩, ⟨2, 1, 1, 1, some (pledged { pledger with by_ := some 3 })⟩])] = none := by decide
/-- **And 90 days from whenever somebody comes.** The same offer, taken on day 5 or on day 40 while Ada sleeps: open until day 95, or 130.
Ada compares what was written, "90 days", and not the day. So Ben can't write a day of his own, not even the same one. -/
def ninety : Cond := { by_ := some layer, only := some layer, pay := 0, least := 110, until_ := 0, days := 90, bound := true }
def town : State := [plain 1 0 100, plain 2 3 1, plain 3 0 110, plain 2 0 10]
def comes (day : Nat) (c : Cond) : List (Nat × List Place × List (Place × Asset × Option Cond × Nat) × List Take) :=
  [(0, [1], [], [⟨1, 0, 100, 1, some { offer with form := some ninety }⟩]), (day, [2], [], [⟨2, 4, 100, 2, none⟩, ⟨2, 1, 1, 1, some (pledged c)⟩])]
def back_on (day : Nat) : Nat × List Place × List (Place × Asset × Option Cond × Nat) × List Take :=
  (day, [2], [], [⟨2, 6, 1, 2, none⟩, ⟨2, 5, 100, 1, none⟩, ⟨2, 3, 10, 1, none⟩])
theorem asleep :
    ((live town (comes 5 ninety)).bind (·[6]?)).map (fun r => (r.owner, r.by_, r.until_, r.days)) = some (1, some 2, 95, 0) ∧
    holds (live town (comes 40 ninety ++ [back_on 129])) [(1, 0, 110), (2, 3, 1), (3, 0, 110)] ∧
    live town (comes 40 ninety ++ [back_on 130]) = none ∧
    holds (live town (comes 40 ninety ++ [(130, [1], [], [⟨1, 6, 1, 1, none⟩])])) [(1, 3, 1)] ∧ live town (comes 40 ninety ++ [(129, [1], [], [⟨1, 6, 1, 1, none⟩])]) = none ∧
    live town (comes 5 { ninety with days := 91 }) = none ∧ live town (comes 5 { ninety with days := 0, until_ := 95 }) = none := by decide
/-- **Ride.** Ben alone signs: the fare is Cem's at once, and only thing 9 can send it back, only to Ben, before day 3. -/
def fareRow : Row := { owner := 3, what := 0, n := 10, by_ := some 9, only := some 2, per := 1, until_ := 3, bound := true }
def booked : Nat × List Place × List (Place × Asset × Option Cond × Nat) × List Take := (0, [2], [], [⟨2, 2, 10, 3, some fareRow⟩])
theorem ride_done : holds (live start [booked, (3, [3], [], [⟨3, 3, 10, 3, none⟩])]) [(3, 0, 10), (2, 0, 0)] ∧ live start [booked, (2, [3], [], [⟨3, 3, 10, 3, none⟩])] = none ∧
  live start [booked, (2, [2], [], [⟨2, 3, 10, 2, none⟩])] = none := by decide
theorem ride_missed : holds (live start [booked, (2, [9], [], [⟨9, 3, 10, 2, none⟩])]) [(2, 0, 10), (3, 0, 0)] ∧ live start [booked, (2, [9], [], [⟨9, 3, 10, 9, none⟩])] = none := by decide
/-- **Rental.** Ben alone lays his own deposit: only to Ada, bound till day 60. -/
def depositRow : Row := { owner := 2, what := 0, n := 10, by_ := some 9, only := some 1, per := 1, until_ := 60, bound := true }
def moved_in : Nat × List Place × List (Place × Asset × Option Cond × Nat) × List Take := (0, [2], [], [⟨2, 2, 10, 2, some depositRow⟩])
theorem rental_life : holds (live start [moved_in, (40, [9], [], [⟨9, 3, 3, 1, none⟩, ⟨9, 3, 7, 2, none⟩])]) [(1, 0, 103), (2, 0, 7)] ∧
  live start [moved_in, (59, [2], [], [⟨2, 3, 10, 2, none⟩])] = none ∧ holds (live start [moved_in, (60, [2], [], [⟨2, 3, 10, 2, none⟩])]) [(2, 0, 10)] := by decide
/-- **Shelf and auction** are laid by one signature each, and a new price is laid over the old by the owner alone. -/
def apple (price : Nat) : Row := { owner := 1, what := 1, n := 1, by_ := some 7, pay := 0, least := price, per := 1, until_ := 30 }
theorem new_price : holds (live [plain 1 1 1, plain 2 0 6] [(0, [1], [], [⟨1, 0, 1, 1, some (apple 5)⟩]), (1, [1], [], [⟨1, 2, 1, 1, some (apple 6)⟩]),
    (2, [2, 7], [], [⟨7, 3, 1, 2, none⟩, ⟨2, 1, 6, 1, none⟩])]) [(1, 0, 6), (2, 1, 1)] ∧
  live [plain 1 1 1, plain 2 0 6] [(0, [1], [], [⟨1, 0, 1, 1, some (apple 5)⟩]), (1, [7], [], [⟨7, 2, 1, 1, some (apple 1)⟩])] = none := by decide

/-! ## A standing order: what the kernel does with such a row

It stands in the owner's topic, and is a row and not a program: a program there would speak with the owner's voice, and whoever could change it would
have everything. Anybody may set it off, and it lays what the owner wrote down: once in each period, never two, and nothing is saved up. -/
structure Order where
  row : Cond
  to : Place
  n : Nat
  every : Nat
  from_ : Nat
  until_ : Nat
  /-- The first day of the next period in which nothing was laid yet. -/
  next : Nat
/-- What happens when somebody sets it off on a day: lay now, or no. If there isn't enough, the kernel refuses the whole entry, and `next` stays. -/
def ring (o : Order) (day : Nat) : Option Order :=
  if o.from_ ≤ day ∧ day < o.until_ ∧ o.next ≤ day ∧ 0 < o.every then some { o with next := o.from_ + ((day - o.from_) / o.every + 1) * o.every } else none
theorem ring_next {o o' : Order} {day} (h : ring o day = some o') : o.next ≤ day ∧ day < o'.next ∧ o'.from_ = o.from_ ∧ o'.every = o.every ∧ o'.n = o.n ∧
    o.from_ ≤ day ∧ 0 < o.every ∧ o'.next = o.from_ + ((day - o.from_) / o.every + 1) * o.every := by
  unfold ring at h
  split at h
  · rename_i c
    simp only [Option.some.injEq] at h; subst h
    refine ⟨c.2.2.1, ?_, rfl, rfl, rfl, c.1, c.2.2.2, rfl⟩
    have := Nat.lt_div_mul_add (a := day - o.from_) c.2.2.2
    simp only [Nat.add_mul, Nat.one_mul]; omega
  · simp at h
/-- However often and by whomever it is rung. `days`: when it laid something. -/
inductive Rung : Order → List Nat → Order → Prop
  | none (o) : Rung o [] o
  | step {o ds o1 day o2} : Rung o ds o1 → ring o1 day = some o2 → Rung o (day :: ds) o2
theorem rung_keeps {o ds o'} (h : Rung o ds o') : o'.from_ = o.from_ ∧ o'.every = o.every ∧ o'.n = o.n ∧ ∀ d ∈ ds, d < o'.next := by
  induction h with
  | none => simp
  | step _ r ih =>
    obtain ⟨h1, h2, h3, h4, h5, _⟩ := ring_next r
    refine ⟨h3.trans ih.1, h4.trans ih.2.1, h5.trans ih.2.2.1, fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with e | e
    · subst e; exact h2
    · have := ih.2.2.2 d e; omega
/-- **Never twice in one period,** whoever rings and however often. -/
theorem once_each {o ds o'} (h : Rung o ds o') : (ds.map fun d => (d - o.from_) / o.every).Nodup := by
  induction h with
  | none => simp
  | @step ds1 o1 now o2 h r ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun m => ?_, ih⟩
    obtain ⟨d, hd, e⟩ := List.mem_map.mp m
    -- what was laid earlier ended before `next`, which starts a period
    cases h with
    | none => simp at hd
    | @step ds0 o0 before _ h' r' =>
      have k := rung_keeps (.step h' r')
      obtain ⟨n1, _, _, _, _, _⟩ := ring_next r
      obtain ⟨_, _, f3, f4, _, f6, f7, f8⟩ := ring_next r'
      have k' := rung_keeps h'
      have dn := k.2.2.2 d hd
      rw [k'.1, k'.2.1] at f8
      rw [k'.1] at f6
      rw [k'.2.1] at f7
      rw [f8] at dn n1
      have q1 : 0 < (before - o.from_) / o.every + 1 := Nat.succ_pos _
      generalize (before - o.from_) / o.every + 1 = q at dn n1 q1
      have a1 : (d - o.from_) / o.every < q := (Nat.div_lt_iff_lt_mul f7).mpr (by
        have : 0 < q * o.every := Nat.mul_pos q1 f7
        omega)
      have a2 : q ≤ (now - o.from_) / o.every := (Nat.le_div_iff_mul_le f7).mpr (by omega)
      omega

/-- **Subscription.** Ada pays thing 9 up to 10 in each 30 days, from day 0 to 90. What was laid for a month is open only in that month. -/
def month : Order := { row := { by_ := some 9, only := some 9, until_ := 0 }, to := 1, n := 10, every := 30, from_ := 0, until_ := 90, next := 0 }
def laidOn (o : Order) (day : Nat) : Option Row := (ring o day).map fun o' => { o.row with owner := o.to, what := 0, n := o.n, until_ := o'.next }
theorem rings : (ring month 3).isSome ∧ ((ring month 3).bind (ring · 20)).isNone ∧ ((ring month 3).bind (ring · 31)).isSome ∧ (ring month 90).isNone := by decide
/-- The rest stays Ada's own free money the whole time, and what the thing didn't fetch in its month is hers alone again. -/
theorem subscription_life :
    let first := (3, [1], [], [⟨1, 0, 10, 1, laidOn month 3⟩]); let fetch day row n := (day, [9], [], [⟨9, row, n, 9, none⟩])
    holds (live [plain 1 0 25] [first, fetch 5 1 10]) [(1, 0, 15), (9, 0, 10)] ∧ live [plain 1 0 25] [first, fetch 5 1 11] = none ∧
    live [plain 1 0 25] [first, fetch 31 1 10] = none ∧ live [plain 1 0 25] [first, fetch 5 0 10] = none ∧
    live [plain 1 0 9] [first] = none ∧ holds (live [plain 1 0 25] [first, (4, [1], [], [⟨1, 0, 15, 2, none⟩])]) [(2, 0, 15), (1, 0, 10)] := by decide

/-! ## Leaving and being taken -/
/-- **A bound row is never open to both on the same day.** So nobody has to agree on an order between leaving and being taken. -/
theorem never_both {today : Nat} {r : Row} (b : r.bound = true) {who : Place} {t : Take} (f : own today r who = true) (o : t.who ≠ r.owner) : may today r t = false := by
  simp only [own, b, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at f
  have : ¬ today < r.until_ := by omega
  simp [may, own, o, this]

/-! ## Where it ends: a pool

A pool is an owner like any other, so it may give away what is its own. Rows say who has a *share* (asset 5, made by pool 7).
They don't say what a share is worth. That is a law about the pool's program, and it needs a proof. -/
def pool : State := [plain 7 0 1000, plain 1 5 60, plain 2 5 40]
/-- The kernel lets a pool of 1000 go to Cem, while Ada and Ben still have all their shares. -/
theorem a_pool_can_rob : holds (okB 1 pool [7] [] [⟨7, 0, 1000, 3, none⟩]) [(3, 0, 1000), (1, 5, 60), (2, 5, 40), (7, 0, 0)] := by decide
/-- *Together or not at all* can't be said by a row either: Ada pledges 10 if 100 come together, and thing 7 takes hers alone. -/
def pledge : State := [{ owner := 1, what := 0, n := 10, by_ := some 7, only := some 3, per := 1, until_ := 9, bound := true }]
theorem taken_alone : (okB 1 pledge [7] [] [⟨7, 0, 10, 3, none⟩]).isSome := by decide
/-- *What the signer leaves open is open to the thing:* Ben offers up to 30 for an apple that costs 5, and thing 7 keeps 25. -/
def generous : State := [{ owner := 1, what := 1, n := 10, by_ := some 7, pay := 0, least := 5, per := 1, until_ := 30 },
  { owner := 2, what := 0, n := 30, by_ := some 7, pay := 1, least := 1, per := 30, until_ := 2 }]
theorem keeps_the_rest : holds (okB 1 generous [2, 7] [] [⟨7, 0, 1, 2, none⟩, ⟨7, 1, 5, 1, none⟩, ⟨7, 1, 25, 7, none⟩]) [(7, 0, 25), (1, 0, 5), (2, 1, 1)] := by decide
end Rows

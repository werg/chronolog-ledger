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
/-- Periodic draw limit attached to a laid row (standing order / agent purse). -/
structure Standing where
  periodMs : Nat
  perPeriod : Nat
  nextMs : Nat
deriving DecidableEq, Repr
/-- Once somebody has drawn at `nowMs`: next at the start of the period after the one it is in. What wasn't drawn before doesn't add up. -/
def Standing.after (st : Standing) (nowMs : Nat) : Standing :=
  { st with nextMs := min (st.nextMs + st.periodMs * ((nowMs - st.nextMs) / st.periodMs + 1)) (2^64 - 1) }
structure Row extends Cond where
  owner : Place
  what : Asset
  n : Nat
  /-- In which form the owner takes what they are paid: free, or under just this condition. A pledge arrives with "the borrower may have it back". -/
  form : Option Cond := none
  /-- Optional standing-order periodic draw limit for non-owners. -/
  standing : Option Standing := none
  /-- Marker set on a take's `as_` when the take splits into multiple lanes; always `false` on stored rows. -/
  split : Bool := false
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
  /-- Whether it is theirs already, by the word of who gives it: then it pays for nothing that is asked for them. -/
  owed : Bool := false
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
  | some c => { filled today src.owner t.n c.toCond with owner := t.to, what := src.what, n := t.n, form := c.form, standing := c.standing, split := false }
@[simp] theorem laid_owner (today t src) : (laid today t src).owner = t.to := by unfold laid; split <;> rfl
@[simp] theorem laid_what (today t src) : (laid today t src).what = src.what := by unfold laid; split <;> rfl
@[simp] theorem laid_n (today t src) : (laid today t src).n = t.n := by unfold laid; split <;> rfl
abbrev State := List Row

/-- The owner lets go of their own: whenever they like, or once the day has come. No condition holds them. -/
def own (today : Nat) (r : Row) (who : Place) : Bool := who = r.owner && (!r.bound || r.until_ ≤ today)
/-- What arrives free has the form `none`. What arrives under a condition that itself takes back something unfree, splits into lanes, or carries a standing limit has no form that anybody could write. -/
def formOf : Option Row → Option (Option Cond)
  | none => some none
  | some c => if c.form = none ∧ c.standing = none ∧ c.split = false then some (some c.toCond) else none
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
/-- Whether what a take brings is the receiver's already: by the word of who gives it, or because the terms under which it lay give it to them for nothing and
somebody else only carries it there. -/
def theirs (r : Row) (t : Take) : Bool := t.owed || (decide (t.who ≠ r.owner) && decide (r.least = 0) && (decide (r.by_ = none) || decide (r.only = some t.to)))
/-- What one take pays `p` in the form `c`. Else somebody could pay with what they take back, or with what was theirs already. -/
def pay1 (s : State) (p : Place) (a : Asset) (c : Option Cond) (t : Take) : Nat :=
  match s[t.row]? with | some r => if t.to = p ∧ r.owner ≠ p ∧ r.what = a ∧ formOf t.as_ = some c ∧ theirs r t = false then t.n else 0 | none => 0
/-- What one take brings `p` that was theirs already. -/
def owed1 (s : State) (p : Place) (a : Asset) (t : Take) : Nat :=
  match s[t.row]? with | some r => if t.to = p ∧ r.owner ≠ p ∧ r.what = a ∧ theirs r t = true then t.n else 0 | none => 0
/-- What one take brings `p` from others, and what it takes from them to others. -/
def in1 (s : State) (p : Place) (a : Asset) (t : Take) : Nat :=
  match s[t.row]? with | some r => if t.to = p ∧ r.owner ≠ p ∧ r.what = a then t.n else 0 | none => 0
def out1 (s : State) (p : Place) (a : Asset) (t : Take) : Nat :=
  match s[t.row]? with | some r => if t.to ≠ p ∧ r.owner = p ∧ r.what = a then t.n else 0 | none => 0
def earned (s p a ts) := all (in1 s p a) ts
def paid (s p a c ts) := all (pay1 s p a c) ts
def gone (s p a ts) := all (out1 s p a) ts
def owedTo (s p a ts) := all (owed1 s p a) ts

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

/-- One payment serves for one form only, and what was theirs already for none. -/
theorem paid_le (s p a) (cs : List (Option Cond)) (nd : cs.Nodup) : ∀ ts, (cs.map fun c => paid s p a c ts).sum + owedTo s p a ts ≤ earned s p a ts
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
    -- What one take pays in all forms, and what of it was theirs already, is at most what it brings
    have one : ∀ l : List (Option Cond), l.Nodup → (l.map fun c => pay1 s p a c t).sum + owed1 s p a t ≤ in1 s p a t := by
      cases hr : s[t.row]? with
      | none =>
        intro l _
        rw [zeros_ l fun d _ => by simp [pay1, hr]]
        simp [owed1, hr]
      | some r =>
        by_cases mine : theirs r t = true
        · intro l _
          rw [zeros_ l fun d _ => by simp [pay1, hr, mine]]
          simp only [owed1, in1, hr, mine, and_true, Nat.zero_add]
          exact Nat.le_refl _
        · have z : owed1 s p a t = 0 := by simp [owed1, hr, mine]
          have le1 : ∀ c, pay1 s p a c t ≤ in1 s p a t := by
            intro c; simp only [pay1, in1, hr]; split <;> split <;> simp_all
          intro l nd; rw [z, Nat.add_zero]; induction l with
          | nil => exact Nat.zero_le _
          | cons c l ih =>
            rw [List.nodup_cons] at nd
            simp only [List.map_cons, List.sum_cons]
            by_cases f : formOf t.as_ = some c
            · rw [zeros_ l fun d hd => ?_]; · exact le1 c
              have : formOf t.as_ ≠ some d := by rw [f]; intro e; cases e; exact nd.1 hd
              simp only [pay1, hr]
              rw [ite_eq_right]; rintro ⟨_, _, _, h, _⟩; exact this h
            · have : pay1 s p a c t = 0 := by
                simp only [pay1, hr]
                rw [ite_eq_right]; rintro ⟨_, _, _, h, _⟩; exact f h
              rw [this]; have := ih nd.2; omega
    have := one cs nd
    rw [split_]
    simp only [owedTo, earned, all, List.map_cons, List.sum_cons] at ih ⊢; omega

/-- **Everybody is paid:** for all that leaves me I get at least what my own rows say and what was wanted for me, all of it together, from others, and on top of that
all that was mine already. So a payout of mine can't be counted as the price of something else. `cs`: any forms, each once. -/
theorem everybody_is_paid {today s said wants ts s'} (k : Ok today s said wants ts s') (p a) (cs : List (Option Cond)) (nd : cs.Nodup) :
    have_ s p a + (cs.map fun c => due today s p a c ts + wants p a c).sum + owedTo s p a ts ≤ have_ s' p a + gone s p a ts := by
  have e := all_have k.done_ (fun t ht => by obtain ⟨_, r, hr, _⟩ := k.allowed t ht; simp [hr]) p a
  have l := paid_le s p a cs nd ts
  have : ∀ l : List (Option Cond), (l.map fun c => due today s p a c ts + wants p a c).sum ≤ (l.map fun c => paid s p a c ts).sum := by
    intro l; induction l with
    | nil => exact Nat.le_refl _
    | cons c l ih => simp only [List.map_cons, List.sum_cons]; have := k.paid p a c; omega
  have := this cs
  omega

/-- **Whatever things answer and whoever signs: for all that leaves me I get at least what my own rows say, all of it together, from others.** -/
theorem nobody_loses {today s said wants ts s'} (k : Ok today s said wants ts s') (p a) (cs : List (Option Cond)) (nd : cs.Nodup) :
    have_ s p a + (cs.map fun c => due today s p a c ts + wants p a c).sum ≤ have_ s' p a + gone s p a ts :=
  Nat.le_trans (Nat.le_add_right _ _) (everybody_is_paid k p a cs nd)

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
    ∃ s', Ok today s [r.owner] (fun _ _ _ => 0) [⟨r.owner, i, r.n, r.owner, none, false⟩] s' ∧ have_ s' r.owner r.what = have_ s r.owner r.what := by
  have m : ∃ s', moves today s [⟨r.owner, i, r.n, r.owner, none, false⟩] = some s' := by simp [moves, move, hr]
  obtain ⟨s', m⟩ := m
  have z : ∀ (p a : Nat) (c : Option Cond), gone s p a [⟨r.owner, i, r.n, r.owner, none, false⟩] = 0 ∧ earned s p a [⟨r.owner, i, r.n, r.owner, none, false⟩] = 0 ∧ due today s p a c [⟨r.owner, i, r.n, r.owner, none, false⟩] = 0 := by
    intro p a c
    have d : due today s p a c [⟨r.owner, i, r.n, r.owner, none, false⟩] = 0 := no_due s 0 fun j q hq _ _ _ t ht => by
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

/-! ## More money never stops a deal -/
/-- The same rows with at least as much in each. -/
def Grown (s t : State) : Prop := s.length = t.length ∧ ∀ x ∈ s.zip t, Alike x.1 x.2 ∧ x.1.n ≤ x.2.n
instance (r r' : Row) : Decidable (Alike r r') := inferInstanceAs (Decidable (_ = _))
instance (s t : State) : Decidable (Grown s t) := by unfold Grown; infer_instance
theorem Grown.at {s t : State} (g : Grown s t) (i : Nat) (r : Row) (hr : s[i]? = some r) : ∃ q, t[i]? = some q ∧ Alike r q ∧ r.n ≤ q.n := by
  have ht : i < t.length := g.1 ▸ (List.getElem?_eq_some_iff.mp hr).1
  exact ⟨t[i], List.getElem?_eq_getElem ht, g.2 (r, t[i]) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hr, List.getElem?_eq_getElem ht⟩))⟩
theorem grown_there {s t : State} (g : Grown s t) {i : Nat} (h : (s[i]?).isSome) : (t[i]?).isSome := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨q, hq, _⟩ := g.at i r hr; simp [hq]
/-- **Whatever goes through still does after somebody has paid in more,** with the same words, and everybody then has just so much more. So a payment to somebody
needs no order with what they do. -/
theorem more_never_stops {today s t said wants ts s'} (g : Grown s t) (k : Ok today s said wants ts s') :
    ∃ t', Ok today t said wants ts t' ∧ ∀ p a, have_ t' p a + have_ s p a = have_ s' p a + have_ t p a := by
  have tx : ∀ u ∈ ts, (s[u.row]?).isSome := fun u hu => by obtain ⟨_, r, hr, _⟩ := k.allowed u hu; simp [hr]
  have ty : ∀ u ∈ ts, (t[u.row]?).isSome := fun u hu => grown_there g (tx u hu)
  have same : ∀ u ∈ ts, ∀ r, s[u.row]? = some r → ∃ r', t[u.row]? = some r' ∧ Alike r r' := fun u _ r hr => by
    obtain ⟨q, hq, al, _⟩ := g.at _ r hr; exact ⟨q, hq, al⟩
  have earns : ∀ p a, earned t p a ts = earned s p a ts := fun p a => congrArg List.sum (List.map_congr_left fun u hu => in_alike p a s t u (same u hu) (tx u hu))
  have goes : ∀ p a, gone t p a ts = gone s p a ts := fun p a => congrArg List.sum (List.map_congr_left fun u hu => out_alike p a s t u (same u hu) (tx u hu))
  have pays : ∀ p a c, paid t p a c ts = paid s p a c ts := fun p a c => congrArg List.sum (List.map_congr_left fun u hu => by
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (tx u hu)
    obtain ⟨q, hq, al⟩ := same u hu r hr
    have e : q = { r with n := q.n } := al
    simp only [pay1, hr, hq]; rw [e]; rfl)
  have dues : ∀ p a c, due today t p a c ts = due today s p a c ts := by
    intro p a c
    have : ∀ (rs qs : State) (i : Nat), rs.length = qs.length → (∀ (j : Nat) (r : Row), rs[j]? = some r → ∃ q, qs[j]? = some q ∧ Alike r q) →
        dueFrom today ts p a c i qs = dueFrom today ts p a c i rs := by
      intro rs
      induction rs with
      | nil => intro qs i l _; rw [List.length_eq_zero_iff.mp l.symm]
      | cons r rs ih =>
        intro qs i l h
        cases qs with
        | nil => simp at l
        | cons q qs =>
          obtain ⟨q', h0, al⟩ := h 0 r (by simp)
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; subst h0
          have e : q = { r with n := q.n } := al
          have row : dueRow today ts p a c i q = dueRow today ts p a c i r := by rw [e]; rfl
          rw [dueFrom, dueFrom, row, ih qs (i + 1) (by simpa using l) (fun j x hx => by simpa using h (j + 1) x (by simpa using hx))]
    exact this s t 0 g.1 fun j r hr => by obtain ⟨q, hq, al, _⟩ := g.at j r hr; exact ⟨q, hq, al⟩
  obtain ⟨t', m⟩ := (can ty).mpr fun i q hq => by
    have hs : ∃ r, s[i]? = some r := by
      have : i < s.length := g.1 ▸ (List.getElem?_eq_some_iff.mp hq).1
      exact ⟨s[i], List.getElem?_eq_getElem this⟩
    obtain ⟨r, hr⟩ := hs
    obtain ⟨q', hq', _, le⟩ := g.at i r hr
    rw [hq] at hq'; cases hq'
    exact Nat.le_trans ((can tx).mp ⟨_, k.done_⟩ i r hr) le
  refine ⟨t', ⟨fun u hu => ?_, fun p a c => by rw [dues, pays]; exact k.paid p a c, m⟩, fun p a => ?_⟩
  · obtain ⟨who, r, hr, may_⟩ := k.allowed u hu
    obtain ⟨q, hq, al, _⟩ := g.at _ r hr
    have e : q = { r with n := q.n } := al
    exact ⟨who, q, hq, by rw [e]; exact may_⟩
  · have e1 := all_have k.done_ tx p a
    have e2 := all_have m ty p a
    rw [earns, goes] at e2; omega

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
      ∃ s'', Ok today s' [p] (fun _ _ _ => 0) [⟨p, i, r'.n, p, none, false⟩] s'' ∧ have_ s'' p r.what = have_ s' p r.what := by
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

/-! ## The kernel's own line, as a calculation -/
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

/-! ## Laying a row with conditions -/
/-- **Only the owner attaches conditions.** What anybody else takes, arrives free, also when it goes back. -/
theorem only_owner_binds {today s said wants ts s'} (k : Ok today s said wants ts s') : ∀ t ∈ ts, ∀ r, s[t.row]? = some r → t.who ≠ r.owner → t.as_ = none := by
  intro t ht r hr ne
  obtain ⟨_, q, hq, m⟩ := k.allowed t ht
  rw [hr] at hq; cases hq
  simp only [may, own, ne, decide_false, Bool.false_and, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at m
  exact m.1.1.1.1

/-! ## Leaving and being taken -/
/-- **A bound row is never open to both on the same day.** So nobody has to agree on an order between leaving and being taken. -/
theorem never_both {today : Nat} {r : Row} (b : r.bound = true) {who : Place} {t : Take} (f : own today r who = true) (o : t.who ≠ r.owner) : may today r t = false := by
  simp only [own, b, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at f
  have : ¬ today < r.until_ := by omega
  simp [may, own, o, this]

/-! ## Multi-lane splitting and standing orders -/

/-- How many pieces of `per` are begun in `n`. -/
def pieces (n per : Nat) : Nat := (n + per - 1) / per
/-- The size of a piece. 0: the whole row is one. -/
def pieceOf (n per : Nat) : Nat := if per = 0 then max n 1 else per
/-- How many of `p` pieces lie in the first `j` of `k` lanes: the first lanes have one more. -/
def piecesBefore (p k j : Nat) : Nat := j * (p / k) + min j (p % k)
/-- How much lies in the first `j` of `k` lanes. -/
def laneEnd (n per k j : Nat) : Nat := min n (per * piecesBefore (pieces n per) k j)
/-- What lies in lane `j`: whole pieces, but for the last one that is begun. -/
def laneAmount (n per k j : Nat) : Nat := laneEnd n per k (j + 1) - laneEnd n per k j

/-- What lies in each lane of a row of `n` with pieces of `per`. A lane without a piece isn't laid. -/
def splitLaneAmounts (n per k : Nat) : List (Nat × Nat) :=
  ((List.range k).map fun j => (j, laneAmount n (pieceOf n per) k j)).filter fun p => decide (0 < p.2)

private theorem filter_pos_sum : ∀ (xs : List (Nat × Nat)),
    ((xs.filter fun p => decide (0 < p.2)).map Prod.snd).sum = (xs.map Prod.snd).sum
  | [] => rfl
  | x :: xs => by
    rw [List.filter_cons]
    by_cases h : 0 < x.2
    · simp only [h, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, filter_pos_sum xs]
    · have hz : x.2 = 0 := by omega
      simp [hz, filter_pos_sum xs]

theorem pieceOf_pos (n per : Nat) : 0 < pieceOf n per := by unfold pieceOf; split <;> omega
theorem piecesBefore_mono (p k j : Nat) : piecesBefore p k j ≤ piecesBefore p k (j + 1) := by
  unfold piecesBefore; rw [Nat.add_mul, Nat.one_mul]
  generalize p / k = q; generalize p % k = m; omega
theorem piecesBefore_all {p k : Nat} (hk : 0 < k) : piecesBefore p k k = p := by
  unfold piecesBefore
  rw [Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt p hk))]; exact Nat.div_add_mod p k
theorem piecesBefore_le {p k j : Nat} (hj : j ≤ k) : piecesBefore p k j ≤ p := by
  have h : j * (p / k) ≤ k * (p / k) := Nat.mul_le_mul_right _ hj
  have e := Nat.div_add_mod p k
  unfold piecesBefore
  generalize p / k = q at *; generalize p % k = m at *; omega
theorem laneEnd_mono (n per k j : Nat) : laneEnd n per k j ≤ laneEnd n per k (j + 1) := by
  have := Nat.mul_le_mul_left per (piecesBefore_mono (pieces n per) k j)
  unfold laneEnd; omega
/-- `n` has begun its last piece and not one more. -/
theorem pieces_spec {n per : Nat} (hp : 0 < per) : n ≤ per * pieces n per ∧ per * pieces n per < n + per := by
  have h := Nat.div_add_mod (n + per - 1) per
  have m := Nat.mod_lt (n + per - 1) hp
  unfold pieces; omega
private theorem telescope (f : Nat → Nat) (mono : ∀ j, f j ≤ f (j + 1)) : ∀ k, ((List.range k).map fun j => f (j + 1) - f j).sum = f k - f 0
  | 0 => by simp
  | k + 1 => by
    have from0 : ∀ j, f 0 ≤ f j := fun j => by induction j with | zero => exact Nat.le_refl _ | succ j ih => exact Nat.le_trans ih (mono j)
    rw [List.range_succ, List.map_append, List.sum_append, telescope f mono k]
    have := mono k; have := from0 k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

/-- **Lanes hold what the row held.** -/
theorem splitLaneAmounts_sum (n per k : Nat) (hk : 0 < k) :
    ((splitLaneAmounts n per k).map Prod.snd).sum = n := by
  unfold splitLaneAmounts
  rw [filter_pos_sum, List.map_map]
  change ((List.range k).map fun j => laneEnd n (pieceOf n per) k (j + 1) - laneEnd n (pieceOf n per) k j).sum = n
  rw [telescope _ (laneEnd_mono n (pieceOf n per) k) k]
  have := (pieces_spec (n := n) (pieceOf_pos n per)).1
  unfold laneEnd; rw [piecesBefore_all hk]
  simp only [piecesBefore, Nat.zero_mul, Nat.zero_min, Nat.add_zero, Nat.mul_zero, Nat.min_zero]; omega

theorem splitLaneAmounts_pos (n per k : Nat) : ∀ p ∈ splitLaneAmounts n per k, 0 < p.2 := by
  intro p hp
  exact of_decide_eq_true (List.mem_filter.mp hp).2

theorem splitLaneAmounts_lt (n per k : Nat) : ∀ p ∈ splitLaneAmounts n per k, p.1 < k := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
  exact List.mem_range.mp hj

theorem splitLaneAmounts_sublist (n per k : Nat) : ((splitLaneAmounts n per k).map Prod.fst).Sublist (List.range k) := by
  unfold splitLaneAmounts
  have h1 : (((List.range k).map fun j => (j, laneAmount n (pieceOf n per) k j)).filter fun p => decide (0 < p.2)).Sublist
      ((List.range k).map fun j => (j, laneAmount n (pieceOf n per) k j)) := List.filter_sublist
  have h2 := h1.map Prod.fst
  rw [List.map_map] at h2
  have hid : (Prod.fst ∘ fun j => (j, laneAmount n (pieceOf n per) k j)) = id := rfl
  simpa [hid] using h2

theorem splitLaneAmounts_nodup (n per k : Nat) : ((splitLaneAmounts n per k).map Prod.fst).Nodup :=
  (splitLaneAmounts_sublist n per k).nodup (List.pairwise_lt_range.imp Nat.ne_of_lt)

/-- What is there up to the end of a piece, but for the last one, is whole pieces. -/
private theorem pieces_between {n per c d : Nat} (hp : 0 < per) (hcd : c ≤ d) (hd : d ≤ pieces n per) :
    pieces (min n (per * d) - min n (per * c)) per = d - c := by
  obtain ⟨_, over⟩ := pieces_spec (n := n) hp
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hcd
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hd
  rw [hy] at over
  rw [Nat.add_sub_cancel_left]
  simp only [Nat.mul_add] at over ⊢
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_self]; unfold pieces; exact Nat.div_eq_of_lt (by omega)
  · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_lt hx
    simp only [Nat.zero_add, Nat.mul_add, Nat.mul_one] at over ⊢
    unfold pieces
    refine Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr ?_)) ((Nat.le_div_iff_mul_le hp).mpr ?_)
    · simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, Nat.mul_comm z per]; omega
    · simp only [Nat.add_mul, Nat.one_mul, Nat.mul_comm z per]; omega
/-- **Lanes cost what the row cost:** all of them together have as many begun pieces. -/
theorem lanes_cost_the_same (n per k : Nat) (hp : 0 < per) (hk : 0 < k) :
    ((List.range k).map fun j => pieces (laneAmount n per k j) per).sum = pieces n per := by
  have each : (List.range k).map (fun j => pieces (laneAmount n per k j) per) =
      (List.range k).map fun j => piecesBefore (pieces n per) k (j + 1) - piecesBefore (pieces n per) k j :=
    List.map_congr_left fun j hj =>
      pieces_between hp (piecesBefore_mono _ k j) (piecesBefore_le (List.mem_range.mp hj))
  rw [each, telescope _ (piecesBefore_mono (pieces n per) k) k, piecesBefore_all hk]
  simp [piecesBefore]

/-- Whether a standing order permits a total non-owner draw `drawn` at `nowMs`. -/
def standingOk (nowMs : Nat) (r : Row) (drawn : Nat) : Bool :=
  if drawn = 0 then true
  else match r.standing with
    | none => true
    | some st => decide (st.nextMs ≤ nowMs ∧ drawn ≤ st.perPeriod)

/-- A row once others drew `drawn` from it at `nowMs`: the period of its standing order is used up. -/
def advanceStanding (nowMs : Nat) (r : Row) (drawn : Nat) : Row :=
  if drawn = 0 then r
  else match r.standing with
    | none => r
    | some st => { r with standing := some (st.after nowMs) }

@[simp] theorem advanceStanding_n (nowMs : Nat) (r : Row) (drawn : Nat) : (advanceStanding nowMs r drawn).n = r.n := by
  unfold advanceStanding; split
  · rfl
  · split <;> rfl

@[simp] theorem advanceStanding_what (nowMs : Nat) (r : Row) (drawn : Nat) : (advanceStanding nowMs r drawn).what = r.what := by
  unfold advanceStanding; split
  · rfl
  · split <;> rfl

@[simp] theorem advanceStanding_owner (nowMs : Nat) (r : Row) (drawn : Nat) : (advanceStanding nowMs r drawn).owner = r.owner := by
  unfold advanceStanding; split
  · rfl
  · split <;> rfl

/-- **Standing-order draw cap:** if a standing-order row accepts a positive non-owner draw `drawn` at `nowMs`,
    then `nowMs ≥ st.nextMs` and `drawn ≤ st.perPeriod`. -/
theorem standing_draw_bounded {nowMs drawn : Nat} {r : Row} {st : Standing}
    (hs : r.standing = some st) (hpos : 0 < drawn) (hok : standingOk nowMs r drawn = true) :
    st.nextMs ≤ nowMs ∧ drawn ≤ st.perPeriod := by
  unfold standingOk at hok
  have hne : drawn ≠ 0 := Nat.ne_of_gt hpos
  simp only [hne, ↓reduceIte, hs, decide_eq_true_eq] at hok
  exact hok

theorem standing_uses_its_period {nowMs : Nat} {r : Row} {st : Standing} {drawn : Nat}
    (hs : r.standing = some st) (hpos : 0 < drawn) :
    (advanceStanding nowMs r drawn).standing = some (st.after nowMs) := by
  unfold advanceStanding
  have hne : drawn ≠ 0 := Nat.ne_of_gt hpos
  simp [hne, hs]

/-- **No second draw in one period, however long nobody drew.** The next one opens later than now and at most a period from now, whenever the first was. -/
theorem standing_never_adds_up {st : Standing} {nowMs : Nat} (hp : 0 < st.periodMs) (due : st.nextMs ≤ nowMs) (hn : nowMs < 2^64 - 1) :
    nowMs < (st.after nowMs).nextMs ∧ (st.after nowMs).nextMs ≤ nowMs + st.periodMs := by
  have h := Nat.div_add_mod (nowMs - st.nextMs) st.periodMs
  have m := Nat.mod_lt (nowMs - st.nextMs) hp
  simp only [Standing.after, Nat.mul_add, Nat.mul_one]; omega
/-- So whoever draws at `nowMs` is refused until then. -/
theorem standing_once_each {r : Row} {st : Standing} {nowMs later drawn more : Nat} (hs : r.standing = some st) (hd : 0 < drawn) (hm : 0 < more)
    (soon : later < (st.after nowMs).nextMs) : standingOk later (advanceStanding nowMs r drawn) more = false := by
  have hne : more ≠ 0 := Nat.ne_of_gt hm
  simp only [standingOk, hne, ↓reduceIte, standing_uses_its_period hs hd, decide_eq_false_iff_not]; omega

/-- **Owner unconditional reclaim on standing-order rows:** when the owner takes back their row (`drawn = 0`),
    `standingOk` always holds regardless of `nowMs` or `nextMs`. -/
theorem standing_owner_always_reclaims (nowMs : Nat) (r : Row) : standingOk nowMs r 0 = true := rfl

end Rows

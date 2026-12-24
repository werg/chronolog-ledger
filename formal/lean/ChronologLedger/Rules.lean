import ChronologLedger.Types

/-!
# Refusals

Every stage of the kernel is a `Result`: the first rule a transition breaks is its refusal code.
`collect` and `steps` are the kernel's two loops, with the lemmas that read an accepted run back as
facts about every element.
-/

namespace ChronologLedger

def require (c : Prop) [Decidable c] (code : String) : Result Unit :=
  if c then .ok () else .error code

/-- Replace any error with `code`: malformed data met inside a stage. -/
def recode {α : Type} (code : String) : Result α → Result α
  | .ok a => .ok a
  | .error _ => .error code

def each {α : Type} (f : α → Result Unit) : List α → Result Unit
  | [] => .ok ()
  | x :: xs => f x >>= fun _ => each f xs

def collect {α β : Type} (f : α → Result β) : List α → Result (List β)
  | [] => .ok []
  | x :: xs => f x >>= fun y => collect f xs >>= fun ys => .ok (y :: ys)

def steps {σ α : Type} (f : σ → α → Result σ) : σ → List α → Result σ
  | s, [] => .ok s
  | s, x :: xs => f s x >>= fun t => steps f t xs

def sortedIds (ids : List Digest32) : Prop := strictlySorted bytesLT ids = true
instance (ids : List Digest32) : Decidable (sortedIds ids) := inferInstanceAs (Decidable (_ = true))

section lemmas
variable {α β σ : Type}

theorem bind_ok {m : Result α} {f : α → Result β} {b : β} :
    (m >>= f) = .ok b ↔ ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error e => simp [bind, Except.bind]
  | ok a => simp [bind, Except.bind]

theorem pure_ok {a : α} : (pure a : Result α) = .ok a := rfl

theorem require_ok {c : Prop} [Decidable c] {code : String} {u : Unit} :
    require c code = .ok u ↔ c := by
  unfold require
  by_cases h : c <;> simp [h]

theorem recode_ok {code : String} {m : Result α} {a : α} : recode code m = .ok a ↔ m = .ok a := by
  cases m <;> simp [recode]

theorem each_ok {f : α → Result Unit} : ∀ {xs : List α} {u : Unit},
    each f xs = .ok u ↔ ∀ x ∈ xs, f x = .ok ()
  | [], u => by simp [each]
  | x :: xs, u => by
    simp only [each, bind_ok, each_ok (xs := xs), List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨_, h, rest⟩
      exact ⟨h, rest⟩
    · rintro ⟨h, rest⟩
      exact ⟨(), h, rest⟩

theorem collect_length {f : α → Result β} : ∀ {xs : List α} {ys : List β},
    collect f xs = .ok ys → ys.length = xs.length
  | [], ys, h => by simp only [collect, Except.ok.injEq] at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [collect, bind_ok, Except.ok.injEq] at h
    obtain ⟨y, _, rest, hr, rfl⟩ := h
    simp [collect_length hr]

theorem collect_get {f : α → Result β} : ∀ {xs : List α} {ys : List β}, collect f xs = .ok ys →
    ∀ {i : Nat} {x : α}, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = .ok y
  | [], _, _, i, x, hx => by simp at hx
  | a :: xs, ys, h, i, x, hx => by
    simp only [collect, bind_ok, Except.ok.injEq] at h
    obtain ⟨y, hy, rest, hr, rfl⟩ := h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      exact ⟨y, by simp, hy⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hx ⊢
      exact collect_get hr hx

theorem collect_mem {f : α → Result β} {xs : List α} {ys : List β} (h : collect f xs = .ok ys)
    {y : β} (mem : y ∈ ys) : ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil => simp only [collect, Except.ok.injEq] at h; subst h; cases mem
  | cons a xs ih =>
    simp only [collect, bind_ok, Except.ok.injEq] at h
    obtain ⟨z, hz, rest, hr, rfl⟩ := h
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨a, List.mem_cons_self, hz⟩
    · obtain ⟨x, hx, hf⟩ := ih hr m
      exact ⟨x, List.mem_cons_of_mem _ hx, hf⟩

theorem collect_map {γ : Type} {f : α → Result β} (g : β → γ) (h : α → γ)
    (step : ∀ x y, f x = .ok y → g y = h x) {xs : List α} {ys : List β}
    (e : collect f xs = .ok ys) : ys.map g = xs.map h := by
  induction xs generalizing ys with
  | nil => simp only [collect, Except.ok.injEq] at e; subst e; rfl
  | cons a xs ih =>
    simp only [collect, bind_ok, Except.ok.injEq] at e
    obtain ⟨z, hz, rest, hr, rfl⟩ := e
    simp [step a z hz, ih hr]

theorem steps_append {f : σ → α → Result σ} : ∀ {xs ys : List α} {s t : σ},
    steps f s (xs ++ ys) = .ok t ↔ ∃ m, steps f s xs = .ok m ∧ steps f m ys = .ok t
  | [], ys, s, t => by simp [steps]
  | x :: xs, ys, s, t => by
    simp only [List.cons_append, steps, bind_ok, steps_append (xs := xs)]
    constructor
    · rintro ⟨a, ha, m, hm, h⟩
      exact ⟨m, ⟨a, ha, hm⟩, h⟩
    · rintro ⟨m, ⟨a, ha, hm⟩, h⟩
      exact ⟨a, ha, m, hm, h⟩

/-- An invariant every step keeps holds at the end. -/
theorem steps_invariant {f : σ → α → Result σ} (P : σ → Prop) : ∀ {xs : List α} {s t : σ},
    (∀ s x t, x ∈ xs → P s → f s x = .ok t → P t) → P s → steps f s xs = .ok t → P t
  | [], s, t, _, hs, h => by simp only [steps, Except.ok.injEq] at h; exact h ▸ hs
  | x :: xs, s, t, keep, hs, h => by
    simp only [steps, bind_ok] at h
    obtain ⟨m, hm, rest⟩ := h
    exact steps_invariant P (fun s y t hy => keep s y t (List.mem_cons_of_mem _ hy))
      (keep s x m List.mem_cons_self hs hm) rest

/-- What holds after a run of steps, given what each step leaves of it. -/
theorem steps_rel {f : σ → α → Result σ} (R : σ → σ → Prop) (refl : ∀ s, R s s) (trans : ∀ {a b c}, R a b → R b c → R a c) :
    ∀ {xs : List α} {s t : σ}, (∀ s x t, x ∈ xs → f s x = .ok t → R s t) → steps f s xs = .ok t → R s t
  | [], s, t, _, h => by simp only [steps, Except.ok.injEq] at h; exact h ▸ refl s
  | x :: xs, s, t, one, h => by
    simp only [steps, bind_ok] at h
    obtain ⟨m, hm, rest⟩ := h
    exact trans (one s x m List.mem_cons_self hm)
      (steps_rel R refl trans (fun s y t hy => one s y t (List.mem_cons_of_mem _ hy)) rest)

/-- Every element was accepted from some state the invariant holds of. -/
theorem steps_reach {f : σ → α → Result σ} (P : σ → Prop) : ∀ {xs : List α} {s t : σ},
    (∀ s x t, x ∈ xs → P s → f s x = .ok t → P t) → P s → steps f s xs = .ok t → ∀ x ∈ xs, ∃ m n, P m ∧ f m x = .ok n
  | [], _, _, _, _, _, _, h => by cases h
  | y :: ys, s, t, keep, hs, h, x, hx => by
    simp only [steps, bind_ok] at h
    obtain ⟨m, hm, rest⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨s, m, hs, hm⟩
    · exact steps_reach P (fun s z t hz => keep s z t (List.mem_cons_of_mem _ hz))
        (keep s y m List.mem_cons_self hs hm) rest x hx

theorem find_congr {p q : α → Bool} : ∀ {xs : List α}, (∀ x ∈ xs, p x = q x) → xs.find? p = xs.find? q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.find?_cons, h x List.mem_cons_self,
      find_congr (xs := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem flatMap_congr_mem {f g : α → List β} : ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons, h x List.mem_cons_self,
      flatMap_congr_mem (xs := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- A shorter second list pairs only with the front of an appended first one. -/
theorem zip_append_take : ∀ {xs ys : List α} {zs : List β},
    (xs ++ ys).zip zs = xs.zip zs ++ ys.zip (zs.drop xs.length)
  | [], _, _ => by simp
  | _ :: _, _, [] => by simp
  | x :: xs, ys, z :: zs => by simp [zip_append_take (xs := xs) (ys := ys) (zs := zs)]

end lemmas

/-! ## Tables -/

/-- Replace the entry under a key. -/
def put {κ α : Type} [DecidableEq κ] (table : List (κ × α)) (key : κ) (value : α) : List (κ × α) :=
  (key, value) :: table.filter (·.1 ≠ key)

/-- The entry under a key. -/
def look {κ α : Type} [DecidableEq κ] (table : List (κ × α)) (key : κ) : Option α :=
  (table.find? (·.1 = key)).map Prod.snd

theorem look_put {κ α : Type} [DecidableEq κ] (t : List (κ × α)) (k : κ) (v : α) (j : κ) :
    look (put t k v) j = if k = j then some v else look t j := by
  by_cases h : k = j
  · simp [look, put, h]
  · have : (t.filter fun x => x.1 ≠ k).find? (fun x => x.1 = j) = t.find? fun x => x.1 = j := by
      rw [List.find?_filter]
      refine find_congr fun x _ => ?_
      by_cases hx : x.1 = j
      · simp [hx, Ne.symm h]
      · simp [hx]
    simp only [look, put, ite_eq_right h]
    rw [List.find?_cons_of_neg (by simpa using h), this]

end ChronologLedger

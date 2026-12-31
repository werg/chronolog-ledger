import ChronologLedger.Rules

/-!
# A canonical encoding is read one way

`encodeLedgerCbor` gives two different values different bytes: what a hash is of can be told from its
preimage. `plain_inj` says so for values without maps, and `record_inj` for records with the same
fields. No decoder is involved: neither encoding of two such values is a prefix of the other.
-/

namespace ChronologLedger

theorem split_bytes {a b s t : ByteArray} (h : a ++ s = b ++ t) (size : a.size = b.size) : a = b ∧ s = t := by
  have h := congrArg (fun x : ByteArray => x.data.toList) h
  simp only [ByteArray.data_append, Array.toList_append] at h
  obtain ⟨e, e'⟩ := List.append_inj h (by simpa using size)
  exact ⟨ByteArray.ext (Array.toList_inj.mp e), ByteArray.ext (Array.toList_inj.mp e')⟩

/-! ## Heads -/

/-- The first byte's lower bits, and how many bytes follow for the number. -/
private def ai (n : Nat) : Nat := if n < 24 then n else if n < 256 then 24 else if n < 65536 then 25 else if n < 2^32 then 26 else 27
private def width (n : Nat) : Nat := if n < 24 then 0 else if n < 256 then 1 else if n < 65536 then 2 else if n < 2^32 then 4 else 8

private theorem head_is (m n : Nat) : (headBytes m n).data.toList = (32 * m + ai n).toUInt8 :: (bigEndian (width n) n).data.toList := by
  have two : ∀ (x : UInt8) (y : ByteArray), (ByteArray.empty.push x ++ y).data.toList = x :: y.data.toList := fun x y => by
    simp only [ByteArray.data_append, Array.toList_append]; rfl
  unfold headBytes ai width
  split
  · rfl
  · by_cases h1 : n < 256
    · simp only [h1, ↓reduceIte]; exact two _ _
    · by_cases h2 : n < 65536
      · simp only [h1, h2, ↓reduceIte]; exact two _ _
      · by_cases h3 : n < 2^32 <;> simp only [h1, h2, h3, ↓reduceIte] <;> exact two _ _

private theorem big_inj {w n k : Nat} (hw : w = 0 ∧ n = k ∨ w = 1 ∧ n < 256 ∧ k < 256 ∨ w = 2 ∧ n < 65536 ∧ k < 65536 ∨ w = 4 ∧ n < 2^32 ∧ k < 2^32 ∨ w = 8 ∧ n < 2^64 ∧ k < 2^64)
    (h : (bigEndian w n).data.toList = (bigEndian w k).data.toList) : n = k := by
  rcases hw with ⟨_, e⟩ | ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩
  · exact e
  all_goals
    simp only [bigEndian, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq, and_true, ← UInt8.toNat_inj, Nat.toUInt8_eq,
      UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow] at h
    omega

/-- A head is read one way, whatever follows it. -/
theorem head_inj {m m' n n' : Nat} {s t : ByteArray} (hm : m < 8) (hm' : m' < 8) (hn : n < 2^64) (hn' : n' < 2^64)
    (h : headBytes m n ++ s = headBytes m' n' ++ t) : m = m' ∧ n = n' ∧ s = t := by
  have h' := congrArg (fun x : ByteArray => x.data.toList) h
  simp only [ByteArray.data_append, Array.toList_append, head_is, List.cons_append, List.cons.injEq] at h'
  obtain ⟨first, rest⟩ := h'
  have first := congrArg UInt8.toNat first
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat'] at first
  have small : ∀ n, ai n < 32 := fun n => by unfold ai; repeat' split
                                             all_goals omega
  have := small n
  have := small n'
  have e : m = m' ∧ ai n = ai n' := by omega
  have w : width n = width n' := by
    have := e.2
    unfold ai at this
    unfold width
    repeat' split at this
    all_goals (repeat' split) <;> omega
  have len : ∀ w n, (bigEndian w n).data.toList.length = w := fun w n => by simp [bigEndian]
  obtain ⟨num, tail⟩ := List.append_inj rest (by rw [len, len, w])
  refine ⟨e.1, big_inj (w := width n) ?_ (by rw [num, w]), ByteArray.ext (Array.toList_inj.mp tail)⟩
  have := e.2
  unfold ai at this
  unfold width at w ⊢
  repeat' split at this
  all_goals (repeat' split at w) <;> (repeat' split) <;> omega

theorem head_some (m n : Nat) : 0 < (headBytes m n).size := by
  have := congrArg List.length (head_is m n)
  have e : (headBytes m n).size = (headBytes m n).data.toList.length := by simp
  rw [e, this]
  simp

theorem bounded_ok {a b r : ByteArray} : appendBounded a b = .ok r ↔ a.size + b.size ≤ maxCborBytes ∧ r = a ++ b := by
  unfold appendBounded
  split
  · simp; omega
  · simp only [Except.ok.injEq]
    constructor
    · rintro rfl; exact ⟨by omega, rfl⟩
    · rintro ⟨_, rfl⟩; rfl

/-! ## Values without maps -/

inductive Plain : CborVal → Prop
  | uint (n : Nat) : Plain (.uint n)
  | bytes (b : ByteArray) : Plain (.bytes b)
  | text (s : String) : Plain (.text s)
  | bool (b : Bool) : Plain (.bool b)
  | null : Plain .null
  | array {xs : List CborVal} (all : ∀ x ∈ xs, Plain x) : Plain (.array xs)

/-- The encodings of a list's elements, one after the other. -/
inductive Encodes (d : Nat) : List CborVal → ByteArray → Prop
  | nil : Encodes d [] ByteArray.empty
  | cons {x : CborVal} {xs : List CborVal} {e t : ByteArray} (one : encodeAt d x = .ok e) (rest : Encodes d xs t) : Encodes d (x :: xs) (e ++ t)

theorem array_ok {d : Nat} {xs : List CborVal} {r : ByteArray} (h : encodeAt (d+1) (.array xs) = .ok r) :
    ∃ t, r = headBytes 4 xs.length ++ t ∧ Encodes d xs t ∧ (xs = [] ∨ r.size ≤ maxCborBytes) := by
  unfold encodeAt at h
  simp only [bind_ok, pure_ok, Except.ok.injEq] at h
  obtain ⟨_, h, rfl⟩ := h
  generalize headBytes 4 xs.length = out at h
  induction xs generalizing out with
  | nil =>
    simp only [List.forIn_nil, pure_ok, Except.ok.injEq] at h
    subst h
    exact ⟨_, ByteArray.append_empty.symm, .nil, .inl rfl⟩
  | cons x xs ih =>
    simp only [List.forIn_cons, bind_ok, pure_ok, Except.ok.injEq] at h
    obtain ⟨_, ⟨e, one, _, app, rfl⟩, h⟩ := h
    obtain ⟨small, rfl⟩ := bounded_ok.mp app
    obtain ⟨t, rfl, rest, bound⟩ := ih _ h
    refine ⟨e ++ t, ByteArray.append_assoc, .cons one rest, .inr ?_⟩
    rcases bound with rfl | bound
    · cases rest
      simpa using small
    · exact bound

theorem encode_some {d : Nat} {v : CborVal} (plain : Plain v) {r : ByteArray} (h : encodeAt d v = .ok r) : 0 < r.size := by
  cases d with
  | zero => simp [encodeAt] at h
  | succ d =>
    have more : ∀ (m n : Nat) (t : ByteArray), 0 < (headBytes m n ++ t).size := fun m n t => by
      have := head_some m n
      rw [ByteArray.size_append]; omega
    cases plain with
    | uint n =>
      unfold encodeAt at h
      simp only [] at h
      split at h
      · cases h
      · cases h; exact head_some _ _
    | bytes b => unfold encodeAt at h; obtain ⟨_, rfl⟩ := bounded_ok.mp h; exact more _ _ _
    | text b => unfold encodeAt at h; obtain ⟨_, rfl⟩ := bounded_ok.mp h; exact more _ _ _
    | bool b => unfold encodeAt at h; cases h; decide +revert
    | null => unfold encodeAt at h; cases h; decide
    | array all => obtain ⟨t, rfl, _⟩ := array_ok h; exact more _ _ _

/-- Every value starts with a head, of a kind and with a number; what follows. -/
theorem encode_head {d : Nat} {v : CborVal} (plain : Plain v) {r : ByteArray} (h : encodeAt (d+1) v = .ok r) : ∃ t, match v with
    | .uint n => r = headBytes 0 n ++ t ∧ t = ByteArray.empty ∧ n < 2^64
    | .bytes b => r = headBytes 2 b.size ++ t ∧ t = b ∧ b.size < 2^64
    | .text s => r = headBytes 3 s.toUTF8.size ++ t ∧ t = s.toUTF8 ∧ s.toUTF8.size < 2^64
    | .bool b => r = headBytes 7 (if b then 21 else 20) ++ t ∧ t = ByteArray.empty
    | .null => r = headBytes 7 22 ++ t ∧ t = ByteArray.empty
    | .array xs => r = headBytes 4 xs.length ++ t ∧ Encodes d xs t ∧ xs.length < 2^64
    | .map _ => False := by
  cases plain with
  | uint n =>
    unfold encodeAt at h
    simp only [] at h
    split at h
    · cases h
    · cases h; exact ⟨_, ByteArray.append_empty.symm, rfl, by omega⟩
  | bytes b =>
    unfold encodeAt at h
    obtain ⟨small, rfl⟩ := bounded_ok.mp h
    exact ⟨_, rfl, rfl, by unfold maxCborBytes at small; omega⟩
  | text s =>
    unfold encodeAt at h
    obtain ⟨small, rfl⟩ := bounded_ok.mp h
    exact ⟨_, rfl, rfl, by unfold maxCborBytes at small; omega⟩
  | bool b =>
    unfold encodeAt at h
    cases h
    exact ⟨_, by cases b <;> exact ByteArray.append_empty.symm, rfl⟩
  | null =>
    unfold encodeAt at h
    cases h
    exact ⟨_, ByteArray.append_empty.symm, rfl⟩
  | @array xs all =>
    obtain ⟨t, rfl, es, bound⟩ := array_ok h
    refine ⟨t, rfl, es, ?_⟩
    rcases bound with rfl | bound
    · simp
    · have long : ∀ {xs t}, (∀ x ∈ xs, Plain x) → Encodes d xs t → xs.length ≤ t.size := by
        intro xs t all es
        induction es with
        | nil => simp
        | @cons x xs e t one _ ih =>
          have := encode_some (all x List.mem_cons_self) one
          have := ih fun y hy => all y (List.mem_cons_of_mem _ hy)
          simp only [List.length_cons, ByteArray.size_append]
          omega
      have := long all es
      simp only [ByteArray.size_append] at bound
      unfold maxCborBytes at bound
      omega

/-- **Values without maps are read one way**, whatever follows them. -/
theorem plain_prefix : ∀ {d : Nat} {a b : CborVal} {x y s t : ByteArray}, Plain a → Plain b → encodeAt d a = .ok x → encodeAt d b = .ok y →
    x ++ s = y ++ t → a = b ∧ s = t
  | 0, _, _, _, _, _, _, _, _, h, _, _ => by simp [encodeAt] at h
  | d+1, a, b, x, y, s, t, pa, pb, ha, hb, e => by
    obtain ⟨u, hu⟩ := encode_head pa ha
    obtain ⟨w, hw⟩ := encode_head pb hb
    clear ha hb
    cases pa <;> cases pb <;> simp only [] at hu hw
    all_goals
      obtain ⟨rfl, hu⟩ := hu
      obtain ⟨rfl, hw⟩ := hw
      rw [ByteArray.append_assoc, ByteArray.append_assoc] at e
      have cut := head_inj (by decide) (by decide) (by first | omega | (split <;> decide) | decide) (by first | omega | (split <;> decide) | decide) e
      obtain ⟨kind, num, rest⟩ := cut
      first | (exact absurd kind (by decide)) | skip
    case uint.uint => obtain ⟨rfl, _⟩ := hu; obtain ⟨rfl, _⟩ := hw; exact ⟨by rw [num], by simpa using rest⟩
    case bytes.bytes => obtain ⟨rfl, _⟩ := hu; obtain ⟨rfl, _⟩ := hw; obtain ⟨rfl, rfl⟩ := split_bytes rest num; exact ⟨rfl, rfl⟩
    case text.text =>
      obtain ⟨rfl, _⟩ := hu; obtain ⟨rfl, _⟩ := hw
      obtain ⟨same, rfl⟩ := split_bytes rest num
      exact ⟨by rw [String.toByteArray_inj.mp same], rfl⟩
    case bool.bool b b' => subst hu; subst hw; exact ⟨by cases b <;> cases b' <;> simp_all, by simpa using rest⟩
    case bool.null b => cases b <;> simp at num
    case null.bool b => cases b <;> simp at num
    case null.null => subst hu; subst hw; exact ⟨rfl, by simpa using rest⟩
    case array.array xs all ys all' =>
      obtain ⟨ea, _⟩ := hu
      obtain ⟨eb, _⟩ := hw
      clear e kind
      suffices ∀ {xs ys : List CborVal} {u w : ByteArray}, (∀ x ∈ xs, Plain x) → (∀ y ∈ ys, Plain y) → Encodes d xs u → Encodes d ys w → xs.length = ys.length →
          u ++ s = w ++ t → xs = ys ∧ s = t by
        obtain ⟨rfl, r⟩ := this all all' ea eb num rest
        exact ⟨rfl, r⟩
      intro xs ys u w all all' ea eb len rest
      induction ea generalizing ys w with
      | nil =>
        cases eb with
        | nil => exact ⟨rfl, by simpa using rest⟩
        | cons => simp at len
      | @cons x xs e u one _ ih =>
        cases eb with
        | nil => simp at len
        | @cons y ys e' w one' more =>
          rw [ByteArray.append_assoc, ByteArray.append_assoc] at rest
          obtain ⟨rfl, rest⟩ := plain_prefix (all x List.mem_cons_self) (all' y List.mem_cons_self) one one' rest
          obtain ⟨rfl, r⟩ := ih (fun z hz => all z (List.mem_cons_of_mem _ hz)) (fun z hz => all' z (List.mem_cons_of_mem _ hz)) more (by simpa using len) rest
          exact ⟨rfl, r⟩

theorem plain_inj {d : Nat} {a b : CborVal} {x : ByteArray} (pa : Plain a) (pb : Plain b) (ha : encodeAt d a = .ok x) (hb : encodeAt d b = .ok x) : a = b :=
  (plain_prefix (s := ByteArray.empty) (t := ByteArray.empty) pa pb ha hb rfl).1

/-! ## Records -/

/-- Two lists that go together, element by element. -/
inductive Each {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Each R [] []
  | cons {x : α} {y : β} {xs : List α} {ys : List β} (one : R x y) (rest : Each R xs ys) : Each R (x :: xs) (y :: ys)

theorem Each.length {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : Each R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
theorem Each.left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : Each R xs ys) : ∀ x ∈ xs, ∃ y ∈ ys, R x y := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨_, List.mem_cons_self, one⟩
    · obtain ⟨y, hy, r⟩ := ih z hz; exact ⟨y, List.mem_cons_of_mem _ hy, r⟩
theorem Each.right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : Each R xs ys) : ∀ y ∈ ys, ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨_, List.mem_cons_self, one⟩
    · obtain ⟨y, hy, r⟩ := ih z hz; exact ⟨y, List.mem_cons_of_mem _ hy, r⟩
theorem Each.take {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : Each R xs ys) : ∀ k, Each R (xs.take k) (ys.take k) := by
  induction h with
  | nil => intro k; simpa using Each.nil
  | cons one _ ih => intro k; cases k with
    | zero => exact .nil
    | succ k => exact .cons one (ih k)
theorem Each.drop {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : Each R xs ys) : ∀ k, Each R (xs.drop k) (ys.drop k) := by
  induction h with
  | nil => intro k; simpa using Each.nil
  | cons one rest ih => intro k; cases k with
    | zero => exact .cons one rest
    | succ k => exact ih k
/-- What the parts of a list go with. -/
theorem Each.split {α β : Type} {R : α → β → Prop} : ∀ {xss : List (List α)} {ys : List β}, Each R xss.flatten ys → ∃ yss : List (List β), yss.flatten = ys ∧ Each (Each R) xss yss
  | [], ys, h => by cases h; exact ⟨[], rfl, .nil⟩
  | xs :: xss, ys, h => by
    rw [List.flatten_cons] at h
    have a := h.take xs.length
    have b := h.drop xs.length
    rw [List.take_left] at a
    rw [List.drop_left] at b
    obtain ⟨yss, e, each⟩ := Each.split b
    exact ⟨ys.take xs.length :: yss, by rw [List.flatten_cons, e, List.take_append_drop], .cons a each⟩
theorem Each.at {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : Each R xs ys) : ∀ {i : Nat} {y : β}, ys[i]? = some y → ∃ x, xs[i]? = some x ∧ R x y := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    intro i y e
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at e; subst e; exact ⟨_, rfl, one⟩
    | succ i => exact ih (by simpa using e)
theorem mapM_each {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → Each (fun x y => f x = .ok y) xs ys
  | [], ys, h => by simp only [List.mapM_nil, pure_ok, Except.ok.injEq] at h; subst h; exact .nil
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind_ok, pure_ok, Except.ok.injEq] at h
    obtain ⟨y, one, zs, rest, rfl⟩ := h
    exact .cons one (mapM_each rest)

/-- The encodings of a map's keys and values, one after the other; the keys are encoded already. -/
inductive Pairs (d : Nat) : List (ByteArray × CborVal) → ByteArray → Prop
  | nil : Pairs d [] ByteArray.empty
  | cons {k : ByteArray} {x : CborVal} {ps : List (ByteArray × CborVal)} {e t : ByteArray} (one : encodeAt d x = .ok e) (rest : Pairs d ps t) :
      Pairs d ((k, x) :: ps) (k ++ (e ++ t))

theorem map_ok {d : Nat} {kvs : List (CborVal × CborVal)} {r : ByteArray} (h : encodeAt (d+1) (.map kvs) = .ok r) :
    ∃ ps qs t, Each (fun (kv : CborVal × CborVal) (p : ByteArray × CborVal) => encodeAt d kv.1 = .ok p.1 ∧ p.2 = kv.2) kvs ps ∧ qs.Perm ps ∧
      r = headBytes 5 qs.length ++ t ∧ Pairs d qs t := by
  unfold encodeAt at h
  simp only [] at h
  split at h
  case isFalse => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rename_i texts
  clear texts
  simp only [bind_ok] at h
  obtain ⟨ps, hps, h⟩ := h
  have perm := List.mergeSort_perm ps fun a b => !bytesLT b.fst a.fst
  split at h
  · rename_i sorted
    simp only [bind_ok, pure_ok, Except.ok.injEq] at h
    obtain ⟨z, h, e⟩ := h
    subst e
    clear sorted
    have each := mapM_each hps
    refine ⟨ps, ps.mergeSort fun a b => !bytesLT b.fst a.fst, ?_⟩
    rw [perm.length_eq]
    generalize headBytes 5 ps.length = out at h ⊢
    generalize (ps.mergeSort fun a b => !bytesLT b.fst a.fst) = qs at h perm ⊢
    have first : Each (fun (kv : CborVal × CborVal) (p : ByteArray × CborVal) => encodeAt d kv.1 = .ok p.1 ∧ p.2 = kv.2) kvs ps := by
      clear h perm hps
      induction each with
      | nil => exact .nil
      | cons one _ ih =>
        simp only [bind_ok, pure_ok, Except.ok.injEq] at one
        obtain ⟨_, e, rfl⟩ := one
        exact .cons ⟨e, rfl⟩ ih
    suffices ∃ t, z = out ++ t ∧ Pairs d qs t by obtain ⟨t, e, p⟩ := this; exact ⟨t, first, perm, e, p⟩
    clear first each perm hps
    induction qs generalizing out with
    | nil =>
      simp only [List.forIn_nil, pure_ok, Except.ok.injEq] at h
      subst h
      exact ⟨_, ByteArray.append_empty.symm, .nil⟩
    | cons q qs ih =>
      simp only [List.forIn_cons, bind_ok, pure_ok, Except.ok.injEq] at h
      obtain ⟨_, ⟨_, app, e, one, _, app', rfl⟩, h⟩ := h
      obtain ⟨_, rfl⟩ := bounded_ok.mp app
      obtain ⟨_, rfl⟩ := bounded_ok.mp app'
      obtain ⟨t, rfl, rest⟩ := ih _ h
      exact ⟨q.1 ++ (e ++ t), by simp only [ByteArray.append_assoc], .cons one rest⟩
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- **Records with the same fields are read one way**, if their fields' values have no maps in them. -/
theorem record_inj {d : Nat} {xs ys : List (String × CborVal)} {r : ByteArray} (names : xs.map Prod.fst = ys.map Prod.fst) (once : (ys.map Prod.fst).Nodup)
    (few : xs.length < 2^64) (px : ∀ x ∈ xs, Plain x.2) (py : ∀ y ∈ ys, Plain y.2) (hx : encodeAt (d+1) (fields xs) = .ok r) (hy : encodeAt (d+1) (fields ys) = .ok r) : xs = ys := by
  obtain ⟨ps, qs, t, each, perm, ex, all_⟩ := map_ok hx
  obtain ⟨ps', qs', t', each', perm', ey, all'⟩ := map_ok hy
  have len : xs.length = ys.length := by simpa using congrArg List.length names
  have l1 : qs.length = xs.length := by rw [perm.length_eq, ← each.length]; simp
  have l2 : qs'.length = ys.length := by rw [perm'.length_eq, ← each'.length]; simp
  have keyed : ∀ {zs : List (String × CborVal)} {ps qs : List (ByteArray × CborVal)}, (∀ x ∈ zs, Plain x.2) → qs.Perm ps →
      Each (fun (kv : CborVal × CborVal) (p : ByteArray × CborVal) => encodeAt d kv.1 = .ok p.1 ∧ p.2 = kv.2) (zs.map fun p => (.text p.1, p.2)) ps →
      ∀ q ∈ qs, Plain q.2 ∧ ∃ n, (n, q.2) ∈ zs ∧ encodeAt d (.text n) = .ok q.1 := by
    intro zs ps qs plain perm each q hq
    obtain ⟨x, hx, e, e'⟩ := each.right q (perm.subset hq)
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact ⟨e' ▸ plain z hz, z.1, by rw [e']; exact hz, e⟩
  have k1 := keyed px perm each
  have k2 := keyed py perm' each'
  have same : qs = qs' := by
    have cut := (head_inj (by decide) (by decide) (by omega) (by omega) (ex.symm.trans ey)).2.2
    have len : qs.length = qs'.length := by omega
    clear ex ey perm perm' l1 l2
    suffices ∀ s s', t ++ s = t' ++ s' → qs = qs' from this ByteArray.empty ByteArray.empty (by rw [cut])
    clear cut
    induction all_ generalizing qs' t' with
    | nil => cases all' with
      | nil => exact fun _ _ _ => rfl
      | cons => simp at len
    | @cons k x qs e t one _ ih => cases all' with
      | nil => simp at len
      | @cons k' x' qs' e' t' one' more =>
        intro s s' h
        simp only [ByteArray.append_assoc] at h
        obtain ⟨p, n, _, hk⟩ := k1 _ List.mem_cons_self
        obtain ⟨p', n', _, hk'⟩ := k2 _ List.mem_cons_self
        obtain ⟨en, h2⟩ := plain_prefix (.text n) (.text n') hk hk' h
        cases en
        cases hk.symm.trans hk'
        obtain ⟨rfl, h3⟩ := plain_prefix p p' one one' h2
        rw [ih _ _ more (fun q hq => k1 q (List.mem_cons_of_mem _ hq)) (fun q hq => k2 q (List.mem_cons_of_mem _ hq)) (by simpa using len) s s' h3]
  subst same
  have within : ∀ x ∈ xs, x ∈ ys := fun x hx => by
    obtain ⟨p, hp, e, e'⟩ := each.left (.text x.1, x.2) (List.mem_map.mpr ⟨x, hx, rfl⟩)
    obtain ⟨_, n, mem, en⟩ := k2 p (perm.symm.subset hp)
    have := plain_inj (.text x.1) (.text n) e en
    cases this
    rw [e'] at mem
    exact mem
  refine List.ext_getElem len fun i hi hj => ?_
  obtain ⟨j, hj', e⟩ := List.getElem_of_mem (within _ (List.getElem_mem hi))
  have n1 : (ys.map Prod.fst)[j]'(by simpa using hj') = (ys.map Prod.fst)[i]'(by simpa using hj) := by
    have : (xs.map Prod.fst)[i]'(by simpa using hi) = (ys.map Prod.fst)[i]'(by simpa using hj) := by simp only [names]
    rw [← this]
    simp [e]
  have := once.getElem_inj.mp n1
  subst this
  exact e.symm

/-- The exact SHA-256 preimage hashed to produce `accountId program salt input`. -/
def accountIdPreimage (program salt : Digest32) (input : ByteArray) : Result ByteArray :=
  (encodeLedgerCbor (fields [("salt", .bytes salt), ("input", .bytes input), ("program", .bytes program)])).map
    ("chronolog-ledger/account".toUTF8 ++ ·)

/-- The exact SHA-256 preimage hashed to produce a key `principalId` (`chronolog/principal/v2`). -/
def principalIdPreimage (publicKey : ByteArray) : Result ByteArray :=
  (encodeLedgerCbor (.array [.text "ml-dsa-65", .bytes publicKey])).map
    ("chronolog/principal/v2".toUTF8 ++ ·)

/-- **An account id says its first words** (Spec 28 §13.14 #1): two distinct `(program, salt, input)` triples have distinct SHA-256 preimages,
    and no account id preimage equals a key principal preimage (distinct domain tags). -/
theorem id_says_its_first {p₁ s₁ i₁ p₂ s₂ i₂ pk pre₁ pre₂ : ByteArray}
    (h₁ : accountIdPreimage p₁ s₁ i₁ = .ok pre₁) (h₂ : accountIdPreimage p₂ s₂ i₂ = .ok pre₂) :
    (pre₁ = pre₂ → p₁ = p₂ ∧ s₁ = s₂ ∧ i₁ = i₂) ∧
    (∀ pkPre, principalIdPreimage pk = .ok pkPre → pre₁ ≠ pkPre) := by
  unfold accountIdPreimage at h₁ h₂
  cases e₁ : encodeLedgerCbor (fields [("salt", .bytes s₁), ("input", .bytes i₁), ("program", .bytes p₁)]) with
  | error err => rw [e₁] at h₁; cases h₁
  | ok b₁ =>
    rw [e₁] at h₁; cases h₁
    cases e₂ : encodeLedgerCbor (fields [("salt", .bytes s₂), ("input", .bytes i₂), ("program", .bytes p₂)]) with
    | error err => rw [e₂] at h₂; cases h₂
    | ok b₂ =>
      rw [e₂] at h₂; cases h₂
      refine ⟨fun heq => ?_, fun pkPre hpk heq => ?_⟩
      · have hb : b₁ = b₂ := (split_bytes heq rfl).2
        subst hb
        have eqList := record_inj (d := 32)
          (xs := [("salt", .bytes s₁), ("input", .bytes i₁), ("program", .bytes p₁)])
          (ys := [("salt", .bytes s₂), ("input", .bytes i₂), ("program", .bytes p₂)])
          (names := rfl) (once := by simp) (few := by simp)
          (px := by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> exact .bytes _)
          (py := by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> exact .bytes _)
          e₁ e₂
        simp only [List.cons.injEq, Prod.mk.injEq, CborVal.bytes.injEq, true_and, and_true] at eqList
        exact ⟨eqList.2.2, eqList.1, eqList.2.1⟩
      · unfold principalIdPreimage at hpk
        cases ep : encodeLedgerCbor (.array [.text "ml-dsa-65", .bytes pk]) with
        | error err => rw [ep] at hpk; cases hpk
        | ok bp =>
          rw [ep] at hpk; cases hpk
          have hbyte := congrArg (fun x : ByteArray => x.data[9]?) heq
          have h1 : ("chronolog-ledger/account".toUTF8 ++ b₁).data[9]? = some ('-' : Char).toNat.toUInt8 := by
            have : ("chronolog-ledger/account".toUTF8).data.size = 24 := by decide
            rw [ByteArray.data_append, Array.getElem?_append_left (by omega)]; decide
          have h2 : ("chronolog/principal/v2".toUTF8 ++ bp).data[9]? = some ('/' : Char).toNat.toUInt8 := by
            have : ("chronolog/principal/v2".toUTF8).data.size = 22 := by decide
            rw [ByteArray.data_append, Array.getElem?_append_left (by omega)]; decide
          rw [h1, h2] at hbyte
          cases hbyte

end ChronologLedger

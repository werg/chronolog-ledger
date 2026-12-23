import ChronologLedger.ProllyPath
import ChronologLedger.Tables

/-!
# Rows in a prolly tree

The ledger's tables as entries of one prolly tree (`state.ts`), and what a path in it says of them.
-/

namespace ChronologLedger.Prolly

/-- A row as the tree holds it: a program as a CBOR byte string, any other as it is. -/
def held (table : String) (value : ByteArray) : Result ByteArray := if table = "programs" then encodeLedgerCbor (.bytes value) else .ok value
def rowEntry (table : String) (row : ByteArray × ByteArray) : Result (ByteArray × ByteArray) := do return entry table row.1 (← held table row.2)
def tableEntries (tables : Tables) : Result Entries := (tables.flatMap fun (name, rows) => rows.map (name, ·)).mapM fun (name, row) => rowEntry name row

/-- Check the path to a row, or to the gap where it would be; the strings hashed on the way. -/
def rowPath (root : Digest32) (table : String) (key : ByteArray) (value : Option ByteArray) (proof : ByteArray) : Result (List ByteArray) := do
  let value ← (match value with
    | some v => do return some (← rowEntry table (key, v)).2
    | none => return none : Result (Option ByteArray))
  checkProof root (entry table key ByteArray.empty).1 value (← readProof proof)
def pathHashed (root : Digest32) (table : String) (key : ByteArray) (value : Option ByteArray) (proof : ByteArray) : List ByteArray := match rowPath root table key value proof with
  | .ok strings => strings
  | .error _ => []

/-! ## An entry says which row it is -/

private theorem digits_inj : ∀ a b : Fin 16, Char.ofNat (if a.val < 10 then 48 + a.val else 87 + a.val) = Char.ofNat (if b.val < 10 then 48 + b.val else 87 + b.val) → a = b := by decide
private theorem digit_no_slash : ∀ a : Fin 16, Char.ofNat (if a.val < 10 then 48 + a.val else 87 + a.val) ≠ '/' := by decide

theorem lowerHex_inj {a b : ByteArray} (h : lowerHex a = lowerHex b) : a = b := by
  simp only [lowerHex, String.ofList_inj, toList_data] at h
  refine ByteArray.ext (Array.toList_inj.mp ?_)
  generalize a.data.toList = xs at h
  generalize b.data.toList = ys at h
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons => simp at h
  | cons x xs ih => cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
      have hx := x.toNat_lt
      have hy := y.toNat_lt
      have high := congrArg Fin.val (digits_inj ⟨x.toNat / 16, by omega⟩ ⟨y.toNat / 16, by omega⟩ h.1)
      have low := congrArg Fin.val (digits_inj ⟨x.toNat % 16, by omega⟩ ⟨y.toNat % 16, by omega⟩ h.2.1)
      simp only at high low
      rw [ih ys h.2.2, UInt8.toNat_inj.mp (show x.toNat = y.toNat by omega)]

private theorem hex_no_slash (b : ByteArray) : '/' ∉ (lowerHex b).toList := by
  simp only [lowerHex, String.toList_ofList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, not_exists, not_and, not_or]
  intro x _
  have hx := x.toNat_lt
  exact ⟨fun e => digit_no_slash ⟨x.toNat / 16, by omega⟩ e.symm, fun e => digit_no_slash ⟨x.toNat % 16, by omega⟩ e.symm⟩

private theorem last_slash : ∀ {a b x y : List Char}, '/' ∉ x → '/' ∉ y → a ++ '/' :: x = b ++ '/' :: y → a = b ∧ x = y
  | [], [], _, _, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], c :: b, x, y, hx, _, h => absurd (by rw [(List.cons.inj h).2]; simp) hx
  | c :: a, [], x, y, _, hy, h => absurd (by rw [← (List.cons.inj h).2]; simp) hy
  | c :: a, d :: b, x, y, hx, hy, h => by
    have ⟨first, h⟩ := List.cons.inj h
    have ⟨rest, e⟩ := last_slash hx hy h
    exact ⟨by rw [first, rest], e⟩

theorem entry_key {table table' : String} {key key' v v' : ByteArray} (h : (entry table key v).1 = (entry table' key' v').1) : table = table' ∧ key = key' := by
  have h := congrArg String.toList (String.toByteArray_inj.mp h)
  simp only [String.toList_append] at h
  obtain ⟨one, two⟩ := last_slash (hex_no_slash key) (hex_no_slash key') (by simpa using h)
  exact ⟨String.toList_inj.mp one, lowerHex_inj (String.toList_inj.mp two)⟩

theorem held_inj {table : String} {a b x : ByteArray} (ha : held table a = .ok x) (hb : held table b = .ok x) : a = b := by
  unfold held at ha hb
  by_cases p : table = "programs"
  · simp only [p, ↓reduceIte] at ha hb
    exact CborVal.bytes.inj (plain_inj (.bytes _) (.bytes _) ha hb)
  · simp only [p, ↓reduceIte, Except.ok.injEq] at ha hb
    exact ha.trans hb.symm

theorem rowEntry_inj {table table' : String} {row row' : ByteArray × ByteArray} {e e' : ByteArray × ByteArray} (h : rowEntry table row = .ok e) (h' : rowEntry table' row' = .ok e') (same : e = e') :
    table = table' ∧ row = row' := by
  subst same
  simp only [rowEntry, bind_ok, pure_ok, Except.ok.injEq] at h h'
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, hy, e⟩ := h'
  obtain ⟨rfl, key⟩ := entry_key (congrArg Prod.fst e)
  have : y = x := lowerHex_inj (String.toByteArray_inj.mp (congrArg Prod.snd e))
  subst this
  exact ⟨rfl, Prod.ext key.symm (held_inj hx hy)⟩

/-- **What a path shows of a row is so** in all tables with this root. -/
theorem row_sound {root : Digest32} {table : String} {key : ByteArray} {value : Option ByteArray} {proof : ByteArray} {strings : List ByteArray} {tables : Tables} {entries : Entries}
    (h : rowPath root table key value proof = .ok strings) (made : tableEntries tables = .ok entries) (is : Prolly.root entries = .ok root)
    (apart : NoCollision (treeHashed entries ++ strings)) : RowIs tables table key value := by
  have each := mapM_each made
  simp only [rowPath, bind_ok] at h
  obtain ⟨value', hv, p, _, h⟩ := h
  have holds := proof_sound h is apart
  cases value with
  | none =>
    simp only [pure_ok, Except.ok.injEq] at hv
    subst hv
    intro rows hrows hkey
    obtain ⟨⟨_, v⟩, hrow, rfl⟩ := List.mem_map.mp hkey
    obtain ⟨e, he, made⟩ := each.left (table, _, v) (List.mem_flatMap.mpr ⟨_, hrows, List.mem_map_of_mem hrow⟩)
    simp only [rowEntry, bind_ok, pure_ok, Except.ok.injEq] at made
    obtain ⟨_, _, rfl⟩ := made
    exact holds (List.mem_map.mpr ⟨_, he, rfl⟩)
  | some v =>
    simp only [bind_ok, pure_ok, Except.ok.injEq] at hv
    obtain ⟨e, he, rfl⟩ := hv
    have first : (entry table key ByteArray.empty).1 = e.1 := by
      simp only [rowEntry, bind_ok, pure_ok, Except.ok.injEq] at he
      obtain ⟨_, _, rfl⟩ := he
      rfl
    rw [first] at holds
    obtain ⟨⟨table', row⟩, hx, he'⟩ := each.right _ holds
    obtain ⟨rfl, rfl⟩ := rowEntry_inj he he' rfl
    obtain ⟨⟨_, rows⟩, hrows, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨_, hrow, e⟩ := List.mem_map.mp hx
    cases e
    exact ⟨rows, hrows, hrow⟩

/-- The tables' prolly tree. -/
def commitment : Commitment where
  rootOf tables := do Prolly.root (← tableEntries tables)
  shows root table key value proof := do let _ ← rowPath root table key value proof
  Apart tables root table key value proof := ∀ entries, tableEntries tables = .ok entries → NoCollision (treeHashed entries ++ pathHashed root table key value proof)
  sound {tables root table key value proof} h is apart := by
    simp only [bind_ok] at h is
    obtain ⟨strings, h, _⟩ := h
    obtain ⟨entries, made, is⟩ := is
    refine row_sound h made is ?_
    have := apart entries made
    rwa [show pathHashed root table key value proof = strings by simp only [pathHashed, h]] at this

end ChronologLedger.Prolly

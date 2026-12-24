import Checks.Applies

/-! # The state tree's theorems, applied -/

open Lean
open ChronologLedger
open ChronologLedger.StateTree
namespace Checks

/-! ## What working out needs -/

deriving instance DecidableEq for Err, Except, Tree, StateTree.Answer
instance (hid : Bool) (t : Tree) : Decidable (Whole hid t) := inferInstanceAs (Decidable (_ ∧ _))
instance (t : Tree) (edits : List (List ByteArray × Edits)) (keys : Secrets) (all : List Digest32 → Held) : Decidable (t.Right blake edits keys all) := inferInstanceAs (Decidable (_ = _))
instance (e : Digest32 × Tree) : Decidable (Entry false [] e) := inferInstanceAs (Decidable (_ ∧ (_ = _) ∧ _ ∧ _))
instance : (c : Change) → Decidable (ChangeOk false [] c)
  | (p, none) => decidable_of_decidable_of_iff (p := p.size = 32) ⟨fun h => ⟨h, rfl, fun _ h => by cases h⟩, fun h => h.1⟩
  | (p, some v) => decidable_of_decidable_of_iff (p := p.size = 32 ∧ v.fits (.node false) = true ∧ v.whole = true)
    ⟨fun h => ⟨h.1, rfl, fun _ e => by cases e; exact h.2⟩, fun h => ⟨h.1, h.2.2 v rfl⟩⟩
/-- Each input is hashed once. -/
instance (xs : List (Use × ByteArray)) : Decidable (NoCollision xs) :=
  let hashed := xs.map fun x => (x, Blake3.keyedHash x.1.hashKey x.2)
  decidable_of_decidable_of_iff (p := (∀ x ∈ hashed, ∀ y ∈ hashed, x.2 = y.2 → x.1 = y.1) ∧ ∀ x ∈ hashed, x.2 ≠ emptyDigest) <| by
    simp only [hashed, List.forall_mem_map]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.apart, h.notEmpty⟩⟩

/-! ## The example: a map with a list, number steps, a long text and an object, in public and in private -/

def get {α : Type} [Inhabited α] : Read α → α
  | .ok a => a
  | .error _ => default
instance : Inhabited Tree := ⟨.empty⟩
def text (s : String) : ByteArray := textStep s
def number (n : Nat) : ByteArray := numberStep n
def plain (n : UInt8) : Val := .plain (ByteArray.empty.push n)
def state : Val := .map [(text "a", .list [plain 1, .map [(number 1, plain 2)], plain 3]), (number 1, plain 4), (text "b", plain 5),
  (text "long", .long .text ⟨Array.replicate 4100 97⟩)]
def edits : List (List ByteArray × Edits) :=
  [([text "a", number 1, number 1], .set (.map [(text "x", .list [plain 6, plain 7])])), ([text "a", number 3], .set (plain 8)), ([text "b"], .gone), ([text "c"], .set (plain 9))]
/-- Refused: nothing is there to be changed. -/
def refused : List (List ByteArray × Edits) := [([text "a", number 0], .set (plain 8)), ([text "none", number 1], .set (plain 8))]
def limits : WitnessLimits := ⟨100000, 1000⟩

def pub : Tree := get (treeOf blake state none)
def stateKey : ByteArray := "the key of the state's readers".toUTF8
def allSecrets : AllSecrets := fun way => (readers (.root stateKey) [] way).writes
def priv : Tree := pub.veiled blake allSecrets

def there : List ByteArray := [text "a", number 1, number 1]
def notThere : List ByteArray := [text "nobody"]
def shows (t : Tree) (path : List ByteArray) : ByteArray := witnessFor t fun w => (w.answer path).map fun _ => ()
def changes (t : Tree) (edits : List (List ByteArray × Edits)) (s : Option Secrets) : ByteArray := witnessFor t fun w => do
  if s.isSome then let _ ← w.covered blake edits s
  let _ ← w.edited blake edits s
def opened (t : Tree) (witness : ByteArray) : Tree := get (openWitness (t.digest blake) witness limits)

/-- The keys of an edit, as a signer makes them and a judge reads them. -/
def keysMade (edits : List (List ByteArray × Edits)) : List EditKey := match priv.keysOfEdit edits (.root stateKey) with
  | .ok keys => keys
  | .error _ => []
def keysForEdits := keysMade edits
def keysForRefused := keysMade refused
def editKeys : Secrets := editSecrets edits keysForEdits
def refusedKeys : Secrets := editSecrets refused keysForRefused

-- These witnesses have closed parts, the edit goes through and the other one is refused
#guard [shows pub there, shows pub notThere, changes pub edits none].all fun w => !(opened pub w).whole
#guard [shows priv there, shows priv notThere, changes priv edits (some editKeys)].all fun w => !(opened priv w).whole
#guard (pub.edited blake edits none).toBool
#guard !(pub.edited blake refused none).toBool

/-! ## The theorems -/

def answer (t : Tree) (path : List ByteArray) : StateTree.Answer := match t.answer path with
  | .ok a => a
  | .error _ => .nothing
def after (t : Tree) (edits : List (List ByteArray × Edits)) (s : Option Secrets) : Tree := get (t.edited blake edits s)
def refusal {α : Type} (x : Read α) : String := match x with
  | .error (.edit why) => why
  | _ => "not refused"

-- What there is and what there is not
def forRead := shows priv there
def forEdit := changes priv edits allSecrets.given
def forMore := witnessFor priv fun w => do
  let _ ← w.answer there
  let _ ← w.answer [text "b"]
  let _ ← w.answer notThere
applies one_answer by one_answer (a := forRead) (b := forMore) (la := limits) (lb := limits) (path := there) (root := priv.digest blake)
  (v := opened priv forRead) (w := opened priv forMore) (x := answer priv there) (y := answer priv there)
applies one_answer by one_answer (a := shows priv notThere) (b := forMore) (la := limits) (lb := limits) (path := notThere) (root := priv.digest blake)
  (v := opened priv (shows priv notThere)) (w := opened priv forMore) (x := .nothing) (y := .nothing)
applies read_sound by read_sound (b := forRead) (limits := limits) (path := there) (root := priv.digest blake) (w := opened priv forRead) (t := priv) (x := answer priv there)
applies read_sound by read_sound (b := shows pub notThere) (limits := limits) (path := notThere) (root := pub.digest blake) (w := opened pub (shows pub notThere)) (t := pub) (x := .nothing)
applies answer_or_missing by fun h => answer_or_missing (b := forRead) (limits := limits) (root := priv.digest blake) (w := opened priv forRead) h notThere
applies whole_answers by fun g w => whole_answers (t := priv) g w there

-- Edits, made and refused
applies edit_sound by edit_sound (b := forEdit) (limits := limits) (root := priv.digest blake) (w := opened priv forEdit) (t := priv) (edits := edits) (s := allSecrets.given)
  (w' := after (opened priv forEdit) edits allSecrets.given)
def forRefused := changes priv refused allSecrets.given
applies refusal_sound by fun a b c d e f => refusal_sound (b := forRefused) (limits := limits) (root := priv.digest blake) (w := opened priv forRefused) (t := priv) (edits := refused)
  (s := allSecrets.given) (e := .edit (refusal (priv.edited blake refused allSecrets.given))) a b c d e f fun _ h => by cases h
def larger := witnessFor priv fun w => do
  let _ ← w.edited blake edits allSecrets.given
  let _ ← w.answer [text "b"]
  let _ ← w.answer notThere
#guard larger != forEdit
applies one_next by one_next (a := forEdit) (b := larger) (la := limits) (lb := limits) (root := priv.digest blake) (v := opened priv forEdit) (w := opened priv larger) (edits := edits)
  (s := allSecrets.given) (v' := after (opened priv forEdit) edits allSecrets.given) (w' := after (opened priv larger) edits allSecrets.given)
applies built_state by built_state (v := state) (s := allSecrets.given) (t := priv)
applies edited_state by edited_state (t := priv) (edits := edits) (s := allSecrets.given) (t' := after priv edits allSecrets.given)
applies edits_any_order by edits_any_order (hash := blake) (t := priv) (edits := edits) (edits' := edits.reverse) (s := allSecrets.given) edits.reverse_perm.symm

-- The same state made in two ways: as it is, and by an edit of another
def before : Tree := get (treeOf blake (.map [(text "b", plain 5), (text "a", .list [plain 1, plain 7, plain 3, plain 0]), (number 1, plain 4), (text "more", plain 1)]) none)
def back : List (List ByteArray × Edits) := [([text "a", number 3], .gone), ([text "a", number 1], .set (.map [(number 1, plain 2)])), ([text "more"], .gone),
  ([text "long"], .set (.long .text ⟨Array.replicate 4100 97⟩))]
def again : Tree := after before back none
applies one_root_one_state by one_root_one_state (a := pub) (b := again)
applies one_content_one_root by fun a b c d (e : pub = again) => one_content_one_root (a := pub) (b := again) a b c d fun ways => congrArg (·.look ways) e

-- Its parts: a map of entries, changed and made anew
def entries (names : List (String × UInt8)) : List (Digest32 × Tree) := names.map fun (k, v) => (blake (.key (text k)), .value (ByteArray.empty.push v))
def was := entries [("a", 1), ("b", 2), ("c", 3)]
def is := entries [("d", 4), ("a", 1), ("b", 5)]
def turned : List Change := [(blake (.key (text "c")), none)] ++ (entries [("b", 5), ("d", 4)]).map fun e => (e.1, some e.2)
def mapped (es : List (Digest32 × Tree)) : Tree := get (mapOf 256 0 es)
/-- To compare what is at every place it is enough to look at those that are named. -/
theorem everywhere {es es' : List (Digest32 × Tree)} {cs : List Change} (h : ∀ p ∈ es.map Prod.fst ++ es'.map Prod.fst ++ cs.map Prod.fst, lookup p es' = match lookup p cs with | some x => x | none => lookup p es) (p : Digest32) :
    lookup p es' = match lookup p cs with | some x => x | none => lookup p es := by
  by_cases mem : p ∈ es.map Prod.fst ++ es'.map Prod.fst ++ cs.map Prod.fst
  · exact h p mem
  · simp only [List.mem_append, not_or] at mem
    rw [lookup_none.mpr mem.1.2, lookup_none.mpr mem.2, lookup_none.mpr mem.1.1]
applies map_rebuilt by fun a b c d e f g h => map_rebuilt (hid := false) (es := was) (es' := is) (cs := turned) (root := mapped was) (changed := get (mapWith 0 (mapped was) turned)) (made := mapped is)
  a b c d e f g (everywhere h)

-- Rows of every kind in a topic: each is shown as it is and not as another, and what is not there as nothing
def rows : List (ByteArray × Row) := [("one".toUTF8, .bytes "row one".toUTF8), ("two".toUTF8, .bytes ⟨Array.replicate 4100 7⟩), ("three".toUTF8, .record ⟨Array.replicate 64 5⟩),
  ("four".toUTF8, .marks [("a".toUTF8, "b".toUTF8)])]
def tables : Tables := [("account/1", rows), ("supply/1", []), ("supply/2", [("one".toUTF8, .bytes "unit".toUTF8)])]
def tablesHeld : Tree := get (topicsTree tables)
def rowShown (topic key : String) (value : Option Row) : Bool :=
  (showsRow (tablesHeld.digest blake) (shows tablesHeld [textStep topic, bytesStep key.toUTF8]) limits topic key.toUTF8 value).toBool
#guard rows.all fun (k, v) => rowShown "account/1" (String.fromUTF8! k) (some v) && !rowShown "account/1" (String.fromUTF8! k) none &&
  !rowShown "account/1" (String.fromUTF8! k) (some (.bytes "another".toUTF8))
#guard rowShown "account/1" "five" none && rowShown "supply/1" "one" none && !rowShown "supply/2" "one" none

/-- What there is of a row can be looked at. -/
instance (a b : Row) : Decidable (a.Same b) := match a, b with
  | .marks xs, .marks ys => decidable_of_decidable_of_iff (p := (∀ x ∈ xs, x ∈ ys) ∧ ∀ x ∈ ys, x ∈ xs) ⟨fun h x => ⟨h.1 x, h.2 x⟩, fun h => ⟨fun x => (h x).mp, fun x => (h x).mpr⟩⟩
  | .bytes _, .bytes _ | .record _, .record _ => inferInstanceAs (Decidable (_ = _))
  | .bytes _, .record _ | .bytes _, .marks _ | .record _, .bytes _ | .record _, .marks _ | .marks _, .bytes _ | .marks _, .record _ => isFalse fun h => by cases h
def rowProof (key : String) : ByteArray := shows tablesHeld [textStep "account/1", bytesStep key.toUTF8]
def rowOpened (key : String) (value : Option Row) : Tree := get (showsRow (tablesHeld.digest blake) (rowProof key) limits "account/1" key.toUTF8 value)
applies topics_state by topics_state (tables := tables) (t := tablesHeld)
applies row_sound by row_sound (witness := rowProof "two") (limits := limits) (value := some (.bytes ⟨Array.replicate 4100 7⟩)) (w := rowOpened "two" (some (.bytes ⟨Array.replicate 4100 7⟩))) (t := tablesHeld) (tables := tables)
  (root := tablesHeld.digest blake) (topic := "account/1") (key := "two".toUTF8)
applies row_sound by row_sound (witness := rowProof "four") (limits := limits) (value := some (.marks [("a".toUTF8, "b".toUTF8)])) (w := rowOpened "four" (some (.marks [("a".toUTF8, "b".toUTF8)]))) (t := tablesHeld) (tables := tables)
  (root := tablesHeld.digest blake) (topic := "account/1") (key := "four".toUTF8)
applies row_sound by row_sound (witness := rowProof "five") (limits := limits) (value := none) (w := rowOpened "five" none) (t := tablesHeld) (tables := tables)
  (root := tablesHeld.digest blake) (topic := "account/1") (key := "five".toUTF8)
/-- The same in another order. -/
def turnedTables : Tables := (tables.map fun (name, rows) => (name, rows.reverse)).reverse
applies one_root_one_ledger by fun a b c d => one_root_one_ledger (a := tables) (b := turnedTables) (t := tablesHeld) (u := get (topicsTree turnedTables)) a b c d "account/1" "one".toUTF8 none

-- Private states
applies treeOf_veiled by treeOf_veiled (hash := blake) state allSecrets
applies veiled_edited by fun h => veiled_edited (hash := blake) (t := pub) h edits allSecrets
applies veiled_whole by fun h => veiled_whole blake_size (t := pub) h allSecrets
applies veiled_inj by veiled_inj blake_size (a := pub) (b := again) (s := allSecrets) (s' := allSecrets)
applies one_private_state by one_private_state (a := pub) (b := again) (s := allSecrets) (s' := allSecrets)
def otherKey : Digest32 := blake (.secret "another key".toUTF8)
def below : Tree → Tree
  | .blind _ t => t
  | t => t
applies other_secret_refused by fun w (h : blake (.salt otherKey ((below priv).digest blake)) ≠ blake (.salt (allSecrets []) ((below priv).digest blake))) (n : edits.isEmpty = false) =>
  other_secret_refused (hash := blake) (t := pub) w allSecrets (given := some fun _ => some (.one otherKey)) (edits := edits)
    (fun f held u hf hs secret one hu => by
      cases hf; cases hs; cases List.mem_singleton.mp one
      have : below priv = u := congrArg below hu
      rw [← this]; exact h) (by intro e; rw [e] at n; cases n)
applies needless_secret_refused by fun w (n : edits.isEmpty = false) => needless_secret_refused (hash := blake) (t := pub) w (fun _ => some (.one otherKey)) (edits := edits) (by intro e; rw [e] at n; cases n)

-- A judge with the keys of the edit alone, for a step that is made and for one that is refused
#guard (editKeys []).isSome && (editKeys [blake (.key (text "b"))]).isNone
applies covering_keys by covering_keys (hash := blake) (t := priv) (edits := edits) (keys := editKeys) (all := readers (.root stateKey) [])
applies covered_edit by covered_edit blake_size (t := priv) (edits := edits) (keys := editKeys)
def forJudge := changes priv edits (some editKeys)
def forJudgeRefused := changes priv refused (some refusedKeys)
applies one_cover by one_cover (a := forJudge) (b := larger) (la := limits) (lb := limits) (root := priv.digest blake) (v := opened priv forJudge) (w := opened priv larger)
  (edits := edits) (keys := some editKeys) (x := true) (y := true)
applies private_verdict by private_verdict (b := forJudge) (limits := limits) (root := priv.digest blake) (w := opened priv forJudge) (t := pub) (edits := edits) (s := allSecrets) (keys := editKeys)
applies private_verdict by private_verdict (b := forJudgeRefused) (limits := limits) (root := priv.digest blake) (w := opened priv forJudgeRefused) (t := pub) (edits := refused) (s := allSecrets)
  (keys := refusedKeys)
#guard priv.Right blake edits editKeys (readers (.root stateKey) [])

-- A state under two keys, the root written with the later one, and a step that writes with a third
def later (n : String) : Pair := .root s!"key {n} of the readers".toUTF8
def twoKeys : AllSecrets := fun way => (readers (if way.isEmpty then later "2" else .root stateKey) [] way).writes
def mixed : Tree := pub.veiled blake twoKeys
def three : List Digest32 → Held := readers (later "3") [later "2", .root stateKey]
def keysOfThird : List EditKey := (mixed.keysOfEdit edits (later "3") [later "2", .root stateKey]).toOption.getD []
def thirdKeys : Secrets := editSecrets edits keysOfThird
def forThird := changes mixed edits (some thirdKeys)
#guard keysOfThird.any (·.old.isSome) && !(mixed.covered blake edits (some editKeys)).toOption.getD true
#guard mixed.Right blake edits thirdKeys three
applies covering_keys by covering_keys (hash := blake) (t := mixed) (edits := edits) (keys := thirdKeys) (all := three)
applies private_verdict by private_verdict (b := forThird) (limits := limits) (root := mixed.digest blake) (w := opened mixed forThird) (t := pub) (edits := edits) (s := twoKeys) (keys := thirdKeys)

end Checks

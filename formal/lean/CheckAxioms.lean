import Lean
import ChronologLedger
/-! `pnpm check:all` runs this file (scripts/check-all.mjs). It fails when anything in the library, whoever
    wrote it and whether or not it is named here, rests on more than Lean's three usual axioms, and when a
    file of the library is left out of `ChronologLedger.lean`, where it would escape this check. It also fails when a
    main theorem on the state tree is applied to no example that meets all it asks for. -/
open Lean
open ChronologLedger hiding Use

/-- What the specs rely on. A name that is gone does not compile. -/
def mainTheorems : List Name := [
  ``state_conservation, ``units_conserved, ``run_conservation, ``good_run, ``unit_minted_once, ``accepted_once,
  ``consumed_once, ``transition_stays_home, ``refused_unchanged, ``imports_attested, ``Prolly.proof_sound, ``import_judged,
  ``StateTree.one_answer, ``StateTree.read_sound, ``StateTree.answer_or_missing, ``StateTree.whole_answers, ``StateTree.edit_sound,
  ``StateTree.refusal_sound, ``StateTree.one_next, ``StateTree.built_state, ``StateTree.edited_state, ``StateTree.one_root_one_state,
  ``StateTree.one_content_one_root, ``StateTree.map_rebuilt, ``StateTree.edits_any_order, ``StateTree.row_sound,
  ``StateTree.treeOf_veiled, ``StateTree.veiled_edited, ``StateTree.veiled_whole, ``StateTree.veiled_inj, ``StateTree.other_secret_refused,
  ``StateTree.needless_secret_refused, ``StateTree.covering_keys, ``StateTree.covered_edit, ``StateTree.one_cover, ``StateTree.one_private_state, ``StateTree.private_verdict,
  ``import_used_once, ``predicate_decides_supply, ``genesis_described, ``described_run, ``signers_signed,
  ``owners_authorize, ``withdrawals_authorize, ``grants_by_leave, ``revocations_by_leave, ``allowances_by_leave,
  ``guarded_accepts, ``object_draw_uncharged, ``accounts_exact, ``balance_falls_by_leave, ``withdrawals_covered,
  ``withdrawals_within_limits, ``allocation_unique, ``effects_exact, ``delegation_narrows, ``successor_unchanged,
  ``total_never_exceeded, ``period_never_exceeded, ``revocation_immediate, ``revoked_never_used, ``genesis_sound,
  ``escrow_settles, ``VestingProgram.vesting_keeps, ``unvested_falls, ``statements_signed,
  ``TreasuryProgram.treasury_agrees, ``TreasuryProgram.motion_settles, ``OfferProgram.offer_pays,
  ``OfferProgram.order_pays, ``OfficeProgram.office_agrees, ``HoldProgram.hold_settles, ``PersonProgram.person_acts,
  ``PersonProgram.person_stays, ``Bridge.vault_pays, ``Bridge.paid_once, ``Bridge.vault_covers,
  ``Bridge.deposit_backed, ``Bridge.exit_burned, ``Bridge.handover_signed, ``Bridge.handed_in_turn,
  ``Bridge.announced_stays, ``Bridge.vault_changes, ``Bridge.peer_changes, ``Bridge.era_grows,
  ``Bridge.peers_descend, ``Bridge.vaults_descend, ``Bridge.final_state_stays, ``Bridge.final_pays,
  ``Bridge.claim_paid_once, ``Bridge.genesis_installed, ``Bridge.vault_grants_nothing, ``Bridge.never_lent,
  ``Bridge.only_backed, ``Disputes.claim_true, ``Disputes.false_claim, ``Disputes.refused_by_rules,
  ``Disputes.found_itself, ``Disputes.so_was_held, ``Bridge.held_is_so, ``Bridge.vault_waits, ``Bridge.post_waits,
  ``Bridge.stood_in_time, ``Bridge.stood_true, ``Bridge.pays_by_the_rules, ``Bridge.omitted_refused,
  ``step_cost_sound, ``fork_non_redemption, ``weighted_quorum_intersection, ``demanded_is_held, ``held_is_demanded,
  ``demanded_fit]

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_meta do
  let env ← getEnv
  for path in ← System.FilePath.walkDir "ChronologLedger" do
    if path.extension == some "lean" then
      let name := (path.withExtension "").components.foldl (init := Name.anonymous) .str
      unless env.header.moduleNames.contains name do throwError "{path} is not imported by ChronologLedger.lean"
  let ours := env.constants.map₁.toList.filter fun (name, _) =>
    match env.getModuleIdxFor? name with
    | some i => (`ChronologLedger).isPrefixOf env.header.moduleNames[i.toNat]!
    | none => false
  let mut bad : Array MessageData := #[]
  for (name, _) in ours do
    let more := (← collectAxioms name).filter (!allowed.contains ·)
    unless more.isEmpty do bad := bad.push m!"{name} uses {more}"
  unless bad.isEmpty do throwError MessageData.joinSep bad.toList "\n"
  let theorems := ours.filter fun (name, c) => c matches .thmInfo _ && !name.isInternal
  for name in mainTheorems do
    unless theorems.any (·.1 == name) do throwError "{name} is not a theorem of the library"
  IO.println s!"{theorems.length} theorems and everything else in the library rest on {allowed} alone; the {mainTheorems.length} main ones are among them"

/-! # Applied to examples

A theorem whose hypotheses nothing meets looks proved and says nothing. So each main theorem on the state tree is
applied here to an example, as it stands, and every hypothesis that is left is worked out: one that does not hold, or
cannot be worked out, fails. -/
open Meta Elab Command Term StateTree

/-- Work out each hypothesis of a theorem applied to an example. -/
syntax (name := appliesCommand) "applies " ident " by " term : command
@[command_elab appliesCommand] unsafe def appliesImpl : CommandElab := fun stx => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  liftTermElabM do
    let e ← elabTerm stx[3] none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    unless e.getUsedConstants.contains name do throwError "{name} is not what is applied"
    if e.hasSorry then throwError "the example does not compile"
    let (hypotheses, _, _) ← forallMetaTelescope (← instantiateMVars (← inferType e))
    if hypotheses.isEmpty && !(← isProp (← inferType e)) then throwError "this proves nothing"
    for h in hypotheses do
      let p ← instantiateMVars (← inferType h)
      unless ← isProp p do throwError "left open: {p}"
      if p.hasExprMVar then throwError "left open in {p}"
      let holds ← evalExpr Bool (mkConst ``Bool) (← mkDecide p)
      unless holds do throwError "{name}: the example does not meet{indentExpr p}"
  let done := `Applied ++ name
  unless (← getEnv).contains done do elabCommand (← `(def $(mkIdent done) : Unit := ()))

/-! ## What working out needs -/

deriving instance DecidableEq for Err, Except, Tree, StateTree.Answer
instance (hid : Bool) (t : Tree) : Decidable (Whole hid t) := inferInstanceAs (Decidable (_ ∧ _))
instance (t : Tree) (edits : List (List ByteArray × Edits)) (keys : Secrets) (s : AllSecrets) : Decidable (t.Right blake edits keys s) := inferInstanceAs (Decidable (_ = _))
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
def allSecrets : AllSecrets := fun way => (stateSecrets stateKey way).getD ByteArray.empty
def priv : Tree := pub.veiled blake allSecrets

def there : List ByteArray := [text "a", number 1, number 1]
def notThere : List ByteArray := [text "nobody"]
def shows (t : Tree) (path : List ByteArray) : ByteArray := witnessFor t fun w => (w.answer path).map fun _ => ()
def changes (t : Tree) (edits : List (List ByteArray × Edits)) (s : Option Secrets) : ByteArray := witnessFor t fun w => do
  if s.isSome then let _ ← w.covered blake edits s
  let _ ← w.edited blake edits s
def opened (t : Tree) (witness : ByteArray) : Tree := get (openWitness (t.digest blake) witness limits)

/-- The keys of an edit, as a signer makes them and a judge reads them. -/
def keysMade (edits : List (List ByteArray × Edits)) : List EditKey := match priv.keysOfEdit edits stateKey with
  | .ok keys => keys
  | .error _ => []
def keysForEdits := keysMade edits
def keysForRefused := keysMade refused
def editKeys : Secrets := keySecrets none none keysForEdits
def refusedKeys : Secrets := keySecrets none none keysForRefused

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

-- A row of a ledger's tables, one that is there and one that is not
def tables : Tables := [("objects", [("one".toUTF8, "row one".toUTF8), ("two".toUTF8, ⟨Array.replicate 4100 7⟩)]), ("supply", []), ("units", [("one".toUTF8, "unit".toUTF8)])]
def tablesHeld : Tree := get (tablesTree tables)
def rowPath (key : String) : List ByteArray := [textStep "objects", bytesStep key.toUTF8]
def rowShown (key : String) (value : Option ByteArray) : Tree := get (showsRow (tablesHeld.digest blake) (shows tablesHeld (rowPath key)) limits "objects" key.toUTF8 value)
applies row_sound by row_sound (root := tablesHeld.digest blake) (witness := shows tablesHeld (rowPath "one")) (limits := limits) (table := "objects") (key := "one".toUTF8)
  (value := some "row one".toUTF8) (w := rowShown "one" (some "row one".toUTF8)) (t := tablesHeld) (tables := tables)
applies row_sound by row_sound (root := tablesHeld.digest blake) (witness := shows tablesHeld (rowPath "three")) (limits := limits) (table := "objects") (key := "three".toUTF8)
  (value := none) (w := rowShown "three" none) (t := tablesHeld) (tables := tables)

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
  other_secret_refused (hash := blake) (t := pub) w allSecrets (given := some fun _ => some otherKey) (edits := edits)
    (fun f secret u hf hs hu => by
      cases hf; cases hs
      have : below priv = u := congrArg below hu
      rw [← this]; exact h) (by intro e; rw [e] at n; cases n)
applies needless_secret_refused by fun w (n : edits.isEmpty = false) => needless_secret_refused (hash := blake) (t := pub) w (fun _ => some otherKey) (edits := edits) (by intro e; rw [e] at n; cases n)

-- A judge with the keys of the edit alone, for a step that is made and for one that is refused
#guard (editKeys []).isSome && (editKeys [blake (.key (text "b"))]).isNone
applies covering_keys by covering_keys (hash := blake) (t := priv) (edits := edits) (keys := editKeys) (s := allSecrets)
applies covered_edit by covered_edit blake_size (t := priv) (edits := edits) (keys := editKeys)
def forJudge := changes priv edits (some editKeys)
def forJudgeRefused := changes priv refused (some refusedKeys)
applies one_cover by one_cover (a := forJudge) (b := larger) (la := limits) (lb := limits) (root := priv.digest blake) (v := opened priv forJudge) (w := opened priv larger)
  (edits := edits) (keys := some editKeys) (x := true) (y := true)
applies private_verdict by private_verdict (b := forJudge) (limits := limits) (root := priv.digest blake) (w := opened priv forJudge) (t := pub) (edits := edits) (s := allSecrets) (keys := editKeys)
applies private_verdict by private_verdict (b := forJudgeRefused) (limits := limits) (root := priv.digest blake) (w := opened priv forJudgeRefused) (t := pub) (edits := refused) (s := allSecrets)
  (keys := refusedKeys)
#guard priv.Right blake edits editKeys allSecrets

/-! ## None is left out -/

run_meta do
  let ours := mainTheorems.filter (`ChronologLedger.StateTree).isPrefixOf
  for name in ours do unless (← getEnv).contains (`Applied ++ name) do throwError "{name} is applied to no example"
  IO.println s!"the {ours.length} on the state tree are applied to examples that meet all they ask for"

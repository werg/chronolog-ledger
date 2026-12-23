import Lean
import ChronologLedger
import Checks
/-! `pnpm check:all` runs this file (scripts/check-all.mjs). It fails when anything in the library, whoever
    wrote it and whether or not it is named here, rests on more than Lean's three usual axioms, and when a
    file of the library is left out of `ChronologLedger.lean`, where it would escape this check. It also fails when a
    main theorem on the state tree is applied to no example that meets all it asks for. -/
open Lean
open ChronologLedger hiding Use

/-- What the specs rely on. A name that is gone does not compile. -/
def mainTheorems : List Name := [
  ``signed_one_way, ``fork_non_redemption, ``Prolly.proof_sound, ``StateTree.one_answer, ``StateTree.read_sound,
  ``StateTree.answer_or_missing, ``StateTree.whole_answers, ``StateTree.edit_sound, ``StateTree.refusal_sound,
  ``StateTree.one_next, ``StateTree.built_state, ``StateTree.edited_state, ``StateTree.one_root_one_state,
  ``StateTree.one_content_one_root, ``StateTree.map_rebuilt, ``StateTree.edits_any_order, ``StateTree.treeOf_veiled,
  ``StateTree.veiled_edited, ``StateTree.veiled_whole, ``StateTree.veiled_inj, ``StateTree.other_secret_refused,
  ``StateTree.needless_secret_refused, ``StateTree.covering_keys, ``StateTree.covered_edit, ``StateTree.one_cover,
  ``StateTree.one_private_state, ``StateTree.private_verdict, ``CRL.step_cost_sound, ``weighted_quorum_intersection,
  ``demanded_is_held, ``held_is_demanded, ``demanded_fit]

/-- Files that are not part of the library, so nothing in them counts as proved. They hold theorems on the rules before the
    topics (Spec 14), and do not compile over those there are now; `Checks/Ledger.lean` applies them. -/
def leftOut : List Name := [
  `Accounting, `AccountsSound, `ProllyRows, `StateTreeRows, `History, `ImportHistory, `GrantHistory, `GenesisSound,
  `Authorization, `Settlement, `PolicySupply, `EscrowProofs, `VaultData, `HandoverRules, `VaultRules, `VaultPays,
  `VaultProofs, `KitTerms, `VestingProofs, `TreasuryProofs, `OfferProofs, `OfficeProofs, `HoldProofs, `PersonProofs,
  `Disputes, `CheckedData, `CheckedRules, `CheckedProofs]

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_meta do
  let env ← getEnv
  for path in ← System.FilePath.walkDir "ChronologLedger" do
    if path.extension == some "lean" then
      let name := (path.withExtension "").components.foldl (init := Name.anonymous) .str
      unless env.header.moduleNames.contains name || leftOut.any (`ChronologLedger ++ · == name) do throwError "{path} is not imported by ChronologLedger.lean"
      if env.header.moduleNames.contains name && leftOut.any (`ChronologLedger ++ · == name) then throwError "{path} is imported, and on the list of those left out"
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

/-- Those that no example is written for yet. -/
def withoutExample : List Name := mainTheorems.filter fun name =>
  !(`ChronologLedger.StateTree).isPrefixOf name && ![``signed_one_way, ``fork_non_redemption].contains name

run_meta do
  for name in mainTheorems do
    if (← getEnv).contains (`Applied ++ name) == withoutExample.contains name then throwError "{name}: an example, or a place on the list of those without"
  IO.println s!"{mainTheorems.length - withoutExample.length} of the {mainTheorems.length} are applied to examples that meet all they ask for"

/-- Where a main theorem asks for something of all digests, bytes or other things without end (`Checks/Assumptions.lean`),
    and somebody has looked: a condition says which one is meant, or it is true. Of a hash only its length is asked so.
    What is new here must be looked at first: "no two texts have one hash" can never be met. -/
def lookedAt : List Name := [
  ``StateTree.ChangeOk,
  ``StateTree.covered_edit, ``StateTree.map_rebuilt, ``StateTree.one_content_one_root, ``StateTree.other_secret_refused, ``StateTree.refusal_sound,
  ``StateTree.veiled_inj, ``StateTree.veiled_whole]

run_meta do
  let seen ← Checks.Assumptions.all mainTheorems
  for x in seen do unless lookedAt.contains x.place do throwError "{x.place} asks for something without end: {x.text}"
  for name in lookedAt do unless seen.any (·.place == name) do throwError "{name} is not needed on the list any more"
  IO.println s!"{seen.length} assumptions are about everything of some kind, in {lookedAt.length} places that were looked at"

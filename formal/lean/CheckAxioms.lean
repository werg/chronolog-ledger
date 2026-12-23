import Lean
import ChronologLedger
/-! `pnpm check:all` runs this file (scripts/check-all.mjs). It fails when anything in the library, whoever
    wrote it and whether or not it is named here, rests on more than Lean's three usual axioms, and when a
    file of the library is left out of `ChronologLedger.lean`, where it would escape this check. -/
open Lean ChronologLedger

/-- What the specs rely on. A name that is gone does not compile. -/
def mainTheorems : List Name := [
  ``state_conservation, ``units_conserved, ``run_conservation, ``good_run, ``unit_minted_once, ``accepted_once,
  ``consumed_once, ``transition_stays_home, ``refused_unchanged, ``imports_attested, ``Prolly.proof_sound, ``import_judged,
  ``StateTree.one_answer, ``StateTree.read_sound, ``StateTree.answer_or_missing, ``StateTree.whole_answers, ``StateTree.edit_sound,
  ``StateTree.refusal_sound, ``StateTree.one_next, ``StateTree.built_state, ``StateTree.edited_state, ``StateTree.one_root_one_state,
  ``StateTree.one_content_one_root, ``StateTree.map_rebuilt, ``StateTree.edits_any_order, ``StateTree.row_sound,
  ``StateTree.treeOf_veiled, ``StateTree.veiled_edited, ``StateTree.veiled_whole, ``StateTree.veiled_inj, ``StateTree.other_secret_refused,
  ``StateTree.needless_secret_refused, ``StateTree.covering_keys, ``StateTree.one_cover, ``StateTree.one_private_state, ``StateTree.private_verdict,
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

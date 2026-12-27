import Lean
import ChronologLedger
import Checks
/-! `pnpm check:all` runs this file (scripts/check-all.mjs). It fails when anything in the library, whoever
    wrote it and whether or not it is named here, rests on more than Lean's three usual axioms, and when a
    file of the library is left out of `ChronologLedger.lean`, where it would escape this check. It also fails when a
    main theorem is applied to no example that meets all it asks for. -/
open Lean
open ChronologLedger

/-- What the specs rely on. A name that is gone does not compile. -/
def mainTheorems : List Name := [
  ``StateTree.one_answer, ``StateTree.read_sound,
  ``StateTree.answer_or_missing, ``StateTree.whole_answers, ``StateTree.edit_sound, ``StateTree.refusal_sound,
  ``StateTree.one_next, ``StateTree.built_state, ``StateTree.edited_state, ``StateTree.one_root_one_state,
  ``StateTree.one_content_one_root, ``StateTree.map_rebuilt, ``StateTree.edits_any_order, ``StateTree.treeOf_veiled,
  ``StateTree.veiled_edited, ``StateTree.veiled_whole, ``StateTree.veiled_inj, ``StateTree.other_secret_refused,
  ``StateTree.needless_secret_refused, ``StateTree.covering_keys, ``StateTree.covered_edit, ``StateTree.one_cover,
  ``StateTree.one_private_state, ``StateTree.private_verdict, ``weighted_quorum_intersection,
  ``demanded_is_held, ``held_is_demanded, ``demanded_fit,
  ``Places.one_final, ``Places.final_is_most, ``Places.one_most, ``Places.voted_by_honest, ``Places.one_answer, ``Places.one_state, ``Places.either_ruled_out, ``Places.one_exchange, ``Places.one_history,
  ``Places.out_for_good, ``Places.never_both, ``Places.one_closing, ``Places.one_order, ``Places.lucky_draws,
  ``Places.one_period_list, ``Places.bad_group_draws,
  ``deal_is_ok, ``Rows.nothing_is_made, ``Rows.nobody_loses, ``Rows.each_row_is_paid, ``Rows.always_leave, ``Rows.untouched, ``Rows.only_owner_binds,
  ``Rows.no_order, ``Rows.never_both, ``Rows.price_covers, ``Rows.lanes_are_rows,
  ``good_run, ``start_sound, ``state_conservation, ``run_conservation, ``accounts_exact, ``carried_out_once, ``once_until, ``marks_stay, ``transition_stays_home, ``only_these_rules,
  ``refused_unchanged, ``refused_for_good, ``received_for_good, ``signers_signed, ``author_unsigned, ``statements_signed, ``once_by_leave, ``defined_by_leave, ``takes_by_leave, ``made_by_leave, ``account_by_owner,
  ``Review.no_more_leaves, ``Review.just_what_was_shown, ``Review.nothing_hidden, ``Window.never_more_than_shown,
  ``balance_falls_by_leave, ``answered_by_its_program, ``state_by_its_word, ``goes_over_to_what_was_let_in, ``laws_stay, ``size_rests_on, ``accepted_can_be_shown, ``size_stays, ``outcome_rests_on, ``commit_same,
  ``fuel_bounded, ``fuel_counted, ``shown_counted, ``bound_holds, ``definition_stays, ``frozen_stays, ``frozen_keeps, ``frozen_by_freezer, ``frozen_is_marked, ``canFreeze_marked, ``issuer_decides_supply, ``supply_moved, ``fixed_in_run, ``never_too_much,
  ``StateTree.row_sound, ``StateTree.one_root_one_ledger, ``StateTree.topics_state,
  ``Allowance.row_roundtrip, ``Allowance.spend_bounds, ``Allowance.spend_zero_unchanged,
  ``never_dearer, ``refused_leaves_payment, ``no_work_unpaid, ``free_is_shared, ``agreed_once, ``paid_balance, ``entered_run, ``entered_for_good,
  ``Allowance.spend_same_window_additive, ``Allowance.spend_next_window_resets, ``Allowance.spend_window_cap]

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

run_meta do
  for name in mainTheorems do
    unless (← getEnv).contains (`Applied ++ name) do throwError "{name} has no example"
  IO.println s!"all {mainTheorems.length} are applied to examples that meet all they ask for"

/-- Where a main theorem asks for something of all digests, bytes or other things without end (`Checks/Assumptions.lean`),
    and somebody has looked: a condition says which one is meant, or it is true. Of a hash only its length is asked so.
    What is new here must be looked at first: "no two texts have one hash" can never be met. -/
def lookedAt : List Name := [
  -- Of what a ledger knows or keeps, which are lists: whatever isn't found in one asks nothing (`Checks.known_listed`, `Checks.look_mem`). The start of
  -- every ledger has it (`genesis_sound`), and each step keeps it (`good_next`, `timely_next`)
  ``Apart, ``Good, ``Timely,
  -- Of the few rows that one transition can lay, and of what there is afterwards (`Checks.Clear` counts them)
  ``NoCollision,
  -- Nothing is asked: the two are proved of every accepted transition (`accepted_deals`), and speak of the rows it names
  ``Deals, ``Rests,
  -- The answers are entries: whatever nobody named has nothing behind it, so only those named can be the one that most name
  ``Places.Allowed,
  -- What an honest member said, which is one thing
  ``Places.OneWord,
  -- That a place has one answer, and only what is dated later: `one_answer` gives the first, and honest members name nothing else (`voted_by_honest`)
  ``Places.one_history, ``Places.never_both, ``Places.one_closing, ``Places.one_period_list,
  -- That it signs nothing else; and that what was settled is what the votes shown allow, which asks nothing of any other answer
  ``Places.one_state, ``Places.one_answer,
  -- That it was not accepted
  ``refused_unchanged, ``refused_leaves_payment, ``entered_for_good,
  -- Of the one outcome that this entry has
  ``entered_run,
  -- That what a window knows of a laid row is so. It looks at the rows that one transaction names, and gets each from a replica
  ``Review.Honest,
  -- What is due is due for some row or want of the deal, and nothing is due of anything else: `okB` tells it for all by looking at those
  ``Rows.Ok,
  ``StateTree.ChangeOk,
  ``StateTree.covered_edit, ``StateTree.map_rebuilt, ``StateTree.one_content_one_root, ``StateTree.other_secret_refused, ``StateTree.refusal_sound,
  ``StateTree.veiled_inj, ``StateTree.veiled_whole]

run_meta do
  let seen ← Checks.Assumptions.all mainTheorems
  for x in seen do unless lookedAt.contains x.place do throwError "{x.place} asks for something without end: {x.text}"
  for name in lookedAt do unless seen.any (·.place == name) do throwError "{name} is not needed on the list any more"
  IO.println s!"{seen.length} assumptions are about everything of some kind, in {lookedAt.length} places that were looked at"

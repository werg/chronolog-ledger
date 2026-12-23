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
  ``demanded_is_held, ``held_is_demanded, ``demanded_fit,
  ``deal_is_ok, ``Rows.nothing_is_made, ``Rows.nobody_loses, ``Rows.each_row_is_paid, ``Rows.always_leave, ``Rows.untouched, ``Rows.only_owner_binds,
  ``Rows.no_order, ``Rows.never_both, ``Rows.price_covers, ``Rows.lanes_are_rows]

/-- Files that are not part of the library, so nothing in them counts as proved, each with what it promises. They hold theorems on the rules
    before the topics (Spec 14), and do not compile over those there are now; `Checks/Ledger.lean` applies them. Whoever takes one away
    says what keeps its promise from then on. -/
def leftOut : List (Name × String) := [
  (`Accounting, "Of each asset, what goes in and what is minted equals what comes out and what is burned, below 2^256; no unit is there twice or minted twice; the supply record moves by just that."),
  (`AccountsSound, "An accepted transition changes balances by its withdrawals and payments and by nothing else."),
  (`ProllyRows, "A path in the old tables' tree shows the row it says. Goes with that tree."),
  (`StateTreeRows, "A path in the state's tree shows the row it says, or that there is none (`row_sound`)."),
  (`History, "The ledger's invariant holds after every accepted transition, so after any run of them (`good_next`): one live object to an id, one row to an account, records that say what is held. A unit is minted once (`unit_minted_once`)."),
  (`ImportHistory, "Just the imports a fact carries are used, each signed by the committee it names, each judged by the program it is for (`imports_attested`, `import_judged`), and none twice (`import_used_once`)."),
  (`GrantHistory, "Whatever happens, uses under a capability and all that descend from it stay within its total and within each period's amount; a revoked one does nothing more; no child is wider than its parent."),
  (`GenesisSound, "What a ledger starts from meets the invariant."),
  (`Authorization, "Whatever is taken from somebody, they gave up: they signed, or it is charged once to an allowance they granted. A balance falls only by its owner's leave (`withdrawals_authorize`)."),
  (`Settlement, "An output settles one guarded input at most; the effects are the guarded inputs used up, in order; nothing counts more than the ledger allows (`fuel_bounded`)."),
  (`PolicySupply, "Supply that a program decides moves only in transitions in which that program accepted every mint and burn (`predicate_decides_supply`)."),
  (`EscrowProofs, "An escrow is released before its deadline, to the seller, or refunded after it or with the seller's signature, to the buyer; always all of it."),
  (`VaultData, "For the proofs of vaults: what the guard's data are, each value one way."),
  (`HandoverRules, "A guard believes another committee only when more than two thirds of the one before signed for it (`accepts_handover`)."),
  (`VaultRules, "For the proofs of vaults: what each rule of the guard means of a transition."),
  (`VaultPays, "For the proofs of vaults: the same for payouts, messages and all other places."),
  (`VaultProofs, "A vault pays only for what the other ledger's committee signed, nothing twice (`paid_once`), and no more than was paid in (`vault_covers`); a deposit is announced once and is backed; a closed vault's last state stays, and pays each holder once."),
  (`KitTerms, "For the proofs of the kit's programs: what its helpers mean of a transition."),
  (`VestingProofs, "What has not vested stays until it does; when it is called off, what has vested goes to whom it is for."),
  (`TreasuryProofs, "Nothing is done with a treasury unless members of enough weight agreed to that very transition (`treasury_agrees`); a motion's money goes to its payee in time with enough consent, or back, all of it."),
  (`OfferProofs, "An offer or order is taken only before it expires and for its price, or at least its rate for the part sold; else only its maker takes it back."),
  (`OfficeProofs, "Nothing is done in an office's name unless enough different people with its role agreed to that very transition (`office_agrees`)."),
  (`HoldProofs, "Until a hold expires its payee signs; afterwards all of it goes back to the payer (`hold_settles`)."),
  (`PersonProofs, "Only a device acts for a person (`person_acts`); nobody loses a device to somebody who stole only another: that takes a device and those chosen for recovery, or the full wait (`person_stays`)."),
  (`Disputes, "A finding that a step follows another ledger's rules, or that a state of it refuses a transaction, is true (`step_ran`, `refused_by_rules`); a claim each of whose steps can be shown is true (`claim_true`), so one honest member sees through a false one."),
  (`CheckedData, "For the proofs of checked vaults: what the guards' data are, and every way they come, change and go."),
  (`CheckedRules, "For the proofs of checked vaults: the guards allow no other way."),
  (`CheckedProofs, "With nobody's signature believed: a checked vault pays only by states that the other ledger's rules lead to (`pays_by_the_rules`), if one honest member watches.")]

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_meta do
  let env ← getEnv
  for path in ← System.FilePath.walkDir "ChronologLedger" do
    if path.extension == some "lean" then
      let name := (path.withExtension "").components.foldl (init := Name.anonymous) .str
      unless env.header.moduleNames.contains name || leftOut.any (`ChronologLedger ++ ·.1 == name) do throwError "{path} is not imported by ChronologLedger.lean"
      if env.header.moduleNames.contains name && leftOut.any (`ChronologLedger ++ ·.1 == name) then throwError "{path} is imported, and on the list of those left out"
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

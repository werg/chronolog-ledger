-- Prints the axioms of the main theorems; `pnpm check:all` (scripts/check-all.mjs) requires them to be within propext, Classical.choice and Quot.sound.
import ChronologLedger
open ChronologLedger
#print axioms state_conservation
#print axioms units_conserved
#print axioms good_run
#print axioms unit_minted_once
#print axioms accepted_once
#print axioms consumed_once
#print axioms transition_stays_home
#print axioms refused_unchanged
#print axioms signers_signed
#print axioms owners_authorize
#print axioms allocation_unique
#print axioms effects_exact
#print axioms delegation_narrows
#print axioms successor_unchanged
#print axioms total_never_exceeded
#print axioms period_never_exceeded
#print axioms revocation_immediate
#print axioms revoked_never_used
#print axioms empty_sound
#print axioms escrow_settles
#print axioms step_cost_sound
#print axioms fork_non_redemption
#print axioms weighted_quorum_intersection

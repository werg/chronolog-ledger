-- Prints the axioms of the main theorems; `pnpm check:all` (scripts/check-all.mjs) requires them to be within propext, Classical.choice and Quot.sound.
import ChronologLedger
open ChronologLedger
#print axioms state_conservation
#print axioms units_conserved
#print axioms run_conservation
#print axioms good_run
#print axioms unit_minted_once
#print axioms accepted_once
#print axioms consumed_once
#print axioms transition_stays_home
#print axioms refused_unchanged
#print axioms imports_attested
#print axioms import_used_once
#print axioms predicate_decides_supply
#print axioms genesis_described
#print axioms described_run
#print axioms signers_signed
#print axioms owners_authorize
#print axioms withdrawals_authorize
#print axioms accounts_exact
#print axioms balance_falls_by_leave
#print axioms withdrawals_covered
#print axioms withdrawals_within_limits
#print axioms allocation_unique
#print axioms effects_exact
#print axioms delegation_narrows
#print axioms successor_unchanged
#print axioms total_never_exceeded
#print axioms period_never_exceeded
#print axioms revocation_immediate
#print axioms revoked_never_used
#print axioms genesis_sound
#print axioms escrow_settles
#print axioms step_cost_sound
#print axioms fork_non_redemption
#print axioms weighted_quorum_intersection

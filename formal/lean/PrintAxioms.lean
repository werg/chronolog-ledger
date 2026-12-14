-- Prints the axioms of the main theorems; `pnpm check:all` (scripts/check-all.mjs) requires them to be within propext, Classical.choice and Quot.sound.
import ChronologLedger.Conservation
import ChronologLedger.EscrowLedger
import ChronologLedger.WeightedQuorum
import ChronologLedger.Theorems
open ChronologLedger
#print axioms state_conservation
#print axioms escrow_spend_sound
#print axioms escrow_pays_only_parties
#print axioms transition_preserves_other_domains
#print axioms fork_non_redemption
#print axioms weighted_quorum_intersection

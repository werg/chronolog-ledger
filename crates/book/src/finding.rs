//! What a ledger can find out itself about another (Spec 07 §3), in the words of a statement. The contracts of vaults go by them; that one is so the rules check before
//! the book hears of it.
use crate::ids::Id;
use crate::{choice, record};

record! {
    /// That `count` steps, committed to by `steps`, lead by `rules` from the state `from` to the state `to`,
    /// for which its signers stand as the one at `through_ms`. `from_ms` and `to_ms` are the times of the last step
    /// by either, which is what the times of later steps go by: signers can sign a state long after
    /// its last step, and that must not shut out what people do meanwhile.
    Claim {
        to: Id = "to",
        from: Id = "from",
        to_ms: u64 = "toMs",
        count: u64 = "count",
        rules: Id = "rules",
        steps: Id = "steps",
        from_ms: u64 = "fromMs",
        through_ms: u64 = "throughMs",
    }
}
/// The type of the statements that say a finding: the payload is one, and they have no signers. It stands on
/// evidence the transaction carries, which the kernel checks, and not on anyone's word.
/// SHA-256 of `chronolog-ledger/finding/v1`.
pub const FINDING: Id = [
    0x72, 0xf4, 0xc7, 0x93, 0x95, 0x8a, 0xa3, 0xbe, 0x32, 0x55, 0xe6, 0xaf, 0x64, 0x94, 0xdc, 0xaf,
    0x9e, 0x63, 0x0f, 0x9c, 0xdf, 0x0f, 0xce, 0x96, 0x60, 0x35, 0xa5, 0xb1, 0x0b, 0xf0, 0xb1, 0x24,
];
choice! {
    /// What a ledger found itself (Spec 07 §3).
    Finding {
        /// The transaction carries the one with this hash.
        Carried = "carried" { input: Id = "input" },
        /// It carries every step of the claim.
        Data = "data" { claim: Claim = "claim" },
        /// By the rules, the state refuses that transaction at that time.
        Refused = "refused" { root: Id = "root", input: Id = "input", rules: Id = "rules", clock_ms: u64 = "clockMs" },
        /// A step follows the rules, from where the step before it ended to where the claim says it does.
        Step = "step" { claim: Claim = "claim", index: u64 = "index" },
    }
}

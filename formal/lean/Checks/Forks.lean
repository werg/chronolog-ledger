import Checks.Trees

/-! # A fork, applied: one state and one committee, once as the ledger's and once as a fork's of it -/

open ChronologLedger
namespace Checks

def name32 (what : String) : Digest32 := sha256 what.toUTF8
def original : Attestation := ⟨name32 "away", "ledger", name32 "program", name32 "committee", 100, name32 "root"⟩
def forked : Attestation := { original with logId := name32 "fork" }
def stringOf (a : Attestation) : ByteArray := match a.signed with
  | .ok x => x
  | .error _ => ByteArray.empty
applies signed_one_way by fun h : original.signed = .ok (stringOf original) => signed_one_way h h
applies fork_non_redemption by fun (d : forked.logId ≠ original.logId) (h : original.signed = .ok (stringOf original)) (h' : forked.signed = .ok (stringOf forked))
  (a : sha256 (stringOf original) = sha256 (stringOf forked) → stringOf original = stringOf forked) => fork_non_redemption d h h' a

end Checks

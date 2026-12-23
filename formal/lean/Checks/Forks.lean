import Checks.Applies

/-! # A fork, applied: one state and one committee, once as the ledger's and once as a fork's of it -/

open ChronologLedger hiding Use
namespace Checks

def name32 (what : String) : Digest32 := sha256 what.toUTF8
def original : QcContext := { logId := name32 "away", domainId := "ledger", contractHash := name32 "contract", throughMs := 100 }
def forked : QcContext := { original with logId := name32 "fork" }
def signedState : Signable := ⟨name32 "inputs", name32 "executions", name32 "root"⟩
def cfg : Digest32 := name32 "committee"
def stringOf (c : QcContext) : ByteArray := match signedString c cfg signedState with
  | .ok x => x
  | .error _ => ByteArray.empty
instance {c : QcContext} {cfg : Digest32} {s : Signable} {x : ByteArray} : Decidable (signedString c cfg s = .ok x) :=
  match h : signedString c cfg s with
  | .ok y => if e : y = x then isTrue (by rw [e]) else isFalse fun w => e (Except.ok.inj w)
  | .error _ => isFalse nofun
applies signed_one_way by fun h : signedString original cfg signedState = .ok (stringOf original) => signed_one_way h h
applies fork_non_redemption by fun (d : forked.logId ≠ original.logId) h h' a =>
  @fork_non_redemption original forked cfg cfg signedState signedState (stringOf original) (stringOf forked) d h h' a

end Checks

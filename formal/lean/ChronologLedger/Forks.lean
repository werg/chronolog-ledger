import ChronologLedger.Canonical
import ChronologLedger.Imports

/-!
# A fork's state never counts as the original's

A fork repeats a ledger's history correctly, with the same members and the same keys, under another log id.
What its committee signs names that log, so none of its signatures is one over a state of the original.
-/

namespace ChronologLedger

private def signedFields (c : QcContext) (cfg : Digest32) (s : Signable) : List (String × CborVal) :=
  [("logId", .bytes c.logId), ("domainId", .text c.domainId), ("contractHash", .bytes c.contractHash), ("committeeConfigHash", .bytes cfg),
    ("executedThroughMs", .uint c.throughMs), ("executedInputFrontierHash", .bytes s.inputHash), ("executionFrontierHash", .bytes s.executionHash),
    ("domainStateRoot", .bytes s.stateRoot)]

/-- The bytes a member signs the hash of (`signableDigest`). -/
def signedString (c : QcContext) (cfg : Digest32) (s : Signable) : Result ByteArray :=
  (encodeLedgerCbor (fields (signedFields c cfg s))).map ("chronolog-ledger/qc-exec/v2".toUTF8 ++ ·)

theorem signs_string {c : QcContext} {cfg : Digest32} {s : Signable} : signableDigest c cfg s = (signedString c cfg s).map sha256 := by
  show (encodeLedgerCbor (fields (signedFields c cfg s))).map _ = _
  unfold signedString
  cases encodeLedgerCbor (fields (signedFields c cfg s)) <;> rfl

/-- **What is signed is read one way**: the same bytes name the same ledger, program, committee, cut and state. -/
theorem signed_one_way {c c' : QcContext} {cfg cfg' : Digest32} {s s' : Signable} {x : ByteArray}
    (h : signedString c cfg s = .ok x) (h' : signedString c' cfg' s' = .ok x) : c = c' ∧ cfg = cfg' ∧ s = s' := by
  unfold signedString at h h'
  obtain ⟨y, hy, ey⟩ : ∃ y, encodeLedgerCbor (fields (signedFields c cfg s)) = .ok y ∧ _ ++ y = x := by
    cases e : encodeLedgerCbor (fields (signedFields c cfg s)) with
    | error => simp [e, Except.map] at h
    | ok y => simp only [e, Except.map, Except.ok.injEq] at h; exact ⟨y, rfl, h⟩
  obtain ⟨z, hz, ez⟩ : ∃ z, encodeLedgerCbor (fields (signedFields c' cfg' s')) = .ok z ∧ _ ++ z = x := by
    cases e : encodeLedgerCbor (fields (signedFields c' cfg' s')) with
    | error => simp [e, Except.map] at h'
    | ok z => simp only [e, Except.map, Except.ok.injEq] at h'; exact ⟨z, rfl, h'⟩
  obtain ⟨_, rfl⟩ := split_bytes (ey.trans ez.symm) rfl
  have plain : ∀ (c : QcContext) (cfg : Digest32) (s : Signable), ∀ f ∈ signedFields c cfg s, Plain f.2 := by
    intro c cfg s f hf
    simp only [signedFields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor
  have same := record_inj (d := 32) (xs := signedFields c cfg s) (ys := signedFields c' cfg' s') rfl
    (by simp only [signedFields, List.map_cons, List.map_nil]; decide) (by simp [signedFields]) (plain c cfg s) (plain c' cfg' s') hy hz
  obtain ⟨_, _, _, _⟩ := c
  obtain ⟨_, _, _, _⟩ := c'
  obtain ⟨_, _, _⟩ := s
  obtain ⟨_, _, _⟩ := s'
  simp only [signedFields, List.cons.injEq, Prod.mk.injEq, CborVal.uint.injEq, CborVal.bytes.injEq, CborVal.text.injEq, and_true, true_and] at same
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := same
  exact ⟨rfl, rfl, rfl⟩

/-- **A fork's state is not the original's.** What a member signs of one log's state is never what is signed of
    another's, whatever else the two have in common, unless exactly these two strings have one SHA-256. So no
    signature given for a fork makes a certificate that a contract naming the original takes. -/
theorem fork_non_redemption {original fork : QcContext} {cfg cfg' : Digest32} {s s' : Signable} {x y : ByteArray}
    (different : fork.logId ≠ original.logId) (hx : signedString original cfg s = .ok x) (hy : signedString fork cfg' s' = .ok y)
    (apart : sha256 x = sha256 y → x = y) : signableDigest original cfg s ≠ signableDigest fork cfg' s' := by
  rw [signs_string, signs_string, hx, hy]
  intro same
  have one := apart (Except.ok.inj same)
  exact different (congrArg QcContext.logId (signed_one_way (one ▸ hx) hy).1.symm)

end ChronologLedger

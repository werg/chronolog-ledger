import ChronologLedger.Canonical
import ChronologLedger.Imports

/-!
# A fork's state never counts as the original's

A fork repeats a ledger's history correctly, with the same members and the same keys, under another log id.
What its committee signs names that log, so none of its signatures is one over a state of the original.
-/

namespace ChronologLedger

/-- The bytes a member signs the hash of (`Attestation.message`). -/
def Attestation.signed (a : Attestation) : Result ByteArray := (encodeLedgerCbor (ChronologLedger.fields a.fields)).map ("chronolog-ledger/qc-exec/v2".toUTF8 ++ ·)
theorem Attestation.message_is (a : Attestation) : a.message = a.signed.map sha256 := by
  show (encodeLedgerCbor (ChronologLedger.fields a.fields)).map _ = _
  unfold Attestation.signed
  cases encodeLedgerCbor (ChronologLedger.fields a.fields) <;> rfl

/-- **What is signed is read one way**: the same bytes name the same ledger, program, committee, time and state. -/
theorem signed_one_way {a b : Attestation} {x : ByteArray} (h : a.signed = .ok x) (h' : b.signed = .ok x) : a = b := by
  have bytes : ∀ {a : Attestation}, a.signed = .ok x → ∃ y, encodeLedgerCbor (fields a.fields) = .ok y ∧ "chronolog-ledger/qc-exec/v2".toUTF8 ++ y = x := by
    intro a h
    unfold Attestation.signed at h
    cases e : encodeLedgerCbor (fields a.fields) with
    | error => simp [e, Except.map] at h
    | ok y => simp only [e, Except.map, Except.ok.injEq] at h; exact ⟨y, rfl, h⟩
  obtain ⟨y, hy, ey⟩ := bytes h
  obtain ⟨z, hz, ez⟩ := bytes h'
  obtain ⟨_, rfl⟩ := split_bytes (ey.trans ez.symm) rfl
  have plain : ∀ (a : Attestation), ∀ f ∈ a.fields, Plain f.2 := by
    intro a f hf
    simp only [Attestation.fields, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor
  have same := record_inj (d := 32) (xs := a.fields) (ys := b.fields) rfl
    (by simp only [Attestation.fields, List.map_cons, List.map_nil]; decide) (by simp [Attestation.fields]) (plain a) (plain b) hy hz
  obtain ⟨_, _, _, _, _, _⟩ := a
  obtain ⟨_, _, _, _, _, _⟩ := b
  simp only [Attestation.fields, List.cons.injEq, Prod.mk.injEq, CborVal.uint.injEq, CborVal.bytes.injEq, CborVal.text.injEq, and_true, true_and] at same
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same
  rfl

/-- **A fork's state is not the original's.** What a member signs of one log's state is never what is signed of
    another's, whatever else the two have in common, unless exactly these two strings have one SHA-256. So no
    signature given for a fork makes a certificate that a thing naming the original takes. -/
theorem fork_non_redemption {original fork : Attestation} {x y : ByteArray} (different : fork.logId ≠ original.logId)
    (hx : original.signed = .ok x) (hy : fork.signed = .ok y) (apart : sha256 x = sha256 y → x = y) : original.message ≠ fork.message := by
  rw [Attestation.message_is, Attestation.message_is, hx, hy]
  intro same
  have one := apart (Except.ok.inj same)
  exact different (congrArg Attestation.logId (signed_one_way (one ▸ hx) hy)).symm

end ChronologLedger

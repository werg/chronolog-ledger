import ChronologLedger.Imports

namespace ChronologLedger

/-! ## What an accepted certificate says -/

/-- Members of more than two thirds of the weight of its committee, each of whose signatures over what it attests `verify` accepts. -/
def Certified.Signed (verify : VerifySignature) (x : Certified) : Prop :=
  ∃ (message : Digest32) (signers : CommitteeConfig), x.attestation.committee = committeeHash x.committee ∧ x.attestation.message = .ok message ∧
    signers.Sublist x.committee ∧ (x.committee.map (·.weight)).sum * 2 < (signers.map (·.weight)).sum * 3 ∧
    ∀ m ∈ signers, ∃ signature, verify m.principalId message signature = true

private theorem members_weight : ∀ {ms : CommitteeConfig} {last : Option PrincipalId} {n total : Nat}, checkMembers last n ms = .ok total → total = n + (ms.map (·.weight)).sum
  | [], _, _, _, h => by simp only [checkMembers, Except.ok.injEq] at h; simp [h]
  | m :: ms, _, _, _, h => by
    simp only [checkMembers, bind_ok] at h
    obtain ⟨_, _, _, _, h⟩ := h
    rw [members_weight h, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem verifyCertified_ok {verify : VerifySignature} {x : Certified} (h : verifyCertified verify x = .ok ()) : x.Signed verify := by
  simp only [verifyCertified, bind_ok, require_ok, each_ok] at h
  obtain ⟨_, _, _, _, total, sum, _, named, _, _, _, _, _, count, _, most, message, signs, signed⟩ := h
  refine ⟨message, signersOf x.committee x.certificate.signerBitmap, named, signs,
    (List.filter_sublist.map Prod.fst).trans (by rw [List.zipIdx_map_fst]; exact .refl _), ?_, fun m hm => ?_⟩
  · rw [members_weight sum, Nat.zero_add] at most; exact most
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    have lt := (List.getElem?_eq_some_iff.mp hi).1
    exact ⟨_, signed (m, x.certificate.signatures[i]'(count ▸ lt)) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hi, List.getElem?_eq_getElem _⟩))⟩

/-- What an import proves: more than two thirds of the committee it names signed the state it is from,
    and its row holds in that state: in all tables with the attested root. -/
structure Attested (verify : VerifySignature) {commits : Commitment} (trusted : commits.Sound) (x : LedgerImport) : Prop where
  signed : x.certified.Signed verify
  inState : ∃ topic key value, x.row.entry = .ok (topic, key, value) ∧
    ∀ tables, commits.rootOf tables = .ok x.attestation.stateRoot → trusted.Apart tables x.attestation.stateRoot topic key value x.proof →
      RowIs tables topic key value

theorem checkImport_ok {verify : VerifySignature} {commits : Commitment} (trusted : commits.Sound) {x : LedgerImport} (h : checkImport verify commits x = .ok ()) : Attested verify trusted x := by
  simp only [checkImport, bind_ok, recode_ok] at h
  obtain ⟨_, signed, shown⟩ := h
  simp only [LedgerImport.shown, bind_ok] at shown
  obtain ⟨⟨topic, key, value⟩, at_, shown⟩ := shown
  exact ⟨verifyCertified_ok signed, topic, key, value, at_, fun _ is apart => trusted.sound shown is apart⟩

end ChronologLedger

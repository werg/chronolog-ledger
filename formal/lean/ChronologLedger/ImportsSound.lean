import ChronologLedger.Imports

namespace ChronologLedger

/-! ## What an accepted certificate says -/

/-- Members of more than two thirds of the weight of the committee `cfg` is the hash of, each of whose
    signatures over the signed statement `verify` accepts. -/
def Certified (verify : VerifySignature) (root : Digest32) (context : QcContext) (cfg : Digest32) (members : CommitteeConfig) : Prop :=
  ∃ (message : Digest32) (signers : CommitteeConfig), committeeConfigHash members = .ok cfg ∧ signableDigest context cfg root = .ok message ∧
    signers.Sublist members ∧ (members.map (·.weight)).sum * 2 < (signers.map (·.weight)).sum * 3 ∧
    ∀ m ∈ signers, ∃ signature, verify m.pubKey message signature = true

private theorem signers_weight (bits : List Nat) : ∀ (members : CommitteeConfig) (n : Nat),
    (((members.zipIdx n).filter fun (_, i) => signedBit bits i).map Prod.fst).map (·.weight) =
      (((members.map (·.weight)).zipIdx n).filter fun (_, i) => signedBit bits i).map Prod.fst
  | [], _ => rfl
  | m :: ms, n => by
    simp only [List.zipIdx_cons, List.map_cons, List.filter_cons]
    by_cases h : signedBit bits n = true
    · simp only [h, ↓reduceIte, List.map_cons, signers_weight bits ms (n + 1)]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, signers_weight bits ms (n + 1)]

theorem verifySettlementQC_ok {verify : VerifySignature} {s : Digest32} {named : Digest32} {q : SettlementQC}
    {members : CommitteeConfig} {actual expected : QcContext}
    (h : verifySettlementQC verify s named q members actual expected = .ok ()) :
    actual = expected ∧ Certified verify s actual named members := by
  simp only [verifySettlementQC, bind_ok, require_ok, each_ok] at h
  obtain ⟨_, _, _, _, _, _, _, _, cfg, hcfg, _, ⟨context, is, _⟩, _, _, _, _, _, count, _, _, _, quorum, message, signs, signed⟩ := h
  subst is
  refine ⟨context, message, signersOf members (q.signerBitmap.toList.map UInt8.toNat), hcfg, signs,
    (List.filter_sublist.map Prod.fst).trans (by rw [List.zipIdx_map_fst]; exact .refl _), ?_, fun m hm => ?_⟩
  · have weight := signers_weight (q.signerBitmap.toList.map UInt8.toNat) members 0
    simp only [weightedQuorum, ChronologLedger.quorum, Bool.and_eq_true, decide_eq_true_eq] at quorum
    have most := quorum.2
    simp only [signedWeight] at most
    rw [← weight] at most
    exact most
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    have lt := (List.getElem?_eq_some_iff.mp hi).1
    exact ⟨_, signed (m, q.signatures[i]'(count ▸ lt)) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr
      ⟨hi, List.getElem?_eq_getElem _⟩))⟩

/-- What an import proves: more than two thirds of the committee it names signed the state it is from,
    and its row holds in that state: in all tables with the attested root. -/
structure Attested (verify : VerifySignature) {commits : Commitment} (trusted : commits.Sound) (x : LedgerImport) : Prop where
  certified : Certified verify x.attestation.domainStateRoot x.attestation.context x.attestation.committeeConfigHash x.committee
  inState : ∃ table key value, x.row.entry x.attestation.domainId = .ok (table, key, value) ∧
    ∀ tables, commits.rootOf tables = .ok x.attestation.domainStateRoot → trusted.Apart tables x.attestation.domainStateRoot table key value x.proof →
      RowIs tables table key value

theorem checkImport_ok {verify : VerifySignature} {commits : Commitment} (trusted : commits.Sound) {x : LedgerImport} (h : checkImport verify commits x = .ok ()) : Attested verify trusted x := by
  simp only [checkImport, bind_ok, recode_ok] at h
  obtain ⟨_, signed, shown⟩ := h
  simp only [LedgerImport.shown, bind_ok] at shown
  obtain ⟨⟨table, key, value⟩, at_, shown⟩ := shown
  exact ⟨(verifySettlementQC_ok signed).2, table, key, value, at_, fun _ is apart => trusted.sound shown is apart⟩

end ChronologLedger

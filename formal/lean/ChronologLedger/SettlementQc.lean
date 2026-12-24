import ChronologLedger.Rules

/-!
# A committee's certificate over the state of a ledger it executed (`quorum.rs`)
-/

namespace ChronologLedger

structure CommitteeMember where
  principalId : PrincipalId
  pubKey : ByteArray
  weight : Nat

abbrev CommitteeConfig := List CommitteeMember

/-- The most members a committee may have. -/
abbrev maxCommittee : Nat := 58
/-- Names a committee by the ids and weights of its members. An id is the hash of a key, so the keys need not be in it. -/
def committeeHash (members : CommitteeConfig) : Digest32 :=
  prefixedHash "chronolog-ledger/committee/v3" (members.foldl (fun out m => out ++ m.principalId ++ bigEndian 8 m.weight) .empty)

/-- What a member signs: that running this program over all that was final by then leads to the state with this root. -/
structure Attestation where
  logId : Digest32
  domainId : String
  contractHash : Digest32
  committee : Digest32
  throughMs : Nat
  stateRoot : Digest32
  deriving DecidableEq
def Attestation.fields (a : Attestation) : List (String × CborVal) := [("logId", .bytes a.logId), ("domainId", .text a.domainId),
  ("contractHash", .bytes a.contractHash), ("committeeConfigHash", .bytes a.committee), ("executedThroughMs", .uint a.throughMs),
  ("domainStateRoot", .bytes a.stateRoot)]
def Attestation.message (a : Attestation) : Result Digest32 := prefixedCbor "chronolog-ledger/qc-exec/v2" (ChronologLedger.fields a.fields)

/-- Who signed, by a bit for each member, and their signatures in that order. -/
structure Certificate where
  signerBitmap : ByteArray
  signatures : List ByteArray

/-- A state with what convinces anybody that this committee signed it. Whether to believe the committee is another question. -/
structure Certified where
  committee : CommitteeConfig
  attestation : Attestation
  certificate : Certificate

/-- The members in the order of their ids, which certificates index, each with a positive weight, and their weights together. -/
def checkMembers : (last : Option PrincipalId) → (total : Nat) → CommitteeConfig → Result Nat
  | _, total, [] => .ok total
  | last, total, m :: rest => do
    require (0 < m.weight ∧ ∀ id ∈ last, bytesLT id m.principalId = true) "qc:invalid_config"
    require (total + m.weight < 2^64) "qc:weight_overflow"
    checkMembers (some m.principalId) (total + m.weight) rest

def signedBit (bitmap : ByteArray) (i : Nat) : Bool := ((bitmap[i / 8]?).getD 0).toNat / 2^(i % 8) % 2 == 1
/-- The members a bitmap selects, in order. -/
def signersOf (members : CommitteeConfig) (bitmap : ByteArray) : CommitteeConfig :=
  (members.zipIdx.filter fun (_, i) => signedBit bitmap i).map Prod.fst

/-- Refused unless members with more than two thirds of the weight signed the attestation. -/
def verifyCertified (verify : VerifySignature) (x : Certified) : Result Unit := do
  let members := x.committee
  let bits := x.certificate.signerBitmap
  require (members ≠ []) "qc:invalid_config"
  require (members.length ≤ maxCommittee) "qc:too_many_members"
  let total ← checkMembers none 0 members
  require (x.attestation.committee = committeeHash members) "qc:context_mismatch"
  require (bits.size = (members.length + 7) / 8) "qc:bitmap_length"
  require (members.length % 8 = 0 ∨ ((bits[bits.size - 1]?).getD 0).toNat < 2^(members.length % 8)) "qc:nonzero_bitmap_padding"
  let signers := signersOf members bits
  require (signers.length = x.certificate.signatures.length) "qc:sig_count_mismatch"
  require (total * 2 < (signers.map (·.weight)).sum * 3) "qc:insufficient_weight"
  let message ← x.attestation.message
  each (fun p => require (verify p.1.pubKey message p.2 = true) "qc:invalid_signature") (signers.zip x.certificate.signatures)

end ChronologLedger

import ChronologLedger.Rules
import ChronologLedger.Prolly

namespace ChronologLedger

structure CommitteeMember where
  principalId : PrincipalId
  pubKey : ByteArray
  weight : Nat

abbrev CommitteeConfig := List CommitteeMember

def memberRow (id : PrincipalId) (weight : Nat) : CborVal := fields [("id", .bytes id), ("weight", .uint weight)]
/-- Names a committee by the ids and weights of its members. An id is the hash of a key, so the keys
    need not be in it, and a contract can compute it too. -/
def committeeHash (members : List (PrincipalId × Nat)) : Result Digest32 :=
  sha256 <$> encodeLedgerCbor (fields [(committeeTag, .array (members.map fun m => memberRow m.1 m.2))])
def committeeConfigHash (members : CommitteeConfig) : Result Digest32 := committeeHash (members.map fun m => (m.principalId, m.weight))

/-- `throughMs` is the executed cut a certificate attests. -/
structure QcContext where
  logId : Digest32
  domainId : String
  contractHash : Digest32
  throughMs : Nat
  deriving DecidableEq

/-- What a committee attests of its ledger after executing a cut: the hashes of what it ran and of the
    state it came to, and the tables root. -/
structure Signable where
  inputHash : Digest32
  executionHash : Digest32
  stateRoot : Digest32

def signableDigest (c : QcContext) (cfg : Digest32) (s : Signable) : Result Digest32 :=
  executionAttestationPreimage (fields [("logId", .bytes c.logId), ("domainId", .text c.domainId),
    ("contractHash", .bytes c.contractHash), ("committeeConfigHash", .bytes cfg), ("executedThroughMs", .uint c.throughMs),
    ("executedInputFrontierHash", .bytes s.inputHash), ("executionFrontierHash", .bytes s.executionHash),
    ("domainStateRoot", .bytes s.stateRoot)])

structure SettlementQC where
  format : String := "chronolog-settlement-qc/v1"
  committeeConfigHash : Digest32
  signerBitmap : ByteArray
  signatures : List ByteArray

def encodeSettlementQC (q : SettlementQC) :=
  fields [("format", .text q.format), ("qcKind", .text "execution"),
    ("committeeConfigHash", .bytes q.committeeConfigHash), ("signerBitmap", .bytes q.signerBitmap),
    ("signatures", byteStrings q.signatures)]

def quorum (signedWeight totalWeight : Nat) : Bool := decide (signedWeight * 3 > totalWeight * 2)

def signedBit (bitmap : List Nat) (i : Nat) : Bool :=
  ((bitmap[i / 8]?.getD 0) / 2^(i % 8)) % 2 == 1

def canonicalBitmap (n : Nat) (bs : List Nat) : Bool :=
  n > 0 && bs.length == (n+7)/8 && bs.all (· < 256) &&
    (n % 8 == 0 || bs.getLast?.getD 0 < 2^(n % 8))

def signedWeight (weights bitmap : List Nat) : Nat :=
  ((weights.zipIdx.filter fun (_, i) => signedBit bitmap i).map Prod.fst).sum

def weightedQuorum (weights bitmap : List Nat) : Bool :=
  canonicalBitmap weights.length bitmap && weights.all (· > 0) &&
    quorum (signedWeight weights bitmap) weights.sum

/-- A committee: its members in the order of their ids, which certificates index, each with an
    ML-DSA-65 key and a positive weight. -/
def validCommittee (members : CommitteeConfig) : Prop :=
  0 < members.length ∧ sortedIds (members.map (·.principalId)) ∧
  ∀ m ∈ members, m.pubKey.size = 1952 ∧ principalId m.pubKey = m.principalId ∧ 0 < m.weight ∧ m.weight < 2^64
instance (members : CommitteeConfig) : Decidable (validCommittee members) := by unfold validCommittee; infer_instance

/-- The members a bitmap selects, in order. -/
def signersOf (members : CommitteeConfig) (bitmap : List Nat) : CommitteeConfig :=
  (members.zipIdx.filter fun (_, i) => signedBit bitmap i).map Prod.fst

/-- `named` is the committee configuration the signed statement names. -/
def verifySettlementQC (verify : VerifySignature) (s : Signable) (named : Digest32) (q : SettlementQC)
    (members : CommitteeConfig) (actual expected : QcContext) : Result Unit := do
  require (members.length ≤ maxCommittee) "qc:too_many_members"
  require (validCommittee members) "qc:invalid_config"
  require ((members.map (·.weight)).sum < 2^64) "qc:weight_overflow"
  require (q.format = "chronolog-settlement-qc/v1") "qc:invalid_config"
  let cfg ← committeeConfigHash members
  require (actual = expected ∧ named = cfg ∧ q.committeeConfigHash = cfg ∧
    actual.logId.size = 32 ∧ actual.contractHash.size = 32) "qc:context_mismatch"
  let bits := q.signerBitmap.toList.map UInt8.toNat
  require (bits.length = (members.length + 7) / 8) "qc:bitmap_length"
  require (canonicalBitmap members.length bits = true) "qc:nonzero_bitmap_padding"
  let signers := signersOf members bits
  require (signers.length = q.signatures.length) "qc:sig_count_mismatch"
  require (∀ g ∈ q.signatures, g.size = 3309) "qc:invalid_sig_length"
  require (weightedQuorum (members.map (·.weight)) bits = true) "qc:insufficient_weight"
  let message ← signableDigest actual cfg s
  each (fun p => require (verify p.1.pubKey message p.2 = true) "qc:invalid_signature") (signers.zip q.signatures)

end ChronologLedger

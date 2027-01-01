import ChronologLedger.Work
import ChronologLedger.Shown
import ChronologLedger.StateTreeRows

/-!
# Step evidence bound from topics and fuel (Spec 07 §7.2, Spec 03 §6)

Chronolog bills evidence reads directly at 125 instructions/byte (1 fuel = 80 bytes).
Each touched topic in `StateTree` has a path of at most 256 hash levels and a topic name of at most
512 bytes, fitting within 9,300 bytes. Therefore total witness evidence for a step is bounded by
`9,300 * topics + 80 * fuel` (`step_evidence_covers`).
-/

namespace ChronologLedger

/-- Maximum depth of a radix-2 hash tree in `StateTree` (256-bit BLAKE3 key digests). -/
def maxTreeLevels : Nat := 256
/-- Maximum UTF-8 byte length of a topic name in Chronolog. -/
def maxTopicNameBytes : Nat := 512
/-- Upper bound on the witness bytes for one topic entry in `StateTree`: topic name, before/after 32-byte roots,
    and at most 34 bytes (32-byte hash + 2-byte CBOR header) per hash-tree level. -/
def topicPathBytes (levels nameLen : Nat) : Nat := nameLen + 64 + 34 * levels

/-- Every valid topic path in `StateTree` fits within `evidencePerTopic = 9,300` bytes. -/
theorem topic_path_within_bound {levels nameLen : Nat} (hl : levels ≤ maxTreeLevels) (hn : nameLen ≤ maxTopicNameBytes) :
    topicPathBytes levels nameLen ≤ evidencePerTopic := by
  unfold topicPathBytes maxTreeLevels maxTopicNameBytes evidencePerTopic at *
  omega

/-- Any row evidence billed at `evidenceInstPerByte = 125` instructions/byte within `fuel` units is at most `80 * fuel` bytes. -/
theorem row_evidence_within_fuel {rowBytes fuel : Nat} (billed : evidenceInstPerByte * rowBytes ≤ unitWork * fuel) :
    rowBytes ≤ evidencePerFuel * fuel := by
  unfold evidenceInstPerByte unitWork evidencePerFuel at *
  omega

/-- **Step evidence bound (Spec 03 §6):** over `StateTree` (at most 256 levels, 512-byte topic names) with
    Chronolog charging 125 instructions/byte of row evidence, the witness for `topics` topics and `rowBytes`
    of billed evidence is at most `9,300 * topics + 80 * fuel`. -/
theorem step_evidence_covers {topics levels nameLen rowBytes fuel : Nat}
    (hl : levels ≤ maxTreeLevels) (hn : nameLen ≤ maxTopicNameBytes)
    (billed : evidenceInstPerByte * rowBytes ≤ unitWork * fuel) :
    topics * topicPathBytes levels nameLen + rowBytes ≤ stepEvidenceBound topics fuel := by
  have htopic := Nat.mul_le_mul_left topics (topic_path_within_bound hl hn)
  have hrow := row_evidence_within_fuel billed
  unfold stepEvidenceBound
  rw [Nat.mul_comm evidencePerTopic topics]
  exact Nat.add_le_add htopic hrow

/-! ## What a checkable ledger accepts of other ledgers -/

/-- The ledger where others check this one's steps, as it is named among what a fact shows. -/
structure Home where
  logId : Digest32
  domainId : String
  source : Option String := none
def Home.isOf (h : Home) : ShownFrom → Bool
  | .log logId domainId => logId = h.logId ∧ domainId = h.domainId
  | .source name => h.source = some name
  | .self _ => false
  | .none => false

/-- The domain path segments before `book` in a state tree (`/` has none). -/
def domainSegments (domainId : String) : List String :=
  if domainId = "/" ∨ domainId = "" then [] else (domainId.splitOn "/").filter (!·.isEmpty)

def isLowerHex64 (s : String) : Bool :=
  s.length = 64 && s.toList.all fun x => x.isDigit || ('a' ≤ x && x ≤ 'f')

/-- Strip optional `["tree", ...domainSegments, "book"]` prefix from a path (`crates/book/src/imports.rs::parse_tree_row`). -/
def stripBookPrefix (domainId : String) (path : List PathStep) : Option (List PathStep) :=
  match path with
  | .text "tree" :: rest =>
    let expected := (domainSegments domainId ++ ["book"]).map PathStep.text
    if expected.isPrefixOf rest then some (rest.drop expected.length) else none
  | _ => some path

/-- Whether a path leads to a contract state row under `book/state/<64-hex>` (`crates/book/src/imports.rs::state_row_at`). -/
def isStatePath (domainId : String) (path : List PathStep) : Bool :=
  match stripBookPrefix domainId path with
  | some [.text "state", .text id, .text "", .bytes _] => isLowerHex64 id
  | _ => false

/-- It is shown nothing but contract state rows of its home under `book/state/<id>`, with what they say: home can look up nothing else. -/
def homeCanLook (h : Home) (shown : List ShownPart) : Prop :=
  ∀ p ∈ shown, h.isOf p.of_ = true ∧ p.zk.isNone = true ∧ p.rows.isEmpty = false ∧
    ∀ r ∈ p.rows, r.value.isSome = true ∧ r.taken.isNone = true ∧ isStatePath h.domainId r.path = true
instance (h : Home) (shown : List ShownPart) : Decidable (homeCanLook h shown) := by unfold homeCanLook; infer_instance

end ChronologLedger

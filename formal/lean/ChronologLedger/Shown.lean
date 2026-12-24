import ChronologLedger.Accounts
import ChronologLedger.Tables

/-!
# Rows of another log that Chronolog checked (`imports.rs`; Chronolog's `docs/SHOWN.md`)

Chronolog checks the other log's steps, votes, source rule, Merkle proofs, and once-marks before the
ledger runs. Here are only the checked values passed to the ledger and to its contracts, plus the
transaction structure carrying an intent and its signed statements.
-/

namespace ChronologLedger

/-- Whose word for the root Chronolog checked. -/
inductive ShownFrom where
  | source (name : String)
  | log (logId : Digest32) (domainId : String)
  | none
  deriving DecidableEq
def ShownFrom.encode : ShownFrom → CborVal
  | .source name => fields [("kind", .text "source"), ("name", .text name)]
  | .log logId domainId => fields [("kind", .text "log"), ("logId", .bytes logId), ("domainId", .text domainId)]
  | .none => fields [("kind", .text "none")]

/-- One step in a Chronolog state-tree path. -/
inductive PathStep where
  | text (value : String)
  | index (value : Nat)
  | bytes (value : ByteArray)
  deriving DecidableEq
def PathStep.encode : PathStep → CborVal
  | .text v => fields [("kind", .text "text"), ("value", .text v)]
  | .index v => fields [("kind", .text "index"), ("value", .uint v)]
  | .bytes v => fields [("kind", .text "bytes"), ("value", .bytes v)]

/-- One proved row under a shown part's root. -/
structure ShownEntryRow where
  path : List PathStep
  taken : Option (List PathStep)
  value : Option ByteArray
  deriving DecidableEq
def ShownEntryRow.encode (r : ShownEntryRow) : CborVal :=
  fields [
    ("path", .array (r.path.map (·.encode))),
    ("taken", nullable (fun p => .array (p.map (·.encode))) r.taken),
    ("value", nullable .bytes r.value)]

/-- One checked shown part on a fact. -/
structure ShownPart where
  of_ : ShownFrom
  root : Digest32
  rows : List ShownEntryRow
  throughMs : Option Nat
  deriving DecidableEq
def ShownPart.encode (p : ShownPart) : CborVal :=
  fields [
    ("of", p.of_.encode),
    ("root", .bytes p.root),
    ("rows", .array (p.rows.map (·.encode))),
    ("throughMs", nullable .uint p.throughMs)]

/-- What a fact brings: an intent and the signed statements it relies on. -/
structure Transaction where
  intent : TransitionIntent
  statements : List SignedStatement

end ChronologLedger

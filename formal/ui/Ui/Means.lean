import Ui.Attr

/-!
# Structured command meaning, name provenance, and text hygiene (Spec 19 §2)

`means` returns a structured `Sentence` rather than a raw English string so the renderer can fill
sending places directly, localize owner-approved wording templates, support icon accessible names,
and show who gave every display name (provenance).
-/

namespace Ui

/-- Who gave a display name, so a stranger's self-chosen name cannot pose as a contact or directory entry. -/
inductive NameSource
  | contacts
  | directory
  | issuer
  | app
  | selfDeclared (id : String)
  deriving DecidableEq, BEq

/-- A display name together with who vouches for it. -/
structure Named where
  name : String
  source : NameSource
  deriving DecidableEq, BEq

/-- A safe printable character: no C0/C1 controls, Bidi overrides, zero-width invisibles, or confusable curly quotes. -/
def safeChar (c : Char) : Bool :=
  let n := c.toNat
  n ≥ 0x20 && n ≠ 0x7F &&
  !(0x80 ≤ n && n ≤ 0x9F) &&
  !(0x200B ≤ n && n ≤ 0x200F) &&
  !(0x202A ≤ n && n ≤ 0x202E) &&
  !(0x2066 ≤ n && n ≤ 0x2069) &&
  n ≠ 0xFEFF && n ≠ 0x201C && n ≠ 0x201D

/-- Rejects control characters, Bidi overrides, zero-width characters, and confusable quote marks. -/
def safeText (s : String) : Bool := s.toList.all safeChar

@[ui] def NameSource.tag : NameSource → String
  | .contacts => "contacts"
  | .directory => "directory"
  | .issuer => "issuer"
  | .app => "app"
  | .selfDeclared id => "self-declared " ++ id

/-- Always shows both the name and who gave it. -/
@[ui] def Named.display (n : Named) : String := n.name ++ " (" ++ n.source.tag ++ ")"

/-- One labelled value inside a form, drag pair, direct input, or confirmation sheet. -/
structure Field where
  label : String
  value : String
  deriving DecidableEq, BEq

/-- The four sending places that the renderer fills directly from `means` (Spec 19 §2). -/
inductive PlaceKind
  | action   -- button, icon button, or drag-and-drop pair
  | input    -- checkbox, switch, select, slider, or shared text editor
  | form     -- whole form (title, visible fields, and submit button together)
  | sheet    -- Guard-rendered Top-Layer confirmation sheet
  deriving DecidableEq, BEq

/-- A structured sentence for a command, with owner-approved wording and optional accessible icon label. -/
structure Sentence where
  kind : PlaceKind := .action
  title : String
  fields : List Field := []
  confirm : Option String := none
  lang : String := "en"
  deriving DecidableEq, BEq

/-- The exact ordered texts of a sentence. -/
@[ui] def Sentence.parts (s : Sentence) : List String :=
  s.title :: s.fields.flatMap (fun f => [f.label, f.value]) ++ s.confirm.toList

theorem safeText_empty : safeText "" = true := rfl

end Ui

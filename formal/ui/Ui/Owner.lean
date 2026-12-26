import Ui.Rules

/-!
# Owner and administrative actions (Spec 19 §2)

Membership changes, topic bindings, app releases, and changing `means` itself all carry
preconditions and structured `means`, proved truthful and effect-determining, so no log write
bypasses the Guard.
-/

namespace Ui
namespace Owner

inductive Role
  | reader
  | writer
  | publisher
  | admin
  deriving DecidableEq, BEq

def Role.label : Role → String
  | .reader => "reader"
  | .writer => "writer"
  | .publisher => "publisher"
  | .admin => "admin"

structure Member where
  id : String
  name : Named
  role : Role
  deriving DecidableEq, BEq

structure Binding where
  topic : String
  moduleHash : String
  deriving DecidableEq, BEq

structure State where
  members : List Member
  bindings : List Binding
  releaseHash : Option String
  meansHash : String
  deriving DecidableEq, BEq

/-- Every owner command carries the state facts it relied on, so concurrent owner changes refuse cleanly. -/
inductive Command
  | addMember (who : Member)
  | removeMember (id : String) (expectedName : Named) (expectedRole : Role)
  | bindTopic (topic : String) (expectedModule : Option String) (newModule : String)
  | publishRelease (expectedRelease : Option String) (newRelease : String)
  | changeMeans (expectedMeans : String) (newMeans : String)
  deriving DecidableEq, BEq

def State.findMember (s : State) (id : String) : Option Member := s.members.find? (·.id = id)
def State.isAdmin (s : State) (who : String) : Bool := (s.findMember who).any (·.role == .admin)
def State.isPublisher (s : State) (who : String) : Bool := (s.findMember who).any (fun m => m.role == .publisher || m.role == .admin)
def State.moduleOf (s : State) (topic : String) : Option String := (s.bindings.find? (·.topic = topic)).map (·.moduleHash)

def means (s : State) (me : String) : Command → Option Sentence
  | .addMember m =>
      if s.isAdmin me && (s.findMember m.id).isNone && safeText m.id && safeText m.name.name then
        some ⟨.sheet, "Add member",
          [⟨"Member", m.name.name⟩, ⟨"Named by", m.name.source.tag⟩, ⟨"ID", m.id⟩, ⟨"Role", m.role.label⟩],
          some "Add member", "en"⟩
      else none
  | .removeMember id name role =>
      if s.isAdmin me && s.findMember id == some ⟨id, name, role⟩ then
        some ⟨.sheet, "Remove member",
          [⟨"Member", name.name⟩, ⟨"Named by", name.source.tag⟩, ⟨"ID", id⟩, ⟨"Role", role.label⟩],
          some "Remove member", "en"⟩
      else none
  | .bindTopic topic expected next =>
      if s.isAdmin me && s.moduleOf topic == expected && safeText topic && safeText next then
        some ⟨.sheet, "Bind topic",
          [⟨"Topic", topic⟩, ⟨"Was", expected.getD "(none)"⟩, ⟨"Now", next⟩],
          some "Bind topic", "en"⟩
      else none
  | .publishRelease expected next =>
      if s.isPublisher me && s.releaseHash == expected && safeText next then
        some ⟨.sheet, "Publish release",
          [⟨"Was", expected.getD "(none)"⟩, ⟨"Release", next⟩],
          some "Publish release", "en"⟩
      else none
  | .changeMeans expected next =>
      if s.isAdmin me && s.meansHash == expected && safeText next then
        some ⟨.sheet, "Change command meanings",
          [⟨"Previous means", expected⟩, ⟨"New means", next⟩],
          some "Change means", "en"⟩
      else none

def rules : Rules where
  State := State
  Command := Command
  means := means
  start := ⟨[], [], none, ""⟩
  apply s tx
    | .addMember m =>
        if !s.isAdmin tx.who then .error "Only an admin can add members"
        else if (s.findMember m.id).isSome then .error "Member already exists"
        else .ok { s with members := s.members ++ [m] }
    | .removeMember id name role =>
        if !s.isAdmin tx.who then .error "Only an admin can remove members"
        else if s.findMember id != some ⟨id, name, role⟩ then .error "Member changed since you reviewed it"
        else .ok { s with members := s.members.filter (·.id ≠ id) }
    | .bindTopic topic expected next =>
        if !s.isAdmin tx.who then .error "Only an admin can bind topics"
        else if s.moduleOf topic != expected then .error "Topic binding changed since you reviewed it"
        else .ok { s with bindings := s.bindings.filter (·.topic ≠ topic) ++ [⟨topic, next⟩] }
    | .publishRelease expected next =>
        if !s.isPublisher tx.who then .error "Only a publisher can publish releases"
        else if s.releaseHash != expected then .error "Release changed since you reviewed it"
        else .ok { s with releaseHash := some next }
    | .changeMeans expected next =>
        if !s.isAdmin tx.who then .error "Only an admin can change command meanings"
        else if s.meansHash != expected then .error "Command meanings changed since you reviewed them"
        else .ok { s with meansHash := next }

private theorem role_label_inj {a b : Role} (h : a.label = b.label) : a = b := by
  cases a <;> cases b <;> simp [Role.label] at h <;> rfl

private theorem str_append_left_inj {p a b : String} (h : p ++ a = p ++ b) : a = b := by
  have hl : (p ++ a).toList = (p ++ b).toList := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  have hlist := List.append_cancel_left hl
  simpa using congrArg String.ofList hlist

private theorem str_append_ne_short {p a s : String} (h : p.length > s.length) : p ++ a ≠ s := by
  intro eq
  have hl := congrArg String.length eq
  rw [String.length_append] at hl
  omega

private theorem nameSource_tag_inj {a b : NameSource} (h : a.tag = b.tag) : a = b := by
  cases a <;> cases b <;> simp only [NameSource.tag] at h
  all_goals first
    | rfl
    | exact absurd h (by decide)
    | exact absurd h (str_append_ne_short (by decide))
    | exact absurd h.symm (str_append_ne_short (by decide))
    | exact congrArg NameSource.selfDeclared (str_append_left_inj h)

/-- **Same words, same effect** for all owner and administrative commands. -/
theorem same_effect : rules.SameEffect := by
  intro s tx c₁ c₂ w h₁ h₂
  cases c₁ <;> cases c₂ <;> simp only [rules, means] at h₁ h₂
  all_goals repeat' (split at h₁ <;> try cases h₁)
  all_goals repeat' (split at h₂ <;> try cases h₂)
  all_goals try rfl
  all_goals try (simp only [Option.some.injEq, Sentence.mk.injEq] at h₂; exact absurd h₂.2.1 (by decide))
  · rename_i m₁ m₂ _ _
    cases m₁ with | mk id₁ nm₁ r₁ =>
    cases m₂ with | mk id₂ nm₂ r₂ =>
    cases nm₁; cases nm₂
    simp only [Option.some.injEq, Sentence.mk.injEq, List.cons.injEq, Field.mk.injEq] at h₂
    obtain ⟨-, -, ⟨⟨_, hn⟩, ⟨_, hsrc⟩, ⟨_, hid⟩, ⟨_, hr⟩, -⟩, -⟩ := h₂
    subst hid; subst hn
    rw [nameSource_tag_inj hsrc, role_label_inj hr]
  · rename_i id₁ n₁ r₁ id₂ n₂ r₂ _ _
    cases n₁; cases n₂
    simp only [Option.some.injEq, Sentence.mk.injEq, List.cons.injEq, Field.mk.injEq] at h₂
    obtain ⟨-, -, ⟨⟨_, hn⟩, ⟨_, hsrc⟩, ⟨_, hid⟩, ⟨_, hr⟩, -⟩, -⟩ := h₂
    subst hid; subst hn
    rw [nameSource_tag_inj hsrc, role_label_inj hr]
  · rename_i t₁ e₁ n₁ t₂ e₂ n₂ ok₁ ok₂
    simp only [Option.some.injEq, Sentence.mk.injEq, List.cons.injEq, Field.mk.injEq] at h₂
    obtain ⟨-, -, ⟨⟨_, ht⟩, -, ⟨_, hn⟩, -⟩, -⟩ := h₂
    subst ht; subst hn
    simp only [Bool.and_eq_true, beq_iff_eq] at ok₁ ok₂
    have he : e₁ = e₂ := ok₁.1.1.2.symm.trans ok₂.1.1.2
    subst he; rfl
  · rename_i e₁ n₁ e₂ n₂ ok₁ ok₂
    simp only [Option.some.injEq, Sentence.mk.injEq, List.cons.injEq, Field.mk.injEq] at h₂
    obtain ⟨-, -, ⟨-, ⟨_, hn⟩, -⟩, -⟩ := h₂
    subst hn
    simp only [Bool.and_eq_true, beq_iff_eq] at ok₁ ok₂
    have he : e₁ = e₂ := ok₁.1.2.symm.trans ok₂.1.2
    subst he; rfl

/-- **Truthfulness:** every command permitted by `means` succeeds under `apply` on the same state and produces the exact change its sentence describes. -/
theorem means_true (s : State) (tx : Tx) (c : Command) (w : Sentence) (h : means s tx.who c = some w) :
    match c with
    | .addMember m => rules.apply s tx (.addMember m) = .ok { s with members := s.members ++ [m] }
    | .removeMember id n r => rules.apply s tx (.removeMember id n r) = .ok { s with members := s.members.filter (·.id ≠ id) }
    | .bindTopic topic e next => rules.apply s tx (.bindTopic topic e next) = .ok { s with bindings := s.bindings.filter (·.topic ≠ topic) ++ [⟨topic, next⟩] }
    | .publishRelease e next => rules.apply s tx (.publishRelease e next) = .ok { s with releaseHash := some next }
    | .changeMeans e next => rules.apply s tx (.changeMeans e next) = .ok { s with meansHash := next } := by
  cases c <;> simp only [means, rules] at h ⊢ <;> split at h <;> try cases h
  · rename_i ok; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
    simp [ok.1.1.1, ok.1.1.2]
  · rename_i ok; simp only [Bool.and_eq_true] at ok
    simp [bne, ok.1, ok.2]
  · rename_i ok; simp only [Bool.and_eq_true, beq_iff_eq] at ok
    simp [ok.1.1.1, ok.1.1.2]
  · rename_i ok; simp only [Bool.and_eq_true, beq_iff_eq] at ok
    simp [ok.1.1, ok.1.2]
  · rename_i ok; simp only [Bool.and_eq_true, beq_iff_eq] at ok
    simp [ok.1.1, ok.1.2]

end Owner
end Ui

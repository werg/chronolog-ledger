import ChronologLedger.CrlTerms
import ChronologLedger.Settlement

/-!
# What a vault's guard reads and writes

The bridge's data as Lean structures, and when a value of the program is one of them (`Is`). A value of
the program's type is always one (`read`), and equal values are the same one (`Agrees`).
-/

namespace ChronologLedger.Bridge

open CRL

/-! ## Reading values -/

def BytesIs (b : ByteArray) (x : Val) : Prop := x = .bytes b
def NatIs (n : Nat) (x : Val) : Prop := x = .uint n
def AmountIs (n : Nat) (x : Val) : Prop := ∃ b, x = .bytes b ∧ fromBigEndian b = n
def OptIs {α : Type} (P : α → Val → Prop) : Option α → Val → Prop
  | none, x => x = .null
  | some a, x => ∃ y, x = someVal y ∧ P a y
def FieldIs (x : Val) (name : String) (P : Val → Prop) : Prop := ∃ y, x.field? name = some y ∧ P y

/-- Equal values read as one thing. -/
def Agrees {α : Type} (P : α → Val → Prop) : Prop := ∀ {d : Nat} {a b : α} {x y : Val}, valEq d x y = true → P a x → P b y → a = b

theorem agrees_bytes : Agrees BytesIs := by
  intro d a b x y e ha hb
  cases d with
  | zero => simp [valEq] at e
  | succ d => subst ha; cases (valEq_bytes e).symm.trans hb; rfl
theorem agrees_nat : Agrees NatIs := by
  intro d a b x y e ha hb
  cases d with
  | zero => simp [valEq] at e
  | succ d => subst ha; cases (valEq_uint e).symm.trans hb; rfl
theorem agrees_amount : Agrees AmountIs := by
  rintro d a b x y e ⟨p, ha, rfl⟩ ⟨q, hb, rfl⟩
  rw [agrees_bytes e ha hb]
theorem agrees_opt {α : Type} {P : α → Val → Prop} (h : Agrees P) : Agrees (OptIs P) := by
  intro d a b x y e ha hb
  cases d with
  | zero => simp [valEq] at e
  | succ d =>
    cases a with
    | none => cases b with
      | none => rfl
      | some b => cases ha; obtain ⟨_, rfl, _⟩ := hb; simp [someVal, valEq] at e
    | some a =>
      obtain ⟨x, rfl, ha⟩ := ha
      cases b with
      | none => cases hb; simp [someVal, valEq] at e
      | some b =>
        obtain ⟨y, rfl, hb⟩ := hb
        simp only [someVal, valEq, List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at e
        rw [h e.2.2.1 ha hb]

theorem valEq_look {d : Nat} {x y a : Val} {name : String} (e : valEq (d+1) x y = true) (h : x.field? name = some a) :
    ∃ b, y.field? name = some b ∧ valEq d a b = true := by
  cases x with
  | map xs => cases y with
    | map ys =>
      simp only [valEq, Bool.and_eq_true, List.all_eq_true] at e
      obtain ⟨⟨k, v⟩, mem, found⟩ := List.exists_of_findSome?_eq_some h
      have := e.2 _ mem
      split at found
      · rename_i n v' same
        cases same
        split at found
        · rename_i key
          cases found
          cases beq_iff_eq.mp key
          simpa only [Option.any_eq_true] using this
        · cases found
      · cases found
    | _ => simp [valEq] at e
  | _ => simp [CborVal.field?] at h

theorem agrees_field {α : Type} {P : α → Val → Prop} (h : Agrees P) {d : Nat} {a b : α} {x y : Val} {name : String}
    (e : valEq d x y = true) (ha : FieldIs x name (P a)) (hb : FieldIs y name (P b)) : a = b := by
  cases d with
  | zero => simp [valEq] at e
  | succ d =>
    obtain ⟨u, fu, ha⟩ := ha
    obtain ⟨v, fv, hb⟩ := hb
    obtain ⟨w, fw, e⟩ := valEq_look e fu
    rw [fv] at fw
    cases fw
    exact h e ha hb

/-- A value reads one way. -/
def Once {α : Type} (P : α → Val → Prop) : Prop := ∀ ⦃a b : α⦄ ⦃x : Val⦄, P a x → P b x → a = b

theorem once_bytes : Once BytesIs := fun _ _ _ a b => by simpa [BytesIs] using a.symm.trans b
theorem once_nat : Once NatIs := fun _ _ _ a b => by simpa [NatIs] using a.symm.trans b
theorem once_amount : Once AmountIs := by rintro _ _ _ ⟨p, rfl, rfl⟩ ⟨q, e, rfl⟩; cases e; rfl
theorem once_opt {α : Type} {P : α → Val → Prop} (h : Once P) : Once (OptIs P) := by
  intro a b x ha hb
  cases a <;> cases b
  · rfl
  · cases ha; obtain ⟨_, e, _⟩ := hb; cases e
  · cases hb; obtain ⟨_, e, _⟩ := ha; cases e
  · obtain ⟨_, rfl, ha⟩ := ha; obtain ⟨_, e, hb⟩ := hb; cases e; rw [h ha hb]
theorem once_field {α : Type} {P : α → Val → Prop} (h : Once P) {a b : α} {x : Val} {name : String} (ha : FieldIs x name (P a))
    (hb : FieldIs x name (P b)) : a = b := by
  obtain ⟨y, hy, ha⟩ := ha
  obtain ⟨z, hz, hb⟩ := hb
  rw [hy] at hz
  cases hz
  exact h ha hb

/-! ## Values of a type -/

theorem conforms_field {d : Nat} {fs : List (String × Ty)} {x : Val} {name : String} {t : Ty} (h : conformsAt (d+1) (.record fs) x = true)
    (mem : (name, t) ∈ fs) : ∃ y, x.field? name = some y ∧ conformsAt d t y = true := by
  cases x with
  | map kvs =>
    simp only [conformsAt, Bool.and_eq_true, List.all_eq_true] at h
    simpa only [Option.any_eq_true] using h.2 _ mem
  | _ => simp [conformsAt] at h
theorem conforms_case {d : Nat} {cs : List (String × Ty)} {tag : String} {t : Ty} {x : Val} (h : conformsAt (d+1) (.variant cs) (variantVal tag x) = true)
    (case : cs.lookup tag = some t) : conformsAt d t x = true := by
  simpa only [conformsAt, variantVal, case, Option.any_some] using h
theorem conforms_each {d n : Nat} {t : Ty} {xs : List Val} (h : conformsAt (d+1) (.vec t n) (.array xs) = true) :
    xs.length ≤ n ∧ ∀ x ∈ xs, conformsAt d t x = true := by
  simpa only [conformsAt, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using h
theorem read_bytes {d : Nat} {x : Val} (h : conformsAt (d+1) .bytes32 x = true) : ∃ b, BytesIs b x := by
  cases x with
  | bytes b => exact ⟨b, rfl⟩
  | _ => simp [conformsAt] at h
theorem read_amount {d : Nat} {x : Val} (h : conformsAt (d+1) .u256 x = true) : ∃ n, AmountIs n x := by
  cases x with
  | bytes b => exact ⟨_, b, rfl, rfl⟩
  | _ => simp [conformsAt] at h
theorem read_nat {d : Nat} {x : Val} (h : conformsAt (d+1) .u64 x = true) : ∃ n, NatIs n x := by
  cases x with
  | uint n => exact ⟨n, rfl⟩
  | _ => simp [conformsAt] at h
theorem read_opt {α : Type} {P : α → Val → Prop} {d : Nat} {t : Ty} {x : Val} (read : ∀ {y}, conformsAt d t y = true → ∃ a, P a y)
    (h : conformsAt (d+1) (.option t) x = true) : ∃ a, OptIs P a x := by
  cases x with
  | null => exact ⟨none, rfl⟩
  | array xs =>
    match xs, h with
    | [.uint 1, y], h => obtain ⟨a, ha⟩ := read (by simpa [conformsAt] using h); exact ⟨some a, y, rfl, ha⟩
    | [], h | [_], h | _ :: _ :: _ :: _, h | [.uint 0, _], h | [.uint (_ + 2), _], h | [.bytes _, _], h | [.text _, _], h | [.bool _, _], h
    | [.null, _], h | [.array _, _], h | [.map _, _], h => simp [conformsAt] at h
  | _ => simp [conformsAt] at h
theorem read_field {α : Type} {P : α → Val → Prop} {d : Nat} {fs : List (String × Ty)} {x : Val} {name : String} {t : Ty}
    (h : conformsAt (d+1) (.record fs) x = true) (mem : (name, t) ∈ fs) (read : ∀ {y}, conformsAt d t y = true → ∃ a, P a y) :
    ∃ a, FieldIs x name (P a) := by
  obtain ⟨y, hy, ok⟩ := conforms_field h mem
  obtain ⟨a, ha⟩ := read ok
  exact ⟨a, y, hy, ha⟩

/-- The values of a list, one by one. -/
def ListIs {α : Type} (P : α → Val → Prop) : List α → List Val → Prop
  | [], [] => True
  | a :: as, x :: xs => P a x ∧ ListIs P as xs
  | _, _ => False
theorem read_list {α : Type} {P : α → Val → Prop} : ∀ {xs : List Val}, (∀ x ∈ xs, ∃ a, P a x) → ∃ as, ListIs P as xs
  | [], _ => ⟨[], trivial⟩
  | x :: xs, h => by
    obtain ⟨a, ha⟩ := h x List.mem_cons_self
    obtain ⟨as, has⟩ := read_list fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨a :: as, ha, has⟩

/-! ## The bridge's data -/

/-- A state of another ledger: its root, and the time up to which it was executed. -/
@[ext] structure Noted where
  root : Digest32
  throughMs : Nat
def Noted.Is (s : Noted) (x : Val) : Prop := FieldIs x "root" (BytesIs s.root) ∧ FieldIs x "throughMs" (NatIs s.throughMs)

/-- What a ledger knows of another: which one, the committee it believes, how often that changed, and
    the state in which it last did. -/
@[ext] structure Peer where
  log : Digest32
  domain : Digest32
  trust : Digest32
  era : Nat
  base : Option Noted
def Peer.Is (p : Peer) (x : Val) : Prop := FieldIs x "log" (BytesIs p.log) ∧ FieldIs x "domain" (BytesIs p.domain) ∧
  FieldIs x "trust" (BytesIs p.trust) ∧ FieldIs x "era" (NatIs p.era) ∧ FieldIs x "base" (OptIs Noted.Is p.base)

/-- A vault being closed: since when, and the last state shown of the other ledger. -/
@[ext] structure Closing where
  sinceMs : Nat
  state : Option Noted
def Closing.Is (c : Closing) (x : Val) : Prop := FieldIs x "sinceMs" (NatIs c.sinceMs) ∧ FieldIs x "state" (OptIs Noted.Is c.state)

/-- A vault's terms: the asset it holds, the claim on it that the ledger `away` issues, how much it may
    hold, and how long closing takes. -/
@[ext] structure Vault where
  asset : ResourceId
  claim : ResourceId
  limit : Nat
  waitMs : Nat
  away : Peer
  closing : Option Closing
def Vault.Is (v : Vault) (x : Val) : Prop := FieldIs x "asset" (BytesIs v.asset) ∧ FieldIs x "claim" (BytesIs v.claim) ∧
  FieldIs x "limit" (AmountIs v.limit) ∧ FieldIs x "waitMs" (NatIs v.waitMs) ∧ FieldIs x "away" (Peer.Is v.away) ∧
  FieldIs x "closing" (OptIs Closing.Is v.closing)

/-- "`amount` was put into `vault`, for `to` on the other ledger; if it closes first, `payer` has it back." -/
structure Deposit where
  amount : Nat
  payer : PrincipalId
  to : PrincipalId
  vault : Digest32
def Deposit.Is (m : Deposit) (x : Val) : Prop := FieldIs x "amount" (AmountIs m.amount) ∧ FieldIs x "from" (BytesIs m.payer) ∧
  FieldIs x "to" (BytesIs m.to) ∧ FieldIs x "vault" (BytesIs m.vault)

/-- "`amount` of `claim` was burned here: `vault` owes it to `to`." -/
structure Exit where
  amount : Nat
  claim : ResourceId
  to : PrincipalId
  vault : Digest32
def Exit.Is (m : Exit) (x : Val) : Prop := FieldIs x "amount" (AmountIs m.amount) ∧ FieldIs x "claim" (BytesIs m.claim) ∧
  FieldIs x "to" (BytesIs m.to) ∧ FieldIs x "vault" (BytesIs m.vault)

theorem Noted.agrees : Agrees Noted.Is := fun e a b => Noted.ext (agrees_field agrees_bytes e a.1 b.1) (agrees_field agrees_nat e a.2 b.2)
theorem Peer.agrees : Agrees Peer.Is := fun e a b => Peer.ext (agrees_field agrees_bytes e a.1 b.1) (agrees_field agrees_bytes e a.2.1 b.2.1)
  (agrees_field agrees_bytes e a.2.2.1 b.2.2.1) (agrees_field agrees_nat e a.2.2.2.1 b.2.2.2.1)
  (agrees_field (agrees_opt Noted.agrees) e a.2.2.2.2 b.2.2.2.2)
theorem Closing.agrees : Agrees Closing.Is := fun e a b =>
  Closing.ext (agrees_field agrees_nat e a.1 b.1) (agrees_field (agrees_opt Noted.agrees) e a.2 b.2)

theorem Noted.once : Once Noted.Is := fun _ _ _ a b => Noted.ext (once_field once_bytes a.1 b.1) (once_field once_nat a.2 b.2)
theorem Peer.once : Once Peer.Is := fun _ _ _ a b => Peer.ext (once_field once_bytes a.1 b.1) (once_field once_bytes a.2.1 b.2.1)
  (once_field once_bytes a.2.2.1 b.2.2.1) (once_field once_nat a.2.2.2.1 b.2.2.2.1)
  (once_field (once_opt Noted.once) a.2.2.2.2 b.2.2.2.2)
theorem Closing.once : Once Closing.Is := fun _ _ _ a b => Closing.ext (once_field once_nat a.1 b.1) (once_field (once_opt Noted.once) a.2 b.2)
theorem Vault.once : Once Vault.Is := fun _ _ _ a b => Vault.ext (once_field once_bytes a.1 b.1) (once_field once_bytes a.2.1 b.2.1)
  (once_field once_amount a.2.2.1 b.2.2.1) (once_field once_nat a.2.2.2.1 b.2.2.2.1) (once_field Peer.once a.2.2.2.2.1 b.2.2.2.2.1)
  (once_field (once_opt Closing.once) a.2.2.2.2.2 b.2.2.2.2.2)
theorem Deposit.once : Once Deposit.Is := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ _ a b => by
  cases once_field once_amount a.1 b.1; cases once_field once_bytes a.2.1 b.2.1
  cases once_field once_bytes a.2.2.1 b.2.2.1; cases once_field once_bytes a.2.2.2 b.2.2.2; rfl
theorem Exit.once : Once Exit.Is := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ _ a b => by
  cases once_field once_amount a.1 b.1; cases once_field once_bytes a.2.1 b.2.1
  cases once_field once_bytes a.2.2.1 b.2.2.1; cases once_field once_bytes a.2.2.2 b.2.2.2; rfl

theorem Noted.read {d : Nat} {x : Val} (h : conformsAt (d+2) stateTy x = true) : ∃ s : Noted, s.Is x := by
  obtain ⟨_, h1⟩ := read_field h (name := "root") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h2⟩ := read_field h (name := "throughMs") (t := .u64) (by simp) read_nat
  exact ⟨⟨_, _⟩, h1, h2⟩
theorem Peer.read {d : Nat} {x : Val} (h : conformsAt (d+4) peerTy x = true) : ∃ p : Peer, p.Is x := by
  obtain ⟨_, h1⟩ := read_field h (name := "log") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h2⟩ := read_field h (name := "domain") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h3⟩ := read_field h (name := "trust") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h4⟩ := read_field h (name := "era") (t := .u64) (by simp) read_nat
  obtain ⟨_, h5⟩ := read_field h (name := "base") (t := .option stateTy) (by simp) (read_opt Noted.read)
  exact ⟨⟨_, _, _, _, _⟩, h1, h2, h3, h4, h5⟩
theorem Closing.read {d : Nat} {x : Val} (h : conformsAt (d+4) closingTy x = true) : ∃ c : Closing, c.Is x := by
  obtain ⟨_, h1⟩ := read_field h (name := "sinceMs") (t := .u64) (by simp) read_nat
  obtain ⟨_, h2⟩ := read_field h (name := "state") (t := .option stateTy) (by simp) (read_opt Noted.read)
  exact ⟨⟨_, _⟩, h1, h2⟩
theorem Vault.read {d : Nat} {x : Val} (h : conformsAt (d+6) vaultTy x = true) : ∃ v : Vault, v.Is x := by
  obtain ⟨_, h1⟩ := read_field h (name := "asset") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h2⟩ := read_field h (name := "claim") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h3⟩ := read_field h (name := "limit") (t := .u256) (by simp) read_amount
  obtain ⟨_, h4⟩ := read_field h (name := "waitMs") (t := .u64) (by simp) read_nat
  obtain ⟨_, h5⟩ := read_field h (name := "away") (t := peerTy) (by simp) Peer.read
  obtain ⟨_, h6⟩ := read_field h (name := "closing") (t := .option closingTy) (by simp) (read_opt Closing.read)
  exact ⟨⟨_, _, _, _, _, _⟩, h1, h2, h3, h4, h5, h6⟩
theorem Deposit.read {d : Nat} {x : Val} (h : conformsAt (d+2) depositTy x = true) : ∃ m : Deposit, m.Is x := by
  obtain ⟨_, h1⟩ := read_field h (name := "amount") (t := .u256) (by simp) read_amount
  obtain ⟨_, h2⟩ := read_field h (name := "from") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h3⟩ := read_field h (name := "to") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h4⟩ := read_field h (name := "vault") (t := .bytes32) (by simp) read_bytes
  exact ⟨⟨_, _, _, _⟩, h1, h2, h3, h4⟩
theorem Exit.read {d : Nat} {x : Val} (h : conformsAt (d+2) exitTy x = true) : ∃ m : Exit, m.Is x := by
  obtain ⟨_, h1⟩ := read_field h (name := "amount") (t := .u256) (by simp) read_amount
  obtain ⟨_, h2⟩ := read_field h (name := "claim") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h3⟩ := read_field h (name := "to") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h4⟩ := read_field h (name := "vault") (t := .bytes32) (by simp) read_bytes
  exact ⟨⟨_, _, _, _⟩, h1, h2, h3, h4⟩

/-! ## A handover -/

/-- A row of a committee as a handover names it: who, and how much they weigh. -/
def MemberIs (m : PrincipalId × Nat) (x : Val) : Prop := m.2 < 2 ^ 64 ∧
  (x = memberRow m.1 m.2 ∨ x = .map [(.text "weight", .uint m.2), (.text "id", .bytes m.1)])
theorem MemberIs.id {m : PrincipalId × Nat} {x : Val} (h : MemberIs m x) : x.field? "id" = some (.bytes m.1) := by
  rcases h.2 with rfl | rfl <;> simp [memberRow, fields, CborVal.field?]
theorem MemberIs.weight {m : PrincipalId × Nat} {x : Val} (h : MemberIs m x) : x.field? "weight" = some (.uint m.2) := by
  rcases h.2 with rfl | rfl <;> simp [memberRow, fields, CborVal.field?]
def MembersAre (ms : List (PrincipalId × Nat)) (x : Val) : Prop := ∃ zs : List ((PrincipalId × Nat) × Val), ms = zs.map Prod.fst ∧
  x = .array (zs.map Prod.snd) ∧ zs.length ≤ 58 ∧ ∀ z ∈ zs, MemberIs z.1 z.2

/-- "After `era` handovers, `members`, the committee that `contract` believes, hand over to `to`. Of the
    states they signed they stand by `last`." -/
structure Handover where
  contract : Digest32
  era : Nat
  members : List (PrincipalId × Nat)
  last : Noted
  to : Digest32
def Handover.Is (h : Handover) (x : Val) : Prop := FieldIs x "contract" (BytesIs h.contract) ∧ FieldIs x "era" (NatIs h.era) ∧
  FieldIs x "from" (MembersAre h.members) ∧ FieldIs x "last" (Noted.Is h.last) ∧ FieldIs x "to" (BytesIs h.to)

theorem two_fields {k l u v w : CborVal} {name : String} (h : (CborVal.map [(k, u), (l, v)]).field? name = some w) :
    (k = .text name ∧ u = w) ∨ (k ≠ .text name ∧ l = .text name ∧ v = w) := by
  have last : ∀ {l}, (CborVal.map [(l, v)]).field? name = some w → l = .text name ∧ v = w := by
    intro l h
    cases l with
    | text s => by_cases e : s = name <;> simp_all [CborVal.field?]
    | _ => simp [CborVal.field?] at h
  cases k with
  | text s =>
    by_cases e : s = name
    · exact .inl (by simp_all [CborVal.field?])
    · exact .inr ⟨by simpa using e, last (by simpa [CborVal.field?, e] using h)⟩
  | _ => exact .inr ⟨by simp, last (by simpa [CborVal.field?] using h)⟩
theorem read_member {d : Nat} {x : Val} (h : conformsAt (d+2) memberRowTy x = true) : ∃ m, MemberIs m x := by
  obtain ⟨b, hb, okb⟩ := conforms_field h (name := "id") (t := .bytes32) (by simp)
  obtain ⟨n, hn, okn⟩ := conforms_field h (name := "weight") (t := .u64) (by simp)
  obtain ⟨b, rfl⟩ := read_bytes okb
  obtain ⟨n, rfl⟩ := read_nat okn
  have small : n < 2 ^ 64 := by simpa [conformsAt] using okn
  refine ⟨(b, n), small, ?_⟩
  cases x with
  | map kvs =>
    simp only [memberRowTy, conformsAt, Bool.and_eq_true, beq_iff_eq] at h
    match kvs, h.1 with
    | [(k, u), (l, v)], _ =>
      rcases two_fields hb with ⟨rfl, rfl⟩ | ⟨nk, rfl, rfl⟩ <;> rcases two_fields hn with ⟨e, e'⟩ | ⟨_, e, e'⟩
      · simp at e
      · subst e e'; exact .inl rfl
      · subst e e'; exact .inr rfl
      · simp at e
  | _ => simp [CborVal.field?] at hb
theorem read_membersOf {d : Nat} {x : Val} (h : conformsAt (d+3) committeeTy x = true) : ∃ ms, MembersAre ms x := by
  cases x with
  | array xs =>
    obtain ⟨few, each_⟩ := conforms_each h
    have pairs : ∀ {xs : List Val}, (∀ y ∈ xs, ∃ m, MemberIs m y) → ∃ zs : List ((PrincipalId × Nat) × Val), xs = zs.map Prod.snd ∧ ∀ z ∈ zs, MemberIs z.1 z.2 := by
      intro xs
      induction xs with
      | nil => exact fun _ => ⟨[], rfl, by simp⟩
      | cons y ys ih =>
        intro h
        obtain ⟨m, hm⟩ := h y List.mem_cons_self
        obtain ⟨zs, e, all⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
        exact ⟨(m, y) :: zs, by rw [e]; rfl, List.forall_mem_cons.mpr ⟨hm, all⟩⟩
    obtain ⟨zs, rfl, all⟩ := pairs fun y hy => read_member (each_ y hy)
    exact ⟨_, zs, rfl, rfl, by simpa using few, all⟩
  | _ => simp [committeeTy, conformsAt] at h
theorem Handover.read {d : Nat} {x : Val} (h : conformsAt (d+4) handoverTy x = true) : ∃ m : Handover, m.Is x := by
  obtain ⟨_, h1⟩ := read_field h (name := "contract") (t := .bytes32) (by simp) read_bytes
  obtain ⟨_, h2⟩ := read_field h (name := "era") (t := .u64) (by simp) read_nat
  obtain ⟨_, h3⟩ := read_field h (name := "from") (t := committeeTy) (by simp) read_membersOf
  obtain ⟨_, h4⟩ := read_field h (name := "last") (t := stateTy) (by simp) Noted.read
  obtain ⟨_, h5⟩ := read_field h (name := "to") (t := .bytes32) (by simp) read_bytes
  exact ⟨⟨_, _, _, _, _⟩, h1, h2, h3, h4, h5⟩

/-! ## What an object holds -/

/-- The program `ref` guards an object and judged its creation. -/
def GuardedBy (ref : Digest32) (own : OwnershipGuard) : Prop := ∃ d, own = .ownedByPredicate ref d true

/-- An object with ownership `own` and datum `raw` is guarded by `ref`, and its datum is `P` in case `tag`. -/
def Says (ref : Digest32) (own : OwnershipGuard) (raw : ByteArray) (tag : String) (P : Val → Prop) : Prop :=
  GuardedBy ref own ∧ ∃ y, decodeLedgerCbor raw = .ok (variantVal tag y) ∧ P y

/-- `o` is a vault with the terms `v`, under the bridge's guard `ref`. -/
def IsVault (ref : Digest32) (o : VersionedObject) (v : Vault) : Prop := Says ref o.ownership o.datum "Vault" v.Is
def IsPeer (ref : Digest32) (o : VersionedObject) (p : Peer) : Prop := Says ref o.ownership o.datum "Peer" p.Is
def IsDeposit (ref : Digest32) (o : VersionedObject) (m : Deposit) : Prop := Says ref o.ownership o.datum "Deposit" m.Is
def IsExit (ref : Digest32) (o : VersionedObject) (m : Exit) : Prop := Says ref o.ownership o.datum "Exit" m.Is

/-- An object is one thing. -/
theorem says_once {ref ref' : Digest32} {own own' : OwnershipGuard} {raw : ByteArray} {tag tag' : String} {P Q : Val → Prop}
    (h : Says ref own raw tag P) (h' : Says ref' own' raw tag' Q) : tag = tag' ∧ ∃ y, P y ∧ Q y := by
  obtain ⟨_, y, e, p⟩ := h
  obtain ⟨_, _, e', q⟩ := h'
  rw [e] at e'
  simp only [variantVal, Except.ok.injEq, CborVal.array.injEq, List.cons.injEq, CborVal.text.injEq, and_true] at e'
  obtain ⟨rfl, rfl⟩ := e'
  exact ⟨rfl, y, p, q⟩

end ChronologLedger.Bridge

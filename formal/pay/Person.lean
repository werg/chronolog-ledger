import ChronologLedger.Types

/-!
# Somebody's account (Spec 28 §13.8)

A person's money is in an account under `account.wasm` whose only member is their key and which begins with nothing else. So its id follows from the key: money can go
there before it has begun, and nobody else can have written anything into it. What they pay goes out of it on their word: the entry asks the account to `act`, and the
key signs the entry. Just what `@chronolog-ledger/kit` makes of `acting(personOf(program, key), …)`.
-/

namespace Person
open ChronologLedger

/-- What a device knows of the accounts of this ledger. -/
structure Own where
  /-- The program of accounts that several decide about, by its id. -/
  program : ByteArray
  /-- What it needs for what it is asked, beside as much as that has bytes (`workOf` on the device). -/
  work : Nat
  /-- Whether the account of whoever looks at this has begun. Not yet: then the next entry that it speaks in begins it. -/
  begun : Bool

def written (v : CborVal) : Option ByteArray := (encodeLedgerCbor v).toOption
def ZERO : Digest32 := ByteArray.mk (Array.replicate 32 0)
def empty : CborVal := .array []

/-- What their account begins with: the key as its only member, and nothing else. -/
def opening (key : PrincipalId) : CborVal := fields [("rules", fields [
    ("own", fields [("members", .array [fields [("who", .bytes key), ("weight", .uint 1)]]), ("threshold", .uint 1)]), ("waitMs", .uint 0), ("helpers", .null)]),
  ("rights", empty), ("notes", empty)]
def begins (key : PrincipalId) : Option Begins := (written (opening key)).map fun input => ⟨ZERO, input⟩
/-- The account of the person whose key that is. -/
def at_ (program : Digest32) (key : PrincipalId) : Option PrincipalId := (begins key).map fun b => accountId program b.salt b.input

/-- Whoever looks: their account, and what it begins with where this entry has to begin it. -/
def mine (o : Own) (key : PrincipalId) : Option (PrincipalId × Option Begins) :=
  (begins key).map fun b => (accountId o.program b.salt b.input, if o.begun then none else some b)

/-- So much of the `from_`th of those that the entry gives from, to somebody or something. `owed`: it pays for nothing that is asked for whoever gets it. -/
structure Paid where
  from_ : Nat
  much : Nat
  to : To
  owed : Bool := false
/-- So much of an asset that has to reach them. -/
structure Wanted where
  of_ : ResourceId
  to : PrincipalId
  much : Nat
/-- What an account is asked on the word of its member: what it gives and wants, what rights it grants and ends. -/
structure Act where
  gives : List Paid := []
  wants : List Wanted := []
  rights : List CborVal := []
  ends : List ByteArray := []
def Paid.value (g : Paid) : CborVal := fields [("to", g.to.encode), ("from", .uint g.from_), ("owed", .bool g.owed), ("amount", amountBytes g.much)]
def Wanted.value (w : Wanted) : CborVal := fields [("of", .bytes w.of_), ("to", .bytes w.to), ("amount", amountBytes w.much)]
def Act.value (w : Act) : CborVal := fields [("kind", .text "act"), ("gives", .array (w.gives.map (·.value))), ("wants", .array (w.wants.map (·.value))),
  ("rights", .array w.rights), ("revokes", byteStrings w.ends), ("notes", empty), ("word", .null)]
/-- What of `k` the words give, in an entry that gives from `sources`. -/
def Act.leaves (w : Act) (sources : List Source) (k : AccountKey) : Nat := (w.gives.map fun g => if sources[g.from_]? = some (.account k) then g.much else 0).sum

/-- Per-asset spend ceiling for a single asset (`Ask.maxGives`, Spec 18 §6): `0` yields `some []` (book blocks all gives),
    `0 < much < 2^128` yields `some [⟨asset, much⟩]`, and larger amounts omit the `u128` cap (`none`). -/
def capOf (asset : ResourceId) (much : Nat) : Option (List GivesCap) :=
  if much = 0 then some []
  else if h : much < 2^128 then some [⟨asset, ⟨much, by omega⟩⟩]
  else none

/-- What is asked of an account under this program. `first`: it begins here. `maxGives`: kernel-enforced per-asset spend ceiling. -/
def ask (o : Own) (at_ : PrincipalId) (first : Option Begins) (pays : List Pays) (input : ByteArray) (maxGives : Option (List GivesCap) := some []) : Ask :=
  { at_, first, program := o.program, input := some input, fuel := o.work + (first.map (·.input.size)).getD 0 + input.size, pays, maxGives }
/-- The account of whoever looks, asked that: its id and the ask. -/
def told (o : Own) (key : PrincipalId) (w : Act) (pays : List Pays) (maxGives : Option (List GivesCap) := some []) : Option (PrincipalId × Ask) :=
  (mine o key).bind fun (at_, first) => (written w.value).map fun input => (at_, ask o at_ first pays input maxGives)

theorem told_ok {o : Own} {key : PrincipalId} {w : Act} {pays : List Pays} {maxGives : Option (List GivesCap)} {r : PrincipalId × Ask}
    (h : told o key w pays maxGives = some r) :
    ∃ first input, mine o key = some (r.1, first) ∧ written w.value = some input ∧ r.2 = ask o r.1 first pays input maxGives := by
  simp only [told, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨at_, first⟩, is, input, w_, rfl⟩ := h
  exact ⟨first, input, is, w_, rfl⟩

end Person

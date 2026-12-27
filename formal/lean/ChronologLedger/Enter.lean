import ChronologLedger.Kernel

/-!
# An entry, and what it pays (Spec 20 §2.5; `crates/ledger/src/fees.rs`)

Whoever writes an entry pays for the work it makes. What costs little to refuse is refused first and costs nothing. Then what is due is taken, and
the transaction is judged on what is left. The kernel knows nothing of this, and a refusal by it undoes all but the payment (`EnterSound.lean`).
-/

namespace ChronologLedger

/-- What is taken for one entry. -/
structure Owed where
  by_ : PrincipalId
  to_ : PrincipalId
  asset : ResourceId
  due : Nat
  /-- Until when a device was just shown to be a member's. -/
  device : Option ((Digest32 × PrincipalId) × Nat) := none
  /-- What is used of a member's share now. -/
  share : Option (Digest32 × Allowance.Row) := none

/-- The state once it is paid. Whoever pays may be who gets it. -/
def LedgerState.paid (s : LedgerState) (o : Owed) : LedgerState :=
  let left := setBalance s.accounts (o.by_, o.asset) (balanceOf s.accounts (o.by_, o.asset) - o.due)
  { s with
    accounts := if o.due = 0 then s.accounts else setBalance left (o.to_, o.asset) (balanceOf left (o.to_, o.asset) + o.due)
    devices := o.device.toList.foldl (fun t (k, until_) => put t k until_) s.devices
    shares := o.share.toList.foldl (fun t (k, row) => put t k row) s.shares }

/-- How an entry pays, if the ledger takes fees. It is refused if it does not say so in the way that the config wants. -/
def offered (c : BatchContext) : Result (Option (Fees × PaysFee)) := match c.fees with
  | none => do
    require (c.pays = none ∧ c.right = none) "fee:not_taken"
    .ok none
  | some f => match c.pays with
    | none => .error "fee:not_offered"
    | some p => do
      require (c.author = some p.by_) "fee:not_by_author"
      require (p.shows = c.right.isSome) "fee:right_not_shown"
      .ok (some (f, p))

/-- Until when the ledger goes by it that the device is a member's, and what it learns of that now. -/
def memberSince (c : BatchContext) (s : LedgerState) (h : Share) (p : PaysFee) (x : Seat) : Result (Option Nat × Option ((Digest32 × PrincipalId) × Nat)) :=
  let device := (memberId x.number, p.by_)
  match x.opens, c.right with
  | some o, some r => do
    let some until_ := memberUntil h x.number o r p.by_ | .error "fee:right_not_shown"
    .ok (some until_, if c.effectiveTimeMs ≤ until_ then some (device, until_) else none)
  | _, _ => .ok (look s.devices device, none)

/-- So many units of work out of a member's share, as far as it goes: how many are free, and what the ledger notes of it. -/
def ofShare (c : BatchContext) (f : Fees) (p : PaysFee) (s : LedgerState) (units : Nat) :
    Result (Nat × Option ((Digest32 × PrincipalId) × Nat) × Option (Digest32 × Allowance.Row)) := match f.share, p.seat with
  | some h, some x => do
    let (until_, device) ← memberSince c s h p x
    let mine := until_.any (c.effectiveTimeMs ≤ ·)
    match if mine then Allowance.spend (look s.shares (memberId x.number)) c.effectiveTimeMs units h.windowMs h.units else none with
    | some spent => .ok (spent.free, device, if spent.free = 0 then none else spent.row.map (memberId x.number, ·))
    | none => .ok (0, device, none)
  | _, _ => .ok (0, none, none)

/-- Pays for so many units of work: first with the member's share, then with money. -/
def owe (c : BatchContext) (f : Fees) (p : PaysFee) (s : LedgerState) (units : Nat) : Result Owed := do
  let (free, device, share) ← ofShare c f p s units
  let due := (units - free) * f.price.val
  require (due ≤ p.most.val) "fee:above_most"
  require (due ≤ balanceOf s.accounts (p.by_, f.asset)) "fee:not_covered"
  .ok ⟨p.by_, f.to_, f.asset, due, device, share⟩

/-- What an entry comes to. -/
structure Entered where
  outcome : Outcome
  /-- What was taken for it, if anything was due. -/
  owed : Option Owed
  state : LedgerState

/-- Judges an entry: what costs nothing to refuse, then what it pays, then its transaction. -/
def enter (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) : Entered :=
  let free (e : String) : Entered := ⟨.rejected e 1 (c.count tx.body), none, s⟩
  match offered c with
  | .error e => free e
  | .ok none => let o := transition c s tx; ⟨o, none, o.state s⟩
  | .ok (some (f, p)) => match syntaxStage c s tx with
    | .error e => free e
    | .ok _ => match owe c f p s (c.count tx.body) with
      | .error e => free e
      | .ok x => let o := transition c (s.paid x) tx; ⟨o, some x, o.state (s.paid x)⟩

/-- Whether it is refused for good, and nothing rests on it (`entered_for_good`). -/
def Entered.lasts (e : Entered) : Bool := match e.outcome with
  | .accepted _ => false
  | .rejected code stage _ => e.owed.isNone && ChronologLedger.lasts code stage

end ChronologLedger

import ChronologLedger.Kernel

/-!
# An entry, and what it pays (Spec 20 §2.5; `crates/ledger/src/fees.rs`)

Whoever writes an entry pays for the work it makes, or somebody who signed for that. What costs little to refuse is refused first and costs nothing. Then what is due is taken, and
the transaction is judged on what is left. The kernel knows nothing of this, and a refusal by it undoes all but the payment (`EnterSound.lean`).
-/

namespace ChronologLedger

/-- What is taken for one entry. -/
structure Owed where
  by_ : PrincipalId
  to_ : PrincipalId
  asset : ResourceId
  due : Nat
  /-- Which seat of the log a device was just shown to have, and until when. -/
  known : Option (PrincipalId × (Nat × Nat)) := none
  /-- What is used of a member's share now. -/
  share : Option (Digest32 × Allowance.Row) := none
  /-- Who signed for this fee, and under which number, if somebody else than the author of the entry pays it. -/
  agreed : Option (PrincipalId × Nat) := none

/-- The numbers under which somebody paid for entries of others. -/
def LedgerState.numbers (s : LedgerState) (who : PrincipalId) : Numbers := (look s.agreed who).getD {}

/-- The state once it is paid. Whoever pays may be who gets it. No number is good again. -/
def LedgerState.paid (s : LedgerState) (o : Owed) : LedgerState :=
  let left := setBalance s.accounts (o.by_, o.asset) (balanceOf s.accounts (o.by_, o.asset) - o.due)
  { s with
    accounts := if o.due = 0 then s.accounts else setBalance left (o.to_, o.asset) (balanceOf left (o.to_, o.asset) + o.due)
    seats := o.known.toList.foldl (fun t (k, x) => put t k x) s.seats
    shares := o.share.toList.foldl (fun t (k, row) => put t k row) s.shares
    agreed := match o.agreed with
      | none => s.agreed
      | some (who, number) => put s.agreed who ((s.numbers who).take number) }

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

/-- That whoever pays for the entry of somebody else signed for just that. -/
def agreedTo (c : BatchContext) (b : IntentBody) (id : Digest32) (p : PaysFee) : Result Unit := match p.agreed with
  | none => .ok ()
  | some a => require (a.signature.size = 3309 ∧ c.verify a.by_ (feePayload b.logId b.domainId id p.most.val a.number) a.signature = true) "fee:not_agreed"

/-- Until when the ledger goes by it that the author of the entry has this seat, and what it learns of that now. Whoever names a seat that isn't theirs is refused
    before anything of its member is looked at. -/
def memberSince (c : BatchContext) (s : LedgerState) (h : Share) (p : PaysFee) (x : Seat) : Result (Option (PrincipalId × (Nat × Nat))) := match x.opens, c.right with
  | some o, some r => do
    let some until_ := memberUntil h x.number o r p.by_ | .error "fee:right_not_shown"
    require (c.effectiveTimeMs ≤ until_) "fee:not_a_member"
    .ok (some (p.by_, x.number, until_))
  | _, _ => do
    require ((look s.seats p.by_).any fun (seat, until_) => seat = x.number ∧ c.effectiveTimeMs ≤ until_) "fee:not_a_member"
    .ok none

/-- So many units of work out of a member's share, as far as it goes: how many are free, and what the ledger notes of it. -/
def ofShare (c : BatchContext) (f : Fees) (p : PaysFee) (s : LedgerState) (units : Nat) :
    Result (Nat × Option (PrincipalId × (Nat × Nat)) × Option (Digest32 × Allowance.Row)) := match f.share, p.seat with
  | some h, some x => do
    let known ← memberSince c s h p x
    match Allowance.spend (look s.shares (memberId x.number)) c.effectiveTimeMs units h.windowMs h.units with
    | some spent => .ok (spent.free, known, if spent.free = 0 then none else spent.row.map (memberId x.number, ·))
    | none => .ok (0, known, none)
  | _, _ => .ok (0, none, none)

/-- Under which number somebody else pays, if anything is due. -/
def underNumber (s : LedgerState) (p : PaysFee) (due : Nat) : Result (Option (PrincipalId × Nat)) := match p.agreed with
  | none => .ok none
  | some a =>
    if due = 0 then .ok none
    else do
      require ((s.numbers a.by_).free a.number) "fee:other_number"
      .ok (some (a.by_, a.number))

/-- Pays for so many units of work: first with the member's share, then with money. -/
def owe (c : BatchContext) (f : Fees) (p : PaysFee) (s : LedgerState) (units : Nat) : Result Owed := do
  let (free, known, share) ← ofShare c f p s units
  let due := (units - free) * f.price.val
  require (due ≤ p.most.val) "fee:above_most"
  require (due ≤ balanceOf s.accounts (p.payer, f.asset)) "fee:not_covered"
  let agreed ← underNumber s p due
  .ok ⟨p.payer, f.to_, f.asset, due, known, share, agreed⟩

/-- What an entry comes to. -/
structure Entered where
  outcome : Outcome
  /-- What was taken for it, if anything was due. -/
  owed : Option Owed
  state : LedgerState

/-- What a ledger whose steps others check takes at all: nothing that rests on a finding, since that couldn't be judged elsewhere without its evidence, and of its home
    only what the home can look up. -/
def forHome (c : BatchContext) : Result Unit := match c.home with
  | none => .ok ()
  | some h => do
    require (c.evidence = []) "finding:mismatch"
    require (homeCanLook h c.shown) "import:not_checkable"

/-- Judges an entry: what costs nothing to refuse, then what it pays, then its transaction. -/
def enter (c : BatchContext) (s : LedgerState) (tx : TransitionIntent) : Entered :=
  let free (e : String) : Entered := ⟨.rejected e 1 (c.count tx.body), none, s⟩
  match forHome c >>= fun _ => offered c with
  | .error e => free e
  | .ok none => let o := transition c s tx; ⟨o, none, o.state s⟩
  | .ok (some (f, p)) => match syntaxStage c s tx with
    | .error e => free e
    | .ok q => match agreedTo c tx.body q.id p with
      | .error e => free e
      | .ok _ => match owe c f p s (c.count tx.body) with
        | .error e => free e
        | .ok x => let o := transition c (s.paid x) tx; ⟨o, some x, o.state (s.paid x)⟩

/-- Whether it is refused for good, and nothing rests on it (`entered_for_good`). -/
def Entered.lasts (e : Entered) : Bool := match e.outcome with
  | .accepted _ => false
  | .rejected code stage _ => e.owed.isNone && ChronologLedger.lasts code stage

end ChronologLedger

import ChronologLedger.Genesis

/-!
# A genesis as it is written (Spec 05 §4)

The same genesis is right in every log. Where the log, its creator or something of the genesis itself would
stand, it has a *name*: tag 1,279,607,879 around a list. `startLedger` fills the names in, puts the ledger's own
lists in order and adds what follows from the rest. Then `genesisState` checks the result like any other, so
`genesis_sound` holds for what comes out (`start_sound`).
-/

namespace ChronologLedger

/-- Where a ledger is, as the host says it. -/
structure Place where
  logId : Digest32
  domainId : String
  /-- The principal whose key made the log. -/
  creator : Digest32

/-- What the genesis is called, as if it were a transaction. -/
def Place.genesis (p : Place) : Digest32 := prefixedHash "chronolog-ledger/genesis/v1" (p.logId ++ framedString p.domainId)

namespace GenesisForm

/-- The tag around a name: `LEDG`. -/
def nameTag : Nat := 0x4c454447

/-- The kind and the number of the value at `i`, in their one spelling, and where they end. -/
def readHead (bs : ByteArray) (i : Nat) : Result (Nat × Nat × Nat) := do
  let some b := bs[i]? | throw Read.invalid
  let (major, short) := (b.toNat / 32, b.toNat % 32)
  if short < 24 then return (major, short, i + 1)
  require (short ≤ 27 ∧ major ≠ 7) Read.invalid
  let stop := i + 1 + 2 ^ (short - 24)
  require (stop ≤ bs.size) Read.invalid
  let n := fromBigEndian (bs.extract (i + 1) stop)
  require (headBytes major n = bs.extract i stop) Read.invalid
  return (major, n, stop)

/-- Copy the value at `i` with `name` of what each name says in its place, and say where it ends. -/
def fill (name : ByteArray → Result ByteArray) (bs : ByteArray) : Nat → Nat → Result (ByteArray × Nat)
  | 0, _ => .error "codec:depth_limit"
  | d+1, i => do
    let (major, n, start) ← readHead bs i
    let mut out := headBytes major n
    let mut pos := start
    match major with
    | 0 | 7 => return (out, start)
    | 2 | 3 =>
      require (start + n ≤ bs.size) Read.invalid
      return (out ++ bs.extract start (start + n), start + n)
    | 4 =>
      for _ in [:n] do
        let (x, j) ← fill name bs d pos
        out := out ++ x
        pos := j
      return (out, pos)
    | 5 =>
      for _ in [:n] do
        -- A name never stands for a key
        require ((← readHead bs pos).1 = 3) Read.invalid
        let (k, j) ← fill name bs d pos
        let (x, stop) ← fill name bs d j
        out := out ++ k ++ x
        pos := stop
      return (out, pos)
    | _ =>
      require (major = 6 ∧ n = nameTag) Read.invalid
      -- No name inside a name
      let (what, stop) ← fill (fun _ => .error Read.invalid) bs d start
      return (← name what, stop)

/-- What the names stand for. There are no resources yet while the resources themselves are read. -/
def named (p : Place) (objects resources : List Digest32) (raw : ByteArray) : Result ByteArray := do
  let which (of : List Digest32) (i : Nat) : Result Digest32 := match of[i]? with
    | some id => .ok id
    | none => .error Read.invalid
  encodeLedgerCbor <| ← match ← decodeLedgerCbor raw with
    | .array [.text "log"] => pure (.bytes p.logId)
    | .array [.text "creator"] => pure (.bytes p.creator)
    | .array [.text "domain"] => pure (.text p.domainId)
    | .array [.text "domainHash"] => pure (.bytes (sha256 p.domainId.toUTF8))
    | .array [.text "object", .uint i] => pure <| CborVal.bytes (← which objects i)
    | .array [.text "account", .uint i] => pure <| CborVal.bytes (objectPrincipal (← which objects i))
    | .array [.text "resource", .uint i] => pure <| CborVal.bytes (← which resources i)
    | _ => throw Read.invalid

/-- The parts of a genesis as they are written, names and all. -/
structure Written where
  objects : List ByteArray
  accounts : List ByteArray
  programs : List ByteArray
  resources : List ByteArray

def written (bs : ByteArray) : Result Written := do
  require (bs.size ≤ maxCborBytes) "codec:byte_limit"
  let field (name : String) (i : Nat) : Result (List ByteArray × Nat) := do
    let (_, _, start) ← readHead bs i
    let key ← encodeLedgerCbor (.text name)
    require (bs.extract i (start + name.utf8ByteSize) = key) Read.invalid
    let (major, n, start) ← readHead bs (start + name.utf8ByteSize)
    require (major = 4) Read.invalid
    let mut parts := []
    let mut pos := start
    for _ in [:n] do
      -- What a name says is looked at when it is filled in
      let (_, stop) ← fill (fun _ => .ok .empty) bs 40 pos
      parts := bs.extract pos stop :: parts
      pos := stop
    return (parts.reverse, pos)
  let (major, n, i) ← readHead bs 0
  require (major = 5 ∧ n = 4) Read.invalid
  let (objects, i) ← field "objects" i
  let (accounts, i) ← field "accounts" i
  let (programs, i) ← field "programs" i
  let (resources, i) ← field "resources" i
  require (i = bs.size) Read.invalid
  return { objects, accounts, programs, resources }

/-- One part with its names filled in. What comes out has to be one record in its one spelling. -/
def part {α : Type} (name : ByteArray → Result ByteArray) (read : CborVal → Result α) (bs : ByteArray) : Result α := do
  let (out, stop) ← fill name bs 33 0
  require (stop = bs.size) Read.invalid
  read (← decodeLedgerCbor out)

def account (v : CborVal) : Result Withdrawal := do
  let [o, r, n] ← Read.record ["owner", "resourceId", "amount"] v | throw Read.invalid
  return ⟨← Read.digest o, ← Read.digest r, ← Read.amount n⟩

/-- A definition, read as the rules read one once what follows is added. -/
def resource (p : Place) (v : CborVal) : Result ResourceDescriptor := do
  let [k, s, i, m, pol, about, dec, pred] ← Read.record
    ["kind", "salt", "issuer", "maxSupply", "supplyPolicy", "metadataDigest", "displayDecimals", "policyPredicateRef"] v | throw Read.invalid
  Read.descriptor <| fields [("resourceId", .bytes (resourceId p.logId p.domainId (← Read.digest i) (← Read.digest s))), ("kind", k),
    ("originLogId", .bytes p.logId), ("originDomainId", .text p.domainId), ("issuerPrincipalId", i), ("salt", s), ("displayDecimals", dec),
    ("supplyPolicy", pol), ("maxSupply", m), ("policyPredicateRef", pred), ("metadataDigest", about)]

def sorted (xs : List ByteArray) : List ByteArray := xs.mergeSort fun a b => !bytesLT b a
def sortEntry (e : ResourceEntry) : ResourceEntry := match e.holding with
  | .units us => { e with holding := .units (sorted us) }
  | .amount _ => e
def sortSpec : CapabilitySpec → CapabilitySpec
  | .mint ids => .mint (sorted ids)
  | .burn ids => .burn (sorted ids)
  | .spend g ids to => .spend g (sorted ids) (to.map sorted)
  | .act g s t b => .act g s t b

def object (p : Place) (id : Digest32) (v : CborVal) : Result VersionedObject := do
  let [d, o, rs, c] ← Read.record ["datum", "ownership", "resources", "capability"] v | throw Read.invalid
  let capability := (← Read.opt Read.capability c).map fun c => { c with spec := sortSpec c.spec }
  let resources := ((← Read.list Read.entry rs).map sortEntry).mergeSort fun a b => !bytesLT b.resourceId a.resourceId
  return {
    ref := ⟨id, 0⟩, domainId := p.domainId, ownership := ← Read.ownership o, resources, datum := ← encodeLedgerCbor d, capability,
    originLogId := p.logId, originDomainId := p.domainId, createdTxId := p.genesis }

/-- What `raw` says for a ledger at `p`, but for its programs, which are any values here. -/
def readGenesis (p : Place) (raw : ByteArray) : Result (Genesis × List ByteArray) := do
  let w ← written raw
  for x in w.programs do let _ ← Read.canonical (← decodeLedgerCbor x)
  let ids := (List.range w.objects.length).map (freshObjectId p.genesis)
  let resources ← w.resources.mapM (part (named p ids []) (resource p))
  let name := named p ids (resources.map (·.resourceId))
  let accounts ← w.accounts.mapM (part name account)
  let objects ← (w.objects.zip ids).mapM fun (x, id) => part name (object p id) x
  return ({ logId := p.logId, domainId := p.domainId, resources, accounts, objects },
    ← w.programs.mapM fun x => do Read.bytes (← decodeLedgerCbor x))

end GenesisForm

/-- The state that a ledger at `p` starts from, if what `raw` says is a genesis. -/
def startLedger (p : Place) (raw : ByteArray) : Result LedgerState := do
  let (g, programs) ← recode "genesis:malformed" (GenesisForm.readGenesis p raw)
  let programs ← recode "predicate:invalid_program" (programs.mapM CRL.decodeProgram)
  genesisState { g with programs }

/-- Whatever a genesis says, a ledger that starts satisfies every hypothesis of the theorems over runs. -/
theorem start_sound {p : Place} {raw : ByteArray} {s : LedgerState} (h : startLedger p raw = .ok s) :
    Good s ∧ Rooted s ∧ Bounded s := by
  simp only [startLedger, bind_ok] at h
  obtain ⟨⟨g, ps⟩, _, programs, _, h⟩ := h
  exact genesis_sound h

end ChronologLedger

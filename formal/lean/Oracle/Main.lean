import Oracle.Tree
import ChronologLedger.Review

/-!
# The conformance oracle

It decides what the tests send it: a request is a ledger's rows and the facts to run on them, each with its
context, as canonical CBOR in hex, one per line of standard input. The rules in Rust get the same bytes
(`conformance/ledger-fixtures.ts`).
-/

open ChronologLedger

namespace Oracle

abbrev JsonFields := List (String × String)

-- The only string outputs are fixed protocol labels, hex, and decimal digits.
def quote (s : String) : String := "\"" ++ s ++ "\""
def json (xs : JsonFields) : String :=
  "{" ++ String.intercalate "," (xs.map fun (k, v) => quote k ++ ":" ++ v) ++ "}"
def array (xs : List String) := "[" ++ String.intercalate "," xs ++ "]"

def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then 48+n else 87+n)
def hex (b : ByteArray) : String := String.ofList (b.toList.flatMap fun x =>
  [hexDigit (x.toNat / 16), hexDigit (x.toNat % 16)])
def hx (b : ByteArray) := quote (hex b)

def digit (c : Char) : Result Nat :=
  let n := c.toLower.toNat
  if 48 ≤ n && n ≤ 57 then .ok (n-48)
  else if 97 ≤ n && n ≤ 102 then .ok (n-87)
  else .error "invalid_hex"

def fromHex (s : String) : Result ByteArray := do
  let chars := (if s.startsWith "0x" then (s.drop 2).toString else s).toList
  if chars.length % 2 != 0 then throw "invalid_hex"
  let mut out := ByteArray.empty
  let mut high : Option Nat := none
  for c in chars do
    let d ← digit c
    match high with
    | none => high := some d
    | some h =>
      out := out.push (h * 16 + d).toUInt8
      high := none
  return out

def number (s : String) : Result Nat := do
  let some n := s.toNat? | throw "invalid_number"
  return n

def repeated (n : Nat) (x : UInt8) : ByteArray := ⟨Array.replicate n x⟩
def fixed (x : UInt8) := repeated 32 x
def key (x : UInt8) := repeated 1952 x

/-- The conformance suites' signature double (`conformance/ledger-fixtures.ts` `fixtureSign`): the
    kernel takes any verifier, and this one needs no ML-DSA-65 in Lean. -/
def fixtureSignature (by_ msg : ByteArray) := sha256 (by_ ++ msg) ++ repeated (3309-32) 0
def fixtureVerify : VerifySignature := fun by_ msg sig => fixtureSignature by_ msg == sig

/-! ## Requests -/

/-- A fact to run, with what its ledger's rules say, and what was found out for it: what programs answered, whether its findings hold, and the
    things whose state its evidence rests on. The rules in Rust did that, and those here have to ask for exactly the same. -/
structure Step where
  payload : ByteArray
  atMs : Nat
  author : Option Digest32
  openPrograms : Bool
  maxFuel : Nat
  shown : List ShownPart
  admission : Option AdmissionPolicy
  fees : Option Fees
  right : Option Right
  asked : List (Digest32 × Nat × ByteArray × Option ByteArray)
  held : List (ByteArray × ByteArray × Result Bool)
  looks : List PrincipalId
  rules : Digest32
  /-- Where others check the ledger's steps, if they do. -/
  home : Option Home := none

structure Request where
  state : LedgerState
  steps : List Step

/-- A row into the state. What a ledger starts from holds only these. -/
def readRowInto (s : LedgerState) (topic table : String) (k raw : ByteArray) : Result LedgerState := do
  let id ← fromHex (match topic.splitOn "/" with | [_, id] => id | _ => "")
  match table with
  | "balances" =>
    let amount := raw.data.toList.foldr (fun x n => x.toNat + 256 * n) 0
    unless raw == balanceRow amount do throw "oracle:row"
    return { s with accounts := ((id, k), amount) :: s.accounts }
  | "definitions" => return { s with definitions := (← decodeAs Read.descriptor raw) :: s.definitions }
  | "seat" => return { s with seats := (id, fromLowest (raw.extract 0 4), fromLowest (raw.extract 4 12)) :: s.seats }
  | "agreed" => return { s with agreed := (id, .said (fromLowest (raw.extract 0 8)) (fromLowest (raw.extract 8 16))) :: s.agreed }
  | "work" =>
    let some used := Allowance.decodeRow raw.toList | throw "oracle:row"
    return { s with shares := (id, used) :: s.shares }
  | "supply" => return { s with supply := (← decodeAs (Read.supply id) raw) :: s.supply }
  | "marks" =>
    -- Only that of a unit
    let [tx] ← decodeAs (Read.record ["txId"]) raw | throw "oracle:row"
    unless k.size == 33 && k[0]! == 2 do throw "oracle:row"
    return { s with marks := ((.supply id, .unit (k.extract 1 33)), ⟨← Read.digest tx⟩) :: s.marks }
  | "programs" => return { s with programs := (id, raw) :: s.programs }
  | "state" => return { s with said := ((id, k), raw) :: s.said }
  | "admitted" =>
    if k.size == 0 then
      return { s with admitted := (id, ← decodeAs Read.admittedRecord raw) :: s.admitted }
    else if k.size == 33 && k[0]! == 1 then
      return { s with admitCommits := ((id, k.extract 1 33), ← decodeAs Read.digest raw) :: s.admitCommits }
    else throw "oracle:row"
  | _ => throw "oracle:row"

def readShownFrom (v : CborVal) : Result ShownFrom := do
  match ← Read.kind v with
  | "source" =>
    let [_, n] ← Read.record ["kind", "name"] v | throw Read.invalid
    return .source (← Read.text n)
  | "log" =>
    let [_, l, d] ← Read.record ["kind", "logId", "domainId"] v | throw Read.invalid
    return .log (← Read.digest l) (← Read.domainId d)
  | "none" =>
    let _ ← Read.record ["kind"] v
    return .none
  | _ => throw Read.invalid

def readPathStep (v : CborVal) : Result PathStep := do
  match ← Read.kind v with
  | "text" =>
    let [_, s] ← Read.record ["kind", "value"] v | throw Read.invalid
    return .text (← Read.text s)
  | "index" =>
    let [_, n] ← Read.record ["kind", "value"] v | throw Read.invalid
    return .index (← Read.u64 n)
  | "bytes" =>
    let [_, b] ← Read.record ["kind", "value"] v | throw Read.invalid
    return .bytes (← Read.bytes b)
  | _ => throw Read.invalid

def readShownEntryRow (v : CborVal) : Result ShownEntryRow := do
  let [p, t, val] ← Read.record ["path", "taken", "value"] v | throw Read.invalid
  return ⟨← Read.list readPathStep p, ← Read.opt (Read.list readPathStep) t, ← Read.opt Read.bytes val⟩

def readShownPart (v : CborVal) : Result ShownPart := do
  let [of_, root, rows, through] ← Read.record ["of", "root", "rows", "throughMs"] v | throw Read.invalid
  return ⟨← readShownFrom of_, ← Read.digest root, ← Read.list readShownEntryRow rows, ← Read.opt Read.u64 through⟩

def readAsked (v : CborVal) : Result (Digest32 × Nat × ByteArray × Option ByteArray) := do
  let .array [program, units, question, answer] := v | throw "oracle:asked"
  return (← Read.digest program, ← Read.u32 units, ← Read.bytes question, ← Read.opt Read.bytes answer)
def readHeld (v : CborVal) : Result (ByteArray × ByteArray × Result Bool) := do
  let .array [finding, evidence, holds] := v | throw "oracle:held"
  return (← Read.bytes finding, ← Read.bytes evidence, ← match holds with
    | .bool b => pure (.ok b)
    | .text code => pure (.error code)
    | _ => throw "oracle:held")
def readRight (v : CborVal) : Result Right := do
  let .array [through, rows] := v | throw "oracle:right"
  return ⟨← Read.u64 through, ← Read.list readShownEntryRow rows⟩
def readStep (x : CborVal × CborVal) : Result Step := do
  let .array (payload :: at_ :: _fact :: author :: programs :: fuel :: more) := x.1 | throw "oracle:step"
  -- What a suite does not speak of is not there
  let [shownVal, admissionVal, feesVal, rightVal] := more ++ [CborVal.array [], .null, .null, .null].drop more.length | throw "oracle:step"
  let .array [asked, held, looks, rules] := x.2 | throw "oracle:step"
  return {
    payload := ← Read.bytes payload, atMs := ← Read.u64 at_, author := ← Read.opt Read.digest author,
    openPrograms := ← Read.flag programs, maxFuel := ← Read.u64 fuel,
    shown := ← Read.list readShownPart shownVal,
    admission := ← Read.opt Read.admissionPolicy admissionVal,
    fees := ← Read.opt Read.fees feesVal, right := ← Read.opt readRight rightVal,
    asked := ← Read.list readAsked asked, held := ← Read.list readHeld held, looks := ← Read.list Read.digest looks, rules := ← Read.digest rules }

def readRequest (raw : ByteArray) : Result Request := do
  let .array [logId, domainId, checkable, rows, steps, found] ← decodeLedgerCbor raw | throw "oracle:request"
  let (.array rows, .array steps, .array found) := (rows, steps, found) | throw "oracle:request"
  unless steps.length == found.length do throw "oracle:request"
  let state ← rows.foldlM (fun s row => do
    let .array [topic, table, k, v] := row | throw "oracle:row"
    readRowInto s (← Read.text topic) (← Read.text table) (← Read.bytes k) (← Read.bytes v)) { logId := ← Read.digest logId, domainId := ← Read.domainId domainId }
  -- A home that nothing in the suites is shown of, as the Rust built for this machine has it
  let home := if ← Read.flag checkable then some (Home.mk ⟨Array.replicate 32 0⟩ state.domainId none) else none
  return ⟨state, ← (steps.zip found).mapM fun x => do return { ← readStep x with home }⟩

/-- How the state of a ledger is committed to: Chronolog's tree, with room for any witness that fits in an import. -/
def tree : Commitment := StateTree.commitment StateTrees.wide

/-- The root of the state that a ledger starts from, or why its genesis is refused. Asked with the log's id, the
    domain, the creator's principal and the genesis as it is written. -/
def answerGenesis (raw : ByteArray) : Result String := do
  let .array [logId, domainId, creator, genesis] ← decodeLedgerCbor raw | throw "oracle:genesis"
  let place : Place := ⟨← Read.digest logId, ← Read.domainId domainId, ← Read.digest creator⟩
  match startLedger place (← Read.bytes genesis) with
  | .ok s => return json [("code", quote "accepted"), ("root", hx (← s.root tree))]
  | .error e => return json [("code", quote e)]

/-! ## Running them -/

/-- What a fact brings: its transaction, the bytes of that, and what is to show the findings among its statements. -/
structure Brought where
  transaction : Transaction
  bytes : Nat
  evidence : List ByteArray
  pays : Option PaysFee

def readTransaction (v : CborVal) : Result Transaction := do
  let [intent, statements] ← Read.record ["intent", "statements"] v | throw Read.invalid
  return ⟨← Read.transitionIntent intent, ← Read.list Read.statement statements⟩

/-- Opens the payload. What costs too much by its bytes alone is not read, and what cannot be read counts its bytes. -/
def Step.open_ (x : Step) : Except (String × Nat) Brought :=
  let raw := decodeLedgerCbor x.payload >>= fun v => do
    let [p, t, evidence] ← Read.record ["pays", "transaction", "evidence"] v | throw Read.invalid
    return (← Read.opt Read.paysFee p, ← Read.bytes t, ← Read.list Read.bytes evidence)
  let bytes := match raw with
    | .ok (_, t, evidence) => bytesCost t.size evidence
    | .error _ => bytesCost x.payload.size []
  if x.maxFuel < bytes then .error ("bounds:exceeded", bytes)
  else match raw >>= fun (pays, t, evidence) => do
      unless evidence.length ≤ maxStatements && evidence.all (·.size ≤ maxPartBytes) do throw Read.invalid
      return { transaction := ← decodePart readTransaction t, bytes := t.size, evidence, pays : Brought } with
    | .ok b => .ok b
    | .error _ => .error (Read.invalid, bytes)

/-- What a program said when it was asked just this. Whatever nobody asked it in Rust shows as an answer that no program of the suites gives. -/
def Step.answers (x : Step) : Answers := fun program units question =>
  match x.asked.find? fun (p, u, q, _) => p == program && u == units && q == question with
  | some (_, _, _, answer) => answer
  | none => (encodeLedgerCbor (fields [("kind", .text "no"), ("number", .uint (2 ^ 32 - 1))])).toOption
def Step.context (x : Step) (b : Brought) : BatchContext := {
  effectiveTimeMs := x.atMs, author := x.author, rules := x.rules
  openPrograms := x.openPrograms, maxFuel := x.maxFuel, verify := fixtureVerify, answers := x.answers, commits := tree,
  statements := b.transaction.statements, shown := x.shown, bytes := b.bytes, admission := x.admission, fees := x.fees, pays := b.pays, right := x.right, home := x.home
  findings := some {
    evidence := b.evidence, looks := x.looks
    holds := fun _ finding evidence => match x.held.find? fun (f, e, _) => f == finding && e == evidence with
      | some (_, _, holds) => holds
      | none => .error "oracle:not_looked_at" } }

/-- What the bytes alone say: the most it can count, and the most memory it can take. -/
def Step.most (x : Step) : Nat × Nat := match x.open_ with
  | .error (_, bytes) => (bytes, roomFor x.payload.size 0)
  | .ok b => let body := b.transaction.intent.body
    ((x.context b).count body, roomFor (body.brings x.payload.size) (body.mostRows x.looks.length + if b.pays.isSome then feeRows else 0))

/-- What whoever puts entries in order is told of its topics. -/
def Step.told (x : Step) : List TopicUse := match x.open_ with
  | .error _ => []
  | .ok b => let body := b.transaction.intent.body; match txId body with
    | .ok id => toldUses ((x.context b).uses body id) body id x.looks
    | .error _ => []

/-- One step's outcome, and the state after it. -/
def runStep (s : LedgerState) (x : Step) : Result (LedgerState × String) := do
  let row (s : LedgerState) (code : String) (stage fuel : Nat) (lasts : Bool) : Result (LedgerState × String) := do
    pure (s, json [("code", quote code), ("stage", toString stage), ("fuel", toString fuel), ("lasts", toString lasts), ("most", array [toString x.most.1, toString x.most.2]),
      ("uses", array (x.told.map fun t => array [quote t.name, quote t.how, toString t.turn])), ("root", hx (← s.root tree))])
  match x.open_ with
  | .error (code, bytes) => row s code 0 bytes (lasts code 0)
  | .ok b =>
    let e := enter (x.context b) s b.transaction.intent
    row e.state e.outcome.code e.outcome.stage e.outcome.fuel e.lasts

def runRequest (r : Request) : Result String := do
  let (_, rows) ← r.steps.foldlM (fun (s, rows) x => do
    let (t, row) ← runStep s x
    return (t, rows ++ [row])) (r.state, ([] : List String))
  return array rows

/-! ## Encodings and ids -/

/-- A decoded intent body, encoded again, with every id derived from it. -/
def describeTx (raw : ByteArray) : Result JsonFields := do
  let b ← decodeAs Read.intentBody raw
  let id ← txId b
  return [("cbor", hx (← encodeLedgerCbor (encodeIntentBody b))), ("txId", hx id), ("planId", hx (← planId b)), ("sigPayload", hx (sigPayload b.logId b.domainId id))]

def describeStatement (raw : ByteArray) : Result JsonFields := do
  let s ← decodeAs Read.statement raw
  return [("digest", hx (← statementDigest s.core))]

/-- What somebody is shown (`Review.lean`): the lines of a transition, first those of its signers and then those that its accounts are told to let go, with what
    they come to for some accounts. Asked with the body, the rows that were laid as the window knows them, those takes, and the accounts. -/
def describeReview (raw : ByteArray) : Result String := do
  let .array [body, rows, gives, keys] ← decodeLedgerCbor raw | throw "oracle:review"
  let b ← decodeAs Read.intentBody (← Read.bytes body)
  let key (v : CborVal) : Result AccountKey := do
    let .array [p, r] := v | throw "oracle:review"
    return (← Read.digest p, ← Read.digest r)
  let known ← Read.list (fun v => do
    let .array [id, k] := v | throw "oracle:review"
    return (← Read.digest id, ← key k)) rows
  let told := (← Read.list Read.gives gives).mapM (Review.Gives.go b.sources)
  let some told := told | return json [("code", quote "unexplained")]
  let some ls := Review.lines (known.lookup ·) b.sources (b.gos (← txId b) ++ told) | return json [("code", quote "unexplained")]
  let origin : Review.Origin → String
    | .free k => json [("kind", quote "free"), ("owner", hx k.1)]
    | .laid k => json [("kind", quote "laid"), ("owner", hx k.1)]
    | .made _ => json [("kind", quote "made")]
  return json [("code", quote "shown"),
    ("lines", array (ls.map fun l => json [("from", origin l.from_), ("resourceId", hx l.from_.what), ("amount", quote (toString l.amount)),
      ("to", match l.to_ with | .one p => hx p | .supply _ => "null"), ("free", toString l.free)])),
    ("sums", array ((← Read.list key keys).map fun k => json [("leaves", quote (toString (Review.leaves k ls))), ("arrives", quote (toString (Review.arrives k ls)))]))]

/-- What reads one hex value per line of standard input. -/
def lineCommand (name : String) (raw : ByteArray) : Result (List String) := do
  match name with
  | "run" => return [← runRequest (← readRequest raw)]
  | "genesis" => return [← answerGenesis raw]
  | "tx" => return [json (← describeTx raw)]
  | "review" => return [← describeReview raw]
  | "statement" => return [json (← describeStatement raw)]
  | "tree-root" | "tree-get" | "tree-edit" => return [← StateTrees.request name raw]
  | _ => throw "invalid_command"

end Oracle

def finish : Result (List String) → IO UInt32
  | .ok rows => do
    for row in rows do IO.println row
    return 0
  | .error msg => do
    IO.println (Oracle.json [("error", Oracle.quote msg)])
    return 1

def main (args : List String) : IO UInt32 := do
  if let ["tree-check", file] := args then return ← finish (.ok [Oracle.StateTrees.check (← IO.FS.readFile file)])
  if let ["tree-cases", file] := args then return ← finish (.ok [Oracle.StateTrees.cases (← IO.FS.readFile file)])
  let [name] := args | return ← finish (.error "invalid_command")
  let input ← (← IO.getStdin).readToEnd
  for line in (input.splitOn "\n").filter (· ≠ "") do
    let code ← finish (do Oracle.lineCommand name (← Oracle.fromHex line))
    unless code == 0 do return code
  return 0

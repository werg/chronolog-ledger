import Oracle.Tree
import ChronologLedger.Review
import ChronologLedger.StateTreeRows

/-!
# The conformance oracle (`rules` + `book` + `contracts`, Spec 11 §2)

Decides requests sent as canonical CBOR in hex, one per line of stdin.
The Rust oracle (`crates/rules/oracle`) gets the same bytes.
-/

open ChronologLedger

namespace Oracle

abbrev JsonFields := List (String × String)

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

/-! ## Requests -/

/-- What a contract said when it was asked this, or the word with which it or Chronolog's runner refused. -/
structure Asked where
  program : Digest32
  fuel : Nat
  question : ByteArray
  mine : ByteArray
  said : Result ByteArray

structure Step where
  payload : ByteArray
  author : Option PrincipalId
  atMs : Nat
  maxFuel : Nat
  bookFrom : Option Nat
  shown : List ShownPart
  /-- Whose signatures hold: `(by, message, signature)`. -/
  signed : List (ByteArray × ByteArray × ByteArray)
  asked : List Asked
  /-- What the contracts wrote in their own topics. -/
  writes : List (PrincipalId × ByteArray × Option ByteArray)
  rules : Digest32
  /-- Child topics whose program row was reclaimed via `judged.over = true` (C11). -/
  ended : List PrincipalId := []
  home : Option Home := none

structure Request where
  state : LedgerState
  steps : List Step

def head (raw : ByteArray) (at_ : Nat) : Result (Nat × Nat × Nat) :=
  recode "oracle:row" ((StateTree.cborHead raw at_).mapError fun _ => "")

/-- What Chronolog keeps of which program stands somewhere. -/
def readProgramRow (raw : ByteArray) : Result ProgramRow := do
  let [p, c, n] ← decodeAs (Read.record ["program", "config", "notice"]) raw | throw "oracle:row"
  return ⟨← Read.digest p, ← Read.bytes c, ← Read.u64 n⟩

/-- What the book is told each time: how much one deal may take, and the notice for what begins in it. -/
def bookConfig (book : ProgramRow) : Result (Nat × Nat) := do
  let [_format, fuel, notice, _checkable] ← decodeAs (Read.record ["format", "maxFuel", "noticeMs", "checkable"]) book.config | throw "oracle:no_book"
  return (← Read.u64 fuel, ← Read.u64 notice)

/-- Read an initial row into `LedgerState`. -/
def readRowInto (s : LedgerState) (topic table : String) (k raw : ByteArray) : Result LedgerState := do
  if topic == "book" && table == "program" then return { s with programs := (none, ← readProgramRow raw) :: s.programs }
  let [kind_, idHex] := topic.splitOn "/" | throw "oracle:row"
  let id ← fromHex idHex
  match kind_, table with
  | "account", "balances" =>
    let amount ← match ← head raw 0 with
      | (0, n, _) => pure n
      | (6, 2, size) => do
        let (2, _, more) ← head raw size | throw "oracle:row"
        pure (fromBigEndian (raw.extract (size + more) raw.size))
      | _ => throw "oracle:row"
    unless raw == numberBytes amount && amount != 0 do throw "oracle:row"
    return { s with accounts := ((id, k), amount) :: s.accounts }
  | "asset", "definitions" => return { s with definitions := (← decodeAs Read.descriptor raw) :: s.definitions }
  | "supply", "supply" => return { s with supply := (← decodeAs (Read.supply id) raw) :: s.supply }
  | "supply", "marks" =>
    let [tx] ← decodeAs (Read.record ["txId"]) raw | throw "oracle:row"
    unless k.size == 33 && k[0]! == 2 do throw "oracle:row"
    return { s with marks := ((.supply id, .unit (k.extract 1 33)), ⟨← Read.digest tx⟩) :: s.marks }
  | "state", "program" => return { s with programs := (some id, ← readProgramRow raw) :: s.programs }
  | "state", "state" => return { s with states := ((id, k), raw) :: s.states }
  | _, _ => throw "oracle:row"

def readShownFrom (v : CborVal) : Result ShownFrom := do
  match ← Read.kind v with
  | "source" =>
    let [_, n] ← Read.record ["kind", "name"] v | throw Read.invalid
    return .source (← Read.text n)
  | "log" =>
    let [_, l, d] ← Read.record ["kind", "logId", "domainId"] v | throw Read.invalid
    return .log (← Read.digest l) (← Read.domainId d)
  | "self" =>
    let [_, d] ← Read.record ["kind", "domainId"] v | throw Read.invalid
    return .self (← Read.domainId d)
  | "none" =>
    let _ ← Read.record ["kind"] v
    return .none
  | _ => throw Read.invalid

def readStepKey (v : CborVal) : Result StepKey := do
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

def readPathStep (v : CborVal) : Result PathStep := do
  let of_ (kind : String) : Result StepKey := do
    let [_, k] ← Read.record ["kind", "step"] v | throw Read.invalid
    if (← Read.kind v) == kind then readStepKey k else throw Read.invalid
  match ← Read.kind v with
  | "amount" => return .amount (← of_ "amount")
  | "amounts" => return .amounts (← of_ "amounts")
  | _ => return match ← readStepKey v with
    | .text s => .text s
    | .index n => .index n
    | .bytes b => .bytes b

def readShownEntryRow (v : CborVal) : Result ShownEntryRow := do
  let [p, t, val] ← Read.record ["path", "taken", "value"] v | throw Read.invalid
  return ⟨← Read.list readPathStep p, ← Read.opt (Read.list readPathStep) t, ← Read.opt Read.bytes val⟩

def readShownZk (v : CborVal) : Result ShownZk := do
  let [to_, mark, depth, least, scope, shape, taken, msgKind, purpose, listRoot, verifier, anchorPath, cohortsMask, validAtMinute, secretBeforeMinute, memberSinceMaxMinute] ←
    Read.record ["to", "mark", "depth", "least", "scope", "shape", "taken", "msgKind", "purpose", "listRoot", "verifier", "anchorPath", "cohortsMask", "validAtMinute", "secretBeforeMinute", "memberSinceMaxMinute"] v
    | throw Read.invalid
  return {
    verifier := ← Read.text verifier
    shape := ← Read.text shape
    anchorPath := ← Read.list readPathStep anchorPath
    depth := ← Read.u64 depth
    listRoot := ← Read.digest listRoot
    mark := ← Read.digest mark
    scope := ← Read.digest scope
    cohortsMask := ← Read.u64 cohortsMask
    validAtMinute := ← Read.u64 validAtMinute
    secretBeforeMinute := ← Read.u64 secretBeforeMinute
    memberSinceMaxMinute := ← Read.u64 memberSinceMaxMinute
    least := ← Read.amount least
    msgKind := ← Read.u64 msgKind
    to := ← Read.u64 to_
    purpose := ← Read.bytes purpose
    taken := ← Read.opt (Read.list readPathStep) taken
  }

def readShownPart (v : CborVal) : Result ShownPart := do
  match Read.record ["of", "root", "rows", "throughMs"] v with
  | .ok [of_, root, rows, through] =>
    return ⟨← readShownFrom of_, ← Read.digest root, ← Read.list readShownEntryRow rows, ← Read.opt Read.u64 through, none⟩
  | _ =>
    let [of_, zk, root, rows, through] ← Read.record ["of", "zk", "root", "rows", "throughMs"] v | throw Read.invalid
    return ⟨← readShownFrom of_, ← Read.digest root, ← Read.list readShownEntryRow rows, ← Read.opt Read.u64 through, some (← readShownZk zk)⟩

def readSigned (v : CborVal) : Result (ByteArray × ByteArray × ByteArray) := do
  let .array [by_, message, signature] := v | throw "oracle:signed"
  return (← Read.bytes by_, ← Read.bytes message, ← Read.bytes signature)

def readAsked (v : CborVal) : Result Asked := do
  let .array [program, fuel, question, mine, said] := v | throw "oracle:asked"
  let said ← match said with
    | .text code => pure (.error code)
    | v => (Read.bytes v).map .ok
  return ⟨← Read.digest program, ← Read.u32 fuel, ← Read.bytes question, ← Read.bytes mine, said⟩

def readWrite (v : CborVal) : Result (PrincipalId × ByteArray × Option ByteArray) := do
  let .array [id, k, val] := v | throw "oracle:write"
  return (← Read.digest id, ← Read.bytes k, ← Read.opt Read.bytes val)

def readStep (x : CborVal × CborVal) : Result Step := do
  let .array [payload, author, at_, _fact, fuel, from_, shown, _declared] := x.1 | throw "oracle:step"
  let .array [signed, asked, writes, rules, ended] := x.2 | throw "oracle:step"
  return {
    payload := ← Read.bytes payload, author := ← Read.opt Read.digest author, atMs := ← Read.u64 at_, maxFuel := ← Read.u64 fuel, bookFrom := ← Read.opt Read.u64 from_,
    shown := ← Read.list readShownPart shown, signed := ← Read.list readSigned signed, asked := ← Read.list readAsked asked,
    writes := ← Read.list readWrite writes, rules := ← Read.digest rules, ended := ← Read.list Read.digest ended }

def readHome (v : CborVal) : Result Home := do
  let [logId, source, domainId] ← Read.record ["logId", "source", "domainId"] v | throw "oracle:home"
  return { logId := ← Read.digest logId, domainId := ← Read.domainId domainId, source := ← Read.opt Read.text source }

def readRequest (raw : ByteArray) : Result Request := do
  let .array [logId, domainId, _module, home, rows, steps, found] ← decodeLedgerCbor raw | throw "oracle:request"
  let (.array rows, .array steps, .array found) := (rows, steps, found) | throw "oracle:request"
  unless steps.length == found.length do throw "oracle:request"
  let state ← rows.foldlM (fun s row => do
    let .array [topic, table, k, v] := row | throw "oracle:row"
    readRowInto s (← Read.text topic) (← Read.text table) (← Read.bytes k) (← Read.bytes v)) { logId := ← Read.digest logId, domainId := ← Read.domainId domainId }
  let home ← Read.opt readHome home
  return ⟨state, ← (steps.zip found).mapM fun x => do return { ← readStep x with home }⟩

def tree : Commitment := StateTree.commitment StateTrees.wide

def answerGenesis (raw : ByteArray) : Result String := do
  let .array [logId, domainId, creator, book, genesis] ← decodeLedgerCbor raw | throw "oracle:genesis"
  let book : ProgramRow ← readProgramRow (← Read.bytes book)
  discard <| bookConfig book
  match startLedger ⟨← Read.digest logId, ← Read.domainId domainId, ← Read.digest creator⟩ (← Read.bytes genesis) with
  | .ok s =>
    let s := { s with programs := (none, book) :: s.programs }
    return json [("code", quote "accepted"), ("root", hx (← s.root tree)), ("bookRoot", hx (← s.bookRoot tree))]
  | .error e => return json [("code", quote e)]

/-! ## Running steps -/

structure Brought where
  entry : Entry
  statements : List SignedStatement
  /-- Of each contract that is asked, whom it wants to see among the signers. -/
  needs : List (List PrincipalId)
  bookBytes : Nat
  /-- What the book is told that the rules' part is, and whether it is that. -/
  ownDigest : Digest32
  matched : Bool
  changesEmpty : Bool
  freezeAssetsOk : Bool

/-- The entry, read as the rules and the book read it. What the deal says of a contract's topics, and what the book's part of itself, is Chronolog's runner's to hold them to. -/
def readPayload (payload : ByteArray) : Result Brought := do
  let [ownVal, bookVal, places] ← Read.record ["own", "book", "signatures"] (← recode Read.invalid (decodeLedgerCbor payload)) | throw Read.invalid
  let [may, input, _other] ← Read.record ["fuel", "input", "other"] bookVal | throw Read.invalid
  let bookBytes ← Read.bytes input
  -- Rules that are told nothing are told so by nothing, and in no other way
  let nothing ← ownHash {}
  let (own, told) ← match ← Read.opt Read.bytes ownVal with
    | none => pure ({}, nothing)
    | some bytes => do
      if sha256 bytes = nothing then throw Read.invalid
      pure (← decodePart Read.own bytes, sha256 bytes)
  let [ownDigest, deal, needs, brings, changesVal, statements, freezeAssetsVal] ←
    Read.record ["own", "deal", "needs", "brings", "changes", "statements", "freezeAssets"] (← recode Read.invalid (decodeLedgerCbor bookBytes)) | throw Read.invalid
  let changesEmpty ← match changesVal with
    | .array xs => pure xs.isEmpty
    | _ => throw Read.invalid
  let freezeAssets ← Read.list Read.digest freezeAssetsVal
  let expectedFreezeAssets := ((own.freezes.map (·.of_.resourceId)).mergeSort fun a b => !bytesLT b a).eraseDups
  let below (v : CborVal) : Result (List PrincipalId) := do
    let [_uses, signers] ← Read.record ["uses", "signers"] v | throw Read.invalid
    Read.list Read.digest signers
  let entry : Entry := ⟨← Read.deal deal, own, ← Read.list (Read.opt Read.signature) places, ← Read.list Read.bytes brings, ← Read.u32 may⟩
  let ownDigest := (← Read.opt Read.digest ownDigest).getD nothing
  return {
    entry, statements := ← Read.list Read.statement statements, needs := ← Read.list below needs,
    bookBytes := bookBytes.size, ownDigest, matched := told = ownDigest,
    changesEmpty, freezeAssetsOk := freezeAssets == expectedFreezeAssets }

def Step.answers (x : Step) : Answers := fun program fuel question mine =>
  match x.asked.find? fun a => a.program == program && a.fuel == fuel && a.question == question && a.mine == mine with
  | some a => a.said
  | none => .error "oracle:never_asked"

def Step.context (x : Step) (b : Brought) (bookMaxFuel : Nat) : BatchContext := {
  effectiveTimeMs := x.atMs, rules := x.rules, maxFuel := x.maxFuel, bookMaxFuel, author := x.author, bookFrom := x.bookFrom,
  verify := fun by_ message signature => x.signed.contains (by_, message, signature),
  answers := x.answers, commits := tree, statements := b.statements, needs := b.needs, shown := x.shown,
  bookBytes := b.bookBytes, entryBytes := x.payload.size, home := x.home }

def applyWrites (ts : States) (ws : List (PrincipalId × ByteArray × Option ByteArray)) : States :=
  ws.foldl (fun acc (id, k, v) => match v with | some bytes => put acc (id, k) bytes | none => acc.filter (·.1 ≠ (id, k))) ts

def runStep (s : LedgerState) (x : Step) : Result (LedgerState × String) := do
  let row (s : LedgerState) (code : String) (stage fuel : Nat) (lasts : Bool) (uses : List TopicUse) : Result (LedgerState × String) := do
    pure (s, json [("code", quote code), ("stage", toString stage), ("fuel", toString fuel), ("lasts", toString lasts),
      ("uses", array (uses.map fun t => array [quote t.name, quote t.how, toString t.turn])),
      ("root", hx (← s.root tree)), ("bookRoot", hx (← s.bookRoot tree))])
  match readPayload x.payload with
  | .error code => row s code 1 (bytesCost x.payload.size) (lasts code 1) []
  | .ok b =>
    let some book := s.programs.lookup none | throw "oracle:no_book"
    let (bookMaxFuel, noticeMs) ← bookConfig book
    let ctx := x.context b bookMaxFuel
    let d := b.entry.deal
    let ownTopics := ownTopicsOf d b.entry.own
    let ownOk := ownTopics.length ≤ maxNamed
    let baseFuel := if ownOk then ctx.counted b.entry else bytesCost x.payload.size
    let raw : Outcome := if b.matched then transition ctx s b.entry else .rejected "intent:malformed_inputs" 1 baseFuel
    let o : Outcome := match raw with
      | .rejected code 1 _ =>
        -- Keep earlier stage-1 refusals (`other_rules`, `bounds`, `import:not_checkable`, `book:stays`) ahead of `changes`/`freezeAssets`
        if code ∈ ["intent:other_rules", "bounds:exceeded", "import:not_checkable", "book:stays"] then .rejected code 1 baseFuel
        else if !b.changesEmpty then .rejected "intent:malformed_inputs" 1 baseFuel
        else if !b.freezeAssetsOk then .rejected "freeze:malformed" 1 baseFuel
        else .rejected code 1 baseFuel
      | _ =>
        if !b.changesEmpty then .rejected "intent:malformed_inputs" 1 baseFuel
        else if !b.freezeAssetsOk then .rejected "freeze:malformed" 1 baseFuel
        else match raw with
          | .accepted a => .accepted { a with fuel := baseFuel }
          | .rejected code stage _ => .rejected code stage baseFuel
    let uses := match txId d b.ownDigest with
      | .ok _ =>
        if ctx.count b.entry > ctx.maxFuel || !ownOk then []
        else if withinBounds ctx b.entry ∧ canBeShown ctx b.entry ∧ (d.asks.map (·.at_)).Nodup then toldUses (ctx.uses d b.entry.own) d
        -- A deal that the book can't take asks nobody
        else toldUses ownTopics { d with asks := [] }
      | .error _ => []
    -- What begins has its program from Chronolog's runner, what ends drops its row, and what a contract keeps it wrote itself
    let next := match o with
      | .accepted a =>
        let begun := d.asks.filterMap fun (ask : Ask) => ask.first.map fun _ => (some ask.at_, (⟨ask.program, .empty, noticeMs⟩ : ProgramRow))
        let programs := (begun ++ a.next.programs).filter fun (id, _) => match id with | some p => !x.ended.contains p | none => true
        { a.next with states := applyWrites a.next.states x.writes, programs }
      | .rejected .. => s
    row next o.code o.stage o.fuel (lasts o.code o.stage) uses

def runRequest (r : Request) : Result String := do
  let (_, rows) ← r.steps.foldlM (fun (s, rows) x => do
    let (t, row) ← runStep s x
    return (t, rows ++ [row])) (r.state, ([] : List String))
  return array rows

/-! ## Encodings and ids -/

/-- A `[deal, own]` 2-tuple, encoded again with `tx/v3`, `plan/v2`, and `tx-sig/v1`. -/
def describeTx (raw : ByteArray) : Result JsonFields := do
  let .array [dealVal, ownVal] ← decodeLedgerCbor raw | throw Read.invalid
  let d ← Read.deal dealVal
  let own ← Read.digest ownVal
  let id ← txId d own
  return [("cbor", hx (← encodeLedgerCbor (encodeDeal d))), ("txId", hx id), ("planId", hx (← planId d own)), ("sigPayload", hx (sigPayload d.logId d.domainId id))]

def describeStatement (raw : ByteArray) : Result JsonFields := do
  let s ← decodeAs Read.statement raw
  return [("digest", hx (← statementDigest s.core))]

def describeReview (raw : ByteArray) : Result String := do
  let .array [dealVal, ownVal, gives, keys] ← decodeLedgerCbor raw | throw "oracle:review"
  let d ← decodeAs Read.deal (← Read.bytes dealVal)
  discard <| Read.digest ownVal
  let key (v : CborVal) : Result AccountKey := do
    let .array [p, r] := v | throw "oracle:review"
    return (← Read.digest p, ← Read.digest r)
  let told ← Read.list Read.give gives
  let some ls := Review.lines d.sources (d.gives ++ told) | return json [("code", quote "unexplained")]
  let origin : Review.Origin → String
    | .account k => json [("kind", quote "account"), ("owner", hx k.1)]
    | .made _ => json [("kind", quote "made")]
  return json [("code", quote "shown"),
    ("lines", array (ls.map fun l => json [("from", origin l.from_), ("resourceId", hx l.from_.what), ("amount", quote (toString l.amount)),
      ("to", match l.to_ with | .account p => hx p | .supply _ => "null")])),
    ("sums", array ((← Read.list key keys).map fun k => json [("leaves", quote (toString (Review.leaves k ls))), ("arrives", quote (toString (Review.arrives k ls)))]))]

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

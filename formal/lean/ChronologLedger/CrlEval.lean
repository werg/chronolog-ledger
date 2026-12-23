import ChronologLedger.CrlAst

namespace ChronologLedger.CRL

/-- At the interpreter boundary a value is its schema-checked canonical CBOR tree.
    The checked node supplies the distinction between U256 and Bytes32. -/
abbrev Val := CborVal
abbrev Env := List Val

inductive Outcome where
  | accept | reject (code : UInt32)
  deriving BEq

inductive EvalResult where
  | ok (v : Val)
  | done (o : Outcome)
  | typeErr

structure TransitionContext where
  target : Val
  redeemerVal : Val
  targetDatumVal : Val
  logId : Digest32
  domainIdHash : Digest32
  txId : Digest32
  planId : Digest32
  /-- The digest of the running program itself. -/
  programRef : Digest32
  authorityCutMs : Nat
  effectiveTimeMs : Nat
  inputs : List Val
  refInputs : List Val
  outputs : List Val
  resourceDeltas : List Val
  signers : List PrincipalId
  caps : Table
  imports : List Val
  statements : List Val
  acts : List Val
  accounts : List Val

def someVal (v : Val) : Val := .array [.uint 1, v]
def variantVal (name : String) (payload : Val) : Val := .array [.text name, payload]

def conformsAt : Nat → Ty → Val → Bool
  | 0, _, _ => false
  | d+1, t, v =>
    match t, v with
    | .bool, .bool _ => true
    | .u64, .uint n => n < 2^64
    | .u256, .bytes bs | .bytes32, .bytes bs => bs.size == 32
    | .bytes n, .bytes bs => bs.size ≤ n
    | .option _, .null => true
    | .option a, .array [.uint 1, x] => conformsAt d a x
    | .vec a n, .array xs => xs.length ≤ n && xs.all (conformsAt d a)
    | .record fs, .map kvs =>
      fs.length == kvs.length && fs.all fun (k, a) => (v.field? k).any (conformsAt d a)
    | .variant cs, .array [.text tag, x] => (cs.lookup tag).any (fun a => conformsAt d a x)
    | _, _ => false

def conforms := conformsAt 33

def checkContext (p : Program) (c : TransitionContext) : Bool :=
  let vs : List (Ty × Val) := [(targetTy, c.target), (p.redeemerTy, c.redeemerVal),
    (p.datumTy, c.targetDatumVal), (.bytes32, .bytes c.logId), (.bytes32, .bytes c.domainIdHash),
    (.bytes32, .bytes c.txId), (.bytes32, .bytes c.planId), (.bytes32, .bytes c.programRef),
    (.u64, .uint c.authorityCutMs), (.u64, .uint c.effectiveTimeMs),
    (.vec objectTy 32, .array c.inputs), (.vec objectTy 32, .array c.refInputs),
    (.vec outputTy 32, .array c.outputs), (.vec deltaTy 16, .array c.resourceDeltas),
    (.vec .bytes32 16, byteStrings c.signers), (.vec importTy 8, .array c.imports),
    (.vec statementTy 16, .array c.statements), (.vec actTy 16, .array c.acts),
    (.vec accountTy 64, .array c.accounts)]
  let caps := CborVal.array (c.caps.map fun (p, t) => byteStrings [p,t])
  vs.all (fun (t, v) => conforms t v) && c.caps.length ≤ 256 &&
    c.caps.all (fun (k,v) => k.size == 32 && v.size ≤ 64) &&
    match encodeLedgerCbor (.array (caps :: vs.map Prod.snd)) with
    | .ok b => b.size ≤ 65536
    | .error _ => false

def asNat : Val → Option Nat
  | .uint n => some n
  | .bytes b => some (fromBigEndian b)
  | _ => none

def arith (op : Expr) (x y : Val) (denom : Val := .uint 1) : EvalResult :=
  match asNat x, asNat y, asNat denom with
  | some a, some b, some d =>
    let wide := match x with | .bytes _ => true | _ => false
    let opt := fun (n : Nat) =>
      if n < (if wide then 2^256 else 2^64) then
        someVal (if wide then .bytes (bigEndian 32 n) else .uint n)
      else CborVal.null
    match op with
    | .lt .. => .ok (.bool (a < b))
    | .le .. => .ok (.bool (a ≤ b))
    | .addChecked .. => .ok (opt (a+b))
    | .subChecked .. => .ok (if a < b then .null else opt (a-b))
    | .mulChecked .. => .ok (opt (a*b))
    | .divFloor .. => .ok (if b == 0 then .null else opt (a/b))
    | .mulDivFloor .. => .ok (if d == 0 then .null else opt (a*b/d))
    | _ => .typeErr
  | _, _, _ => .typeErr

def getResult : Option Val → EvalResult
  | some v => .ok v
  | none => .typeErr

set_option maxHeartbeats 800000 in
def simple (ctx : TransitionContext) (env : Env) (op : Expr) (argTy : Ty) (args : List Val) :
    EvalResult :=
  match op, args with
  | .litBool b, _ => .ok (.bool b)
  | .litU64 n, _ => .ok (.uint n.toNat)
  | .litU256 n, _ => .ok (.bytes (bigEndian 32 n))
  | .litBytes32 b, _ | .litBytes b _, _ => .ok (.bytes b)
  | .var i, _ => getResult env[i]?
  | .noneOf _, _ => .ok .null
  | .someOf _, [x] => .ok (someVal x)
  | .mkRecord (.record fs) _, xs => .ok (fields ((fs.map Prod.fst).zip xs))
  | .getField _ i, [x] => getResult (do
      let .record fs := argTy | none
      let (name, _) ← fs[i]?
      x.field? name)
  | .mkVariant (.variant cs) i _, [x] => getResult (cs[i]?.map fun (tag, _) => variantVal tag x)
  | .emptyVec .., _ => .ok (.array [])
  | .vecLen _, [.array xs] => .ok (.uint xs.length)
  | .vecGet .., [.array xs, .uint i] => .ok ((xs[i]?.map someVal).getD .null)
  | .not _, [.bool b] => .ok (.bool (!b))
  | .widenU64ToU256 _, [.uint n] => .ok (.bytes (bigEndian 32 n))
  | .mulDivFloor .., [x,y,d] => arith op x y d
  | .ctxTarget, _ => .ok ctx.target
  | .ctxRedeemer, _ => .ok ctx.redeemerVal
  | .ctxInputs, _ => .ok (.array ctx.inputs)
  | .ctxRefInputs, _ => .ok (.array ctx.refInputs)
  | .ctxOutputs, _ => .ok (.array ctx.outputs)
  | .ctxSigners, _ => .ok (byteStrings ctx.signers)
  | .ctxResourceDeltas, _ => .ok (.array ctx.resourceDeltas)
  | .ctxImports, _ => .ok (.array ctx.imports)
  | .ctxStatements, _ => .ok (.array ctx.statements)
  | .ctxActs, _ => .ok (.array ctx.acts)
  | .ctxAccounts, _ => .ok (.array ctx.accounts)
  | .ctxEffectiveTimeMs, _ => .ok (.uint ctx.effectiveTimeMs)
  | .ctxAuthorityCutMs, _ => .ok (.uint ctx.authorityCutMs)
  | .ctxLogId, _ => .ok (.bytes ctx.logId)
  | .ctxDomainIdHash, _ => .ok (.bytes ctx.domainIdHash)
  | .ctxTxId, _ => .ok (.bytes ctx.txId)
  | .ctxPlanId, _ => .ok (.bytes ctx.planId)
  | .ctxProgramRef, _ => .ok (.bytes ctx.programRef)
  | .accept, _ => .done .accept
  | .reject code, _ => .done (.reject code)
  | _, [x,y] => arith op x y
  | _, _ => .typeErr

/-- A compositional cost derivation. The index is computed without inspecting the environment. -/
structure Measured (α : Type) (limit : Nat) where
  value : α
  steps : Nat
  bounded : steps ≤ limit

namespace Measured

variable {α β : Type} {m n : Nat}

def pureStep (v : α) (k : Nat) : Measured α k := ⟨v, k, Nat.le_refl k⟩
def skip (v : α) : Measured α n := ⟨v, 0, Nat.zero_le _⟩

def map (a : Measured α m) (f : α → β) : Measured β m := ⟨f a.value, a.steps, a.bounded⟩

def widen (a : Measured α m) (h : m ≤ n) : Measured α n :=
  ⟨a.value, a.steps, Nat.le_trans a.bounded h⟩

def thenDo (a : Measured α m) (f : α → Measured β n) : Measured β (m+n) :=
  let b := f a.value
  ⟨b.value, a.steps + b.steps, Nat.add_le_add a.bounded b.bounded⟩

def charge (k : Nat) (a : Measured α m) : Measured α (k+m) :=
  ⟨a.value, k+a.steps, Nat.add_le_add_left a.bounded k⟩

end Measured

structure Plan where
  limit : Nat
  run : TransitionContext → Env → Measured EvalResult limit

def argBound : List Plan → Nat
  | [] => 0
  | a :: as => a.limit + argBound as

def evalArgs (ctx : TransitionContext) (env : Env) :
    (ps : List Plan) → Measured (Option (List Val)) (argBound ps)
  | [] => .pureStep (some []) 0
  | a :: rest =>
    (a.run ctx env).thenDo (n := argBound rest) fun
      | .ok v => (evalArgs ctx env rest).map (fun vs => vs.map (v :: ·))
      | _ => .skip none

def branchBound : List Plan → Nat
  | [] => 0
  | a :: as => max a.limit (branchBound as)

def evalBranch (ctx : TransitionContext) (env : Env) :
    (ps : List Plan) → Nat → Measured EvalResult (branchBound ps)
  | [], _ => .skip .typeErr
  | a :: rest, 0 => (a.run ctx env).widen (Nat.le_max_left _ (branchBound rest))
  | a :: rest, i+1 => (evalBranch ctx env rest i).widen (Nat.le_max_right a.limit _)

def branch (op : Expr) (ty : Ty) (ps : List Plan) (ctx : TransitionContext)
    (env : Env) (v : EvalResult) : Measured EvalResult (branchBound ps) :=
  match op, v with
  | .letBind .., .ok x => evalBranch ctx (x :: env) ps 0
  | .ite .., .ok (.bool b) => evalBranch ctx env ps (if b then 0 else 1)
  | .matchOption .., .ok .null => evalBranch ctx env ps 0
  | .matchOption .., .ok (.array [.uint 1, x]) => evalBranch ctx (x :: env) ps 1
  | .matchVariant .., .ok (.array [.text name, x]) =>
    match ty with
    | .variant cs => evalBranch ctx (x :: env) ps (cs.findIdx (fun pair => pair.1 == name))
    | _ => .skip .typeErr
  | .and .., .ok (.bool false) => .skip (.ok (.bool false))
  | .or .., .ok (.bool true) => .skip (.ok (.bool true))
  | .and .., .ok (.bool true) | .or .., .ok (.bool false) => evalBranch ctx env ps 0
  | _, _ => .skip .typeErr

def evalFold (ctx : TransitionContext) (env : Env) (step : Plan) :
    (xs : List Val) → Val → Measured EvalResult (xs.length * (2 + step.limit))
  | [], acc => .skip (.ok acc)
  | x :: xs, acc =>
    let iter := Measured.charge 2 (step.run ctx (x :: acc :: env))
    let rest : EvalResult → Measured EvalResult (xs.length * (2 + step.limit)) := fun
      | .ok a => evalFold ctx env step xs a
      | _ => .skip .typeErr
    let k := 2 + step.limit
    have total : k + xs.length * k = (x :: xs).length * k :=
      (Nat.add_comm k (xs.length * k)).trans (Nat.succ_mul xs.length k).symm
    (iter.thenDo rest).widen (Nat.le_of_eq total)

def foldPlan (n : Nat) (vec init step : Plan) : Plan :=
  ⟨1 + (vec.limit + (init.limit + n * (2 + step.limit))), fun ctx env =>
    Measured.charge 1 ((vec.run ctx env).thenDo fun v =>
      (init.run ctx env).thenDo fun a =>
        match v, a with
        | .ok (.array xs), .ok acc =>
          if h : xs.length ≤ n then
            (evalFold ctx env step xs acc).widen (Nat.mul_le_mul_right _ h)
          else .skip .typeErr
        | _, _ => .skip .typeErr)⟩

/-- Each block of 64 bytes, and one for the end. -/
def shaWork (n : Nat) := ((n + 63) / 64 + 1) * 24

def extraBound (op : Expr) (ty : Ty) : Nat :=
  match op with
  | .ctxHasCap .. => 256
  | .eq .. | .encodeCanonical .. => maxSerializedSize ty
  | .decodeDatum .. => maxSerializedSize ty * 2
  | .sha256 .. => if ty == .bytes32 then 24 else shaWork (maxSerializedSize ty)
  | _ => 0

/-- Equality of values: the same atoms, and records by field whatever order their fields are in.
    On values of one type this is equality of canonical encodings, which crl-ref and the Rust
    interpreter compare. -/
def valEq : Nat → Val → Val → Bool
  | 0, _, _ => false
  | d+1, a, b =>
    match a, b with
    | .uint x, .uint y => x == y
    | .bytes x, .bytes y => x == y
    | .text x, .text y => x == y
    | .bool x, .bool y => x == y
    | .null, .null => true
    | .array xs, .array ys => xs.length == ys.length && (xs.zip ys).all fun (x, y) => valEq d x y
    | .map xs, .map ys => xs.length == ys.length && xs.all fun (k, x) =>
        match k with
        | .text name => ((CborVal.map ys).field? name).any (valEq d x)
        | _ => false
    | _, _ => false

/-- Equality work counts the bytes of the longer canonical operand. -/
def valEqWork (a b : ByteArray) := max a.size b.size

def onBytes (limit : Nat) (bs : ByteArray) (result : EvalResult) : Measured EvalResult limit :=
  if h : bs.size ≤ limit then ⟨result, bs.size, h⟩ else .skip .typeErr

set_option maxHeartbeats 800000 in
def evalOp (ctx : TransitionContext) (env : Env) (op : Expr) (ty : Ty)
    (args : List Val) : Measured EvalResult (extraBound op ty) :=
  match op, args with
  | .eq .., [a,b] =>
    match encodeLedgerCbor a, encodeLedgerCbor b with
    | .ok x, .ok y =>
      if hx : x.size ≤ maxSerializedSize ty then
        if hy : y.size ≤ maxSerializedSize ty then
          ⟨.ok (.bool (valEq 33 a b)), valEqWork x y, Nat.max_le_of_le_of_le hx hy⟩
        else .skip .typeErr
      else .skip .typeErr
    | _, _ => .skip .typeErr
  | .encodeCanonical _, [a] =>
    match encodeLedgerCbor a with
    | .ok bs => onBytes (maxSerializedSize ty) bs (.ok (.bytes bs))
    | .error _ => .skip .typeErr
  | .decodeDatum t _, [.bytes bs] =>
    if h : bs.size ≤ maxSerializedSize ty then
      let v := match decodeLedgerCbor bs with
        | .ok x => if conforms t x then someVal x else CborVal.null
        | .error _ => CborVal.null
      ⟨.ok v, bs.size * 2, Nat.mul_le_mul_right 2 h⟩
    else .skip .typeErr
  | .sha256 _, [.bytes bs] =>
    let result := EvalResult.ok (.bytes (sha256 bs))
    if h : ty == .bytes32 then
      ⟨result, 24, by simp [extraBound, h]⟩
    else if hs : bs.size ≤ maxSerializedSize ty then
      ⟨result, shaWork bs.size, by
        simp only [extraBound, ite_eq_right h]
        unfold shaWork
        omega⟩
    else .skip .typeErr
  | .ctxHasCap .., [.bytes p, .bytes tag] =>
    if h : ctx.caps.length ≤ 256 then
      ⟨.ok (.bool (ctx.caps.contains (p, tag))), ctx.caps.length, h⟩
    else .skip .typeErr
  | other, xs => .skip (simple ctx env other ty xs)

/-- One for each construct, and more for what takes a machine of 32 bits longer. -/
def baseCost : Expr → Nat
  | .mulChecked .. => 6
  | .divFloor .. => 12
  | .mulDivFloor .. => 16
  | _ => 1

def strictPlan (op : Expr) (ty : Ty) (ps : List Plan) : Plan :=
  let base := baseCost op
  ⟨base + (argBound ps + extraBound op ty), fun ctx env =>
    Measured.charge base ((evalArgs ctx env ps).thenDo fun
      | some args => evalOp ctx env op ty args
      | none => .skip .typeErr)⟩

def buildPlan (op : Expr) (ty : Ty) (ps : List Plan) : Plan :=
  match op, ps with
  | .letBind .., a :: bs | .ite .., a :: bs | .matchOption .., a :: bs
  | .matchVariant .., a :: bs | .and .., a :: bs | .or .., a :: bs =>
    ⟨1 + (a.limit + branchBound bs), fun ctx env =>
      Measured.charge 1 ((a.run ctx env).thenDo (branch op ty bs ctx env))⟩
  | .fold .., [vec, init, step] =>
    match ty with
    | .vec _ n => foldPlan n vec init step
    | _ => ⟨0, fun _ _ => .skip .typeErr⟩
  | _, _ => strictPlan op ty ps

/-- Recursion decreases the checked tree height. Fold bodies are compiled once and
    iterated by structural recursion over the actual vector in evalFold. -/
def compileAt : Nat → Checked → Plan
  | 0, _ => ⟨0, fun _ _ => .skip .typeErr⟩
  | n+1, x =>
    let ty := (x.children.head?.map (·.ty)).getD .outcome
    buildPlan x.expr ty (x.children.map (compileAt n))

def plan (x : Checked) : Plan := compileAt x.depth x

def evalExpr (ctx : TransitionContext) (env : Env) (e : Checked) : EvalResult :=
  ((plan e).run ctx env).value

def stepCostExpr (ctx : TransitionContext) (env : Env) (e : Checked) : Nat :=
  ((plan e).run ctx env).steps

def staticMaxSteps (e : Checked) : Nat := (plan e).limit
def staticMaxScratchBytes (e : Checked) : Nat := e.scratch

def evalProgram (p : Program) (ctx : TransitionContext) : EvalResult :=
  match checkProgram p with
  | none => .typeErr
  | some e => if checkContext p ctx then evalExpr ctx [ctx.redeemerVal, ctx.targetDatumVal] e else .typeErr

/-- Each combinator supplies its local inequality, including the sum of all iterations
    and the maximum over alternatives. The cost index is independent of runtime data. -/
theorem step_cost_sound (checked : Checked) (ctx : TransitionContext) (env : Env) :
    stepCostExpr ctx env checked ≤ staticMaxSteps checked :=
  ((plan checked).run ctx env).bounded

end ChronologLedger.CRL

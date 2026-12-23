import ChronologLedger.Cbor

namespace ChronologLedger.CRL

inductive Ty where
  | bool
  | u64
  | u256
  | bytes32
  | bytes (maxLen : Nat)
  | option (inner : Ty)
  | record (fields : List (String × Ty))
  | variant (cases : List (String × Ty))
  | vec (elem : Ty) (maxLen : Nat)
  | outcome

inductive Expr where
  -- Literals & Bindings
  | litBool         (b : Bool)
  | litU64          (n : UInt64)
  | litU256         (n : Nat)
  | litBytes32      (b : ByteArray)
  | litBytes        (b : ByteArray) (maxLen : Nat)
  | var             (idx : Nat)
  | letBind         (e1 : Expr) (body : Expr)
  -- Control Flow
  | ite             (cond : Expr) (thenE : Expr) (elseE : Expr)
  | matchOption     (scrutinee : Expr) (noneE : Expr) (someBody : Expr)
  | matchVariant    (scrutinee : Expr) (branches : List Expr)
  -- Constructors & Projections
  | noneOf          (innerTy : Ty)
  | someOf          (e : Expr)
  | mkRecord        (ty : Ty) (fields : List Expr)
  | getField        (recE : Expr) (fieldIdx : Nat)
  | mkVariant       (variantTy : Ty) (tagIdx : Nat) (payloadE : Expr)
  | emptyVec        (elemTy : Ty) (maxLen : Nat)
  | vecLen          (vecE : Expr)
  | vecGet          (vecE : Expr) (idxE : Expr)
  -- Bounded Iteration
  | fold            (vecE : Expr) (initE : Expr) (stepBody : Expr)
  -- Equality, Ordering & Logic
  | eq              (a : Expr) (b : Expr)
  | lt              (a : Expr) (b : Expr)
  | le              (a : Expr) (b : Expr)
  | not             (a : Expr)
  | and             (a : Expr) (b : Expr)
  | or              (a : Expr) (b : Expr)
  -- Checked Arithmetic
  | addChecked      (a : Expr) (b : Expr)
  | subChecked      (a : Expr) (b : Expr)
  | mulChecked      (a : Expr) (b : Expr)
  | divFloor        (a : Expr) (b : Expr)
  | mulDivFloor     (a : Expr) (b : Expr) (denom : Expr)
  | widenU64ToU256  (e : Expr)
  -- Cryptography, Canonical Encoding & Bounded Decoding
  | sha256          (bytesE : Expr)
  | encodeCanonical (e : Expr)
  | decodeDatum     (targetTy : Ty) (bytesE : Expr)
  -- Read-Only TransitionContext Inspection
  | ctxTarget
  | ctxRedeemer
  | ctxInputs
  | ctxRefInputs
  | ctxOutputs
  | ctxTakes
  | ctxSigners
  | ctxHasCap       (principalE : Expr) (capTagE : Expr)
  | ctxEffectiveTimeMs
  | ctxAuthorityCutMs
  | ctxLogId
  | ctxDomainIdHash
  | ctxTxId
  | ctxPlanId
  | ctxProgramRef
  | ctxImports
  | ctxStatements
  | ctxActs
  | ctxAccounts
  -- Terminal Outcome
  | accept
  | reject          (code : UInt32)

structure Program where
  version : Nat := 1
  datumTy : Ty
  redeemerTy : Ty
  body : Expr

def unitTy : Ty := .record [("_unit", .bool)]
def ownershipTy : Ty := .variant [
  ("Immutable", unitTy),
  ("OwnedByPredicate", .record [("checkOnInit", .bool), ("paramsDigest", .bytes32), ("predicateRef", .bytes32)]),
  ("OwnedByPrincipal", .bytes32),
  ("SharedByPredicate", .record [("domainIdHash", .bytes32), ("paramsDigest", .bytes32), ("predicateRef", .bytes32)])]
def identityTy : Ty := .variant [("Fresh", unitTy), ("Successor", .u64)]
def targetTy : Ty := .variant [("Grant", .u64), ("Input", .u64), ("OutputInit", .u64), ("Revocation", .u64), ("Supply", .u64), ("Take", .u64)]
def provenanceTy : Ty := .record [("createdTxId", .bytes32), ("originDomainIdHash", .bytes32), ("originLogId", .bytes32)]
def objectTy : Ty := .record [
  ("datumBytes", .bytes 4096), ("datumHash", .bytes32), ("hasCapability", .bool),
  ("objectId", .bytes32), ("ownership", ownershipTy), ("provenance", provenanceTy), ("version", .u64)]
def outputTy : Ty := .record [
  ("datumBytes", .bytes 4096), ("datumHash", .bytes32), ("hasCapability", .bool),
  ("identity", identityTy), ("objectId", .bytes32), ("ownership", ownershipTy), ("version", .u64)]
/-- What an asset has of its own that lies nowhere: all that isn't there. `unit`: that of a collection. -/
def supplyTy : Ty := .record [("resourceId", .bytes32), ("unit", .option .bytes32)]
/-- A take: so much of `resourceId`, from an account, a row that was laid or a supply, to somebody or back to a supply, on the
    word of `by`. `laidHash` is that of the terms under which it lies there, as the transition has them; none for what lies free. -/
def takeTy : Ty := .record [
  ("amount", .u256), ("by", .bytes32),
  ("from", .variant [("Balance", .bytes32), ("Row", .record [("owner", .bytes32), ("rowId", .bytes32)]), ("Supply", supplyTy)]),
  ("laidHash", .option .bytes32), ("resourceId", .bytes32), ("to", .variant [("One", .bytes32), ("Supply", supplyTy)])]
/-- A statement the intent names, every signature verified. -/
def statementTy : Ty := .record [
  ("digest", .bytes32), ("payload", .bytes 4096), ("signers", .vec .bytes32 16), ("typeId", .bytes32)]
/-- One exercised use of an `ActCap`: `holder` is the signer holding it, or none when a predicate does. -/
def actTy : Ty := .record [
  ("amount", .u256), ("boundDigest", .option .bytes32), ("grantor", .bytes32), ("holder", .option .bytes32),
  ("scope", .bytes 64), ("target", targetTy), ("targetObjectId", .option .bytes32)]
/-- One account the transition touches: `balance` is what it held before, and none where it is only paid into and is no guarded object's
    of this transaction, `takenOut` and
    `paidIn` what takes take from it and add, `object` the object read or consumed here whose account it is. -/
def accountTy : Ty := .record [
  ("balance", .option .u256), ("object", .option .bytes32), ("owner", .bytes32), ("paidIn", .u256), ("resourceId", .bytes32),
  ("takenOut", .u256)]
/-- What an import shows of another ledger's state. -/
def rowTy : Ty := .variant [
  ("Account", .record [("balance", .u256), ("owner", .bytes32), ("resourceId", .bytes32)]),
  ("Object", .record [("datumBytes", .bytes 4096), ("datumHash", .bytes32), ("hasCapability", .bool),
    ("objectId", .bytes32), ("ownership", ownershipTy), ("version", .u64)]),
  ("Unused", .record [("actor", .bytes32), ("importId", .bytes32)])]
/-- Something of another ledger, which `committee` attested as of `throughMs` of its log. -/
def importTy : Ty := .record [
  ("committee", .bytes32), ("configured", .bool), ("importId", .bytes32), ("row", rowTy),
  ("sourceDomainIdHash", .bytes32), ("sourceLogId", .bytes32), ("stateRoot", .bytes32), ("target", targetTy), ("throughMs", .u64)]

def sameType : Nat → Ty → Ty → Bool
  | 0, _, _ => false
  | n+1, a, b =>
    match a, b with
    | .bool, .bool | .u64, .u64 | .u256, .u256 | .bytes32, .bytes32 | .outcome, .outcome => true
    | .bytes x, .bytes y => x == y
    | .option x, .option y => sameType n x y
    | .vec x i, .vec y j => i == j && sameType n x y
    | .record xs, .record ys | .variant xs, .variant ys =>
      xs.length == ys.length && (xs.zip ys).all fun ((k, x), (l, y)) => k == l && sameType n x y
    | _, _ => false

instance : BEq Ty := ⟨sameType 33⟩

/-! The canonical program encoding (`chronolog-crl-ast/v2`, crl-ref `encodeProgram`): types are
    records keyed by `tag`, and the body is a pre-order stream of each node's tag followed by its
    operands in declaration order, child lists prefixed by their length. -/

mutual
def Ty.encode : Ty → CborVal
  | .bool => fields [("tag", .text "bool")]
  | .u64 => fields [("tag", .text "u64")]
  | .u256 => fields [("tag", .text "u256")]
  | .bytes32 => fields [("tag", .text "bytes32")]
  | .outcome => fields [("tag", .text "outcome")]
  | .bytes n => fields [("tag", .text "bytes"), ("maxLen", .uint n)]
  | .option t => fields [("tag", .text "option"), ("inner", t.encode)]
  | .vec t n => fields [("tag", .text "vec"), ("elem", t.encode), ("maxLen", .uint n)]
  | .record fs => fields [("tag", .text "record"), ("fields", .array (encodeFields fs))]
  | .variant cs => fields [("tag", .text "variant"), ("cases", .array (encodeFields cs))]

def encodeFields : List (String × Ty) → List CborVal
  | [] => []
  | (k, t) :: rest => .array [.text k, t.encode] :: encodeFields rest
end

mutual
def Expr.wire : Expr → List CborVal
  | .litBool b => [.text "litBool", .bool b]
  | .litU64 n => [.text "litU64", .uint n.toNat]
  | .litU256 n => [.text "litU256", .bytes (bigEndian 32 n)]
  | .litBytes32 b => [.text "litBytes32", .bytes b]
  | .litBytes b n => [.text "litBytes", .bytes b, .uint n]
  | .var i => [.text "var", .uint i]
  | .letBind e body => .text "letBind" :: e.wire ++ body.wire
  | .ite c t e => .text "ite" :: c.wire ++ t.wire ++ e.wire
  | .matchOption s n b => .text "matchOption" :: s.wire ++ n.wire ++ b.wire
  | .matchVariant s bs => .text "matchVariant" :: s.wire ++ .uint bs.length :: wireAll bs
  | .noneOf t => [.text "noneOf", t.encode]
  | .someOf e => .text "someOf" :: e.wire
  | .mkRecord t fs => .text "mkRecord" :: t.encode :: .uint fs.length :: wireAll fs
  | .getField e i => .text "getField" :: e.wire ++ [.uint i]
  | .mkVariant t i e => .text "mkVariant" :: t.encode :: .uint i :: e.wire
  | .emptyVec t n => [.text "emptyVec", t.encode, .uint n]
  | .vecLen e => .text "vecLen" :: e.wire
  | .vecGet v i => .text "vecGet" :: v.wire ++ i.wire
  | .fold v i s => .text "fold" :: v.wire ++ i.wire ++ s.wire
  | .eq a b => .text "eq" :: a.wire ++ b.wire
  | .lt a b => .text "lt" :: a.wire ++ b.wire
  | .le a b => .text "le" :: a.wire ++ b.wire
  | .not a => .text "not" :: a.wire
  | .and a b => .text "and" :: a.wire ++ b.wire
  | .or a b => .text "or" :: a.wire ++ b.wire
  | .addChecked a b => .text "addChecked" :: a.wire ++ b.wire
  | .subChecked a b => .text "subChecked" :: a.wire ++ b.wire
  | .mulChecked a b => .text "mulChecked" :: a.wire ++ b.wire
  | .divFloor a b => .text "divFloor" :: a.wire ++ b.wire
  | .mulDivFloor a b d => .text "mulDivFloor" :: a.wire ++ b.wire ++ d.wire
  | .widenU64ToU256 e => .text "widenU64ToU256" :: e.wire
  | .sha256 e => .text "sha256" :: e.wire
  | .encodeCanonical e => .text "encodeCanonical" :: e.wire
  | .decodeDatum t e => .text "decodeDatum" :: t.encode :: e.wire
  | .ctxTarget => [.text "ctxTarget"]
  | .ctxRedeemer => [.text "ctxRedeemer"]
  | .ctxInputs => [.text "ctxInputs"]
  | .ctxRefInputs => [.text "ctxRefInputs"]
  | .ctxOutputs => [.text "ctxOutputs"]
  | .ctxTakes => [.text "ctxTakes"]
  | .ctxSigners => [.text "ctxSigners"]
  | .ctxHasCap p t => .text "ctxHasCap" :: p.wire ++ t.wire
  | .ctxEffectiveTimeMs => [.text "ctxEffectiveTimeMs"]
  | .ctxAuthorityCutMs => [.text "ctxAuthorityCutMs"]
  | .ctxLogId => [.text "ctxLogId"]
  | .ctxDomainIdHash => [.text "ctxDomainIdHash"]
  | .ctxTxId => [.text "ctxTxId"]
  | .ctxPlanId => [.text "ctxPlanId"]
  | .ctxProgramRef => [.text "ctxProgramRef"]
  | .ctxImports => [.text "ctxImports"]
  | .ctxStatements => [.text "ctxStatements"]
  | .ctxActs => [.text "ctxActs"]
  | .ctxAccounts => [.text "ctxAccounts"]
  | .accept => [.text "accept"]
  | .reject c => [.text "reject", .uint c.toNat]

def wireAll : List Expr → List CborVal
  | [] => []
  | e :: rest => e.wire ++ wireAll rest
end

def Program.encode (p : Program) : Result ByteArray :=
  encodeLedgerCbor (.array [.text "chronolog-crl-ast/v2", .uint p.version, p.datumTy.encode,
    p.redeemerTy.encode, .array p.body.wire])

/-- The program's Chronolog CAS leaf (the program bytes and no links), as crl-ref `programRef`:
    the digest an ownership guard's `predicateRef` names. -/
def Program.ref (p : Program) : Result Digest32 := do
  let node ← encodeLedgerCbor (.array [.bytes (← p.encode), .array []])
  return sha256 ((framedString "chronolog/cas/v1").push 0 ++ node)

structure TypeInfo where
  depth : Nat
  bytes : Nat
  valid : Bool

def infoAt : Nat → Ty → TypeInfo
  | 0, _ => ⟨33, 16385, false⟩
  | n+1, t =>
    let group : List (String × Ty) → Bool → TypeInfo := fun fs sumSize =>
      let items := fs.map fun (k, x) => (k.toUTF8, infoAt n x)
      let sizes := items.map fun (k, i) => 5 + k.size + i.bytes
      let valid := !items.isEmpty && items.length ≤ 32 && strictlySorted bytesLT (items.map Prod.fst) &&
        items.all (fun (_, i) => i.valid)
      ⟨1 + (items.map (·.2.depth)).foldl max 0,
        5 + (if sumSize then sizes.sum else sizes.foldl max 0), valid⟩
    match t with
    | .bool => ⟨0, 1, true⟩
    | .u64 => ⟨0, 9, true⟩
    | .bytes32 | .u256 => ⟨0, 34, true⟩
    | .outcome => ⟨0, 0, false⟩
    | .bytes m => ⟨0, 5 + m, 1 ≤ m && m ≤ 4096⟩
    | .record fs => group fs true
    | .variant fs => group fs false
    | .vec x m =>
      let i := infoAt n x
      ⟨i.depth+1, 5 + m * i.bytes, i.valid && 1 ≤ m && m ≤ 256⟩
    | .option x =>
      let i := infoAt n x
      ⟨i.depth+1, 3 + i.bytes, i.valid⟩

def typeDepth (t : Ty) := (infoAt 33 t).depth
def maxSerializedSize (t : Ty) := (infoAt 33 t).bytes
def checkType (t : Ty) : Bool :=
  let i := infoAt 33 t
  i.valid && i.depth ≤ 8 && i.bytes ≤ 16384

def isValueTy (t : Ty) : Bool := (infoAt 33 t).valid

structure Checked where
  expr : Expr
  ty : Ty
  children : List Checked
  nodes : Nat
  depth : Nat
  folds : Nat
  scratch : Nat

/-- A checked node. `scratch` is the arena the evaluator may need, by the formula of crl-ref
    `analyze` and the Rust interpreter: strict operands coexist until their parent runs, alternatives
    share space, and a fold reuses its step's arena and keeps the next accumulator. -/
def node (e : Expr) (t : Ty) (xs : List Checked := []) : Checked :=
  let strict := (xs.map (·.scratch)).sum
  let first := (xs.head?.map (·.scratch)).getD 0
  let widest := (xs.tail.map (·.scratch)).foldl max 0
  let scratch := match e with
    | .ite .. | .matchOption .. | .matchVariant .. => first + widest
    | .mkRecord .. => strict + maxSerializedSize t
    | .encodeCanonical .. => strict + ((xs.head?.map (maxSerializedSize ·.ty)).getD 0)
    | .decodeDatum u _ => strict + maxSerializedSize u
    | .fold .. => strict + maxSerializedSize t
    | _ => strict
  let folds := match e, xs with
    | .fold .., [v, i, step] => max (max v.folds i.folds) (step.folds + 1)
    | _, _ => (xs.map (·.folds)).foldl max 0
  ⟨e, t, xs, 1 + (xs.map (·.nodes)).sum, 1 + (xs.map (·.depth)).foldl max 0, folds, 32 + scratch⟩

def numeric (t : Ty) := t == .u64 || t == .u256

set_option maxHeartbeats 800000 in
def inferNode (redeemer : Ty) (recCheck : List Ty → Expr → Option Checked)
    (env : List Ty) (e : Expr) : Option Checked := do
  let sub := recCheck env
  let leaf := fun t => some (node e t)
  match e with
  | .litBool _ => leaf .bool
  | .litU64 _ => leaf .u64
  | .litU256 v =>
    guard (v < 2^256)
    leaf .u256
  | .litBytes32 b =>
    guard (b.size == 32)
    leaf .bytes32
  | .litBytes b n =>
    guard (b.size ≤ n && checkType (.bytes n))
    leaf (.bytes n)
  | .var i => leaf (← env[i]?)
  | .letBind x body =>
    let a ← sub x
    guard (isValueTy a.ty)
    let b ← recCheck (a.ty :: env) body
    return node e b.ty [a, b]
  | .ite cond yes no =>
    let c ← sub cond
    let a ← sub yes
    let b ← sub no
    guard (c.ty == .bool && a.ty == b.ty)
    return node e a.ty [c, a, b]
  | .matchOption x no yes =>
    let a ← sub x
    let .option t := a.ty | none
    let l ← sub no
    let r ← recCheck (t :: env) yes
    guard (l.ty == r.ty)
    return node e l.ty [a, l, r]
  | .matchVariant x branches =>
    let a ← sub x
    let .variant cs := a.ty | none
    guard (cs.length == branches.length)
    let bs ← (cs.zip branches).mapM fun ((_, t), br) => recCheck (t :: env) br
    let some first := bs.head? | none
    guard (bs.all (·.ty == first.ty))
    return node e first.ty (a :: bs)
  | .noneOf t =>
    guard (checkType (.option t))
    leaf (.option t)
  | .someOf x =>
    let a ← sub x
    guard (checkType (.option a.ty))
    return node e (.option a.ty) [a]
  | .mkRecord t xs =>
    let .record fs := t | none
    guard (checkType t && fs.length == xs.length)
    let args ← xs.mapM sub
    guard (args.map (·.ty) == fs.map Prod.snd)
    return node e t args
  | .getField x i =>
    let a ← sub x
    let .record fs := a.ty | none
    let (_, t) ← fs[i]?
    return node e t [a]
  | .mkVariant t i x =>
    let .variant cs := t | none
    guard (checkType t)
    let (_, ty) ← cs[i]?
    let a ← sub x
    guard (a.ty == ty)
    return node e t [a]
  | .emptyVec t n =>
    guard (checkType (.vec t n))
    leaf (.vec t n)
  | .vecLen x =>
    let a ← sub x
    let .vec _ _ := a.ty | none
    return node e .u64 [a]
  | .vecGet x i =>
    let a ← sub x
    let .vec t _ := a.ty | none
    let b ← sub i
    guard (b.ty == .u64 && checkType (.option t))
    return node e (.option t) [a, b]
  | .fold xs init body =>
    let a ← sub xs
    let .vec t _ := a.ty | none
    let b ← sub init
    guard (isValueTy b.ty)
    let step ← recCheck (t :: b.ty :: env) body
    guard (step.ty == b.ty)
    return node e b.ty [a, b, step]
  | .eq x y | .lt x y | .le x y | .and x y | .or x y | .addChecked x y | .subChecked x y
  | .mulChecked x y | .divFloor x y | .ctxHasCap x y =>
    let a ← sub x
    let b ← sub y
    let same := a.ty == b.ty
    let (ok, t) := match e with
      | .eq .. => (same && isValueTy a.ty, Ty.bool)
      | .and .. | .or .. => (same && a.ty == Ty.bool, Ty.bool)
      | .lt .. | .le .. => (same && numeric a.ty, Ty.bool)
      | .ctxHasCap .. => (a.ty == Ty.bytes32 && b.ty == Ty.bytes 64, Ty.bool)
      | _ => (same && numeric a.ty, Ty.option a.ty)
    guard ok
    return node e t [a, b]
  | .mulDivFloor x y z =>
    let a ← sub x
    let b ← sub y
    let c ← sub z
    guard (numeric a.ty && a.ty == b.ty && a.ty == c.ty)
    return node e (.option a.ty) [a, b, c]
  | .not x | .widenU64ToU256 x | .sha256 x | .encodeCanonical x | .decodeDatum _ x =>
    let a ← sub x
    let isBytes := match a.ty with | .bytes _ => true | _ => false
    let len := maxSerializedSize a.ty
    let (ok, t) := match e with
      | .not _ => (a.ty == Ty.bool, Ty.bool)
      | .widenU64ToU256 _ => (a.ty == Ty.u64, Ty.u256)
      | .sha256 _ => (isBytes || a.ty == Ty.bytes32, Ty.bytes32)
      | .decodeDatum t _ => (isBytes && checkType t && maxSerializedSize t ≤ 4096, Ty.option t)
      | _ => (isValueTy a.ty && len ≤ 4096, Ty.bytes len)
    guard ok
    return node e t [a]
  | .ctxTarget => leaf targetTy
  | .ctxRedeemer => leaf redeemer
  | .ctxInputs | .ctxRefInputs => leaf (.vec objectTy 32)
  | .ctxOutputs => leaf (.vec outputTy 32)
  | .ctxTakes => leaf (.vec takeTy 32)
  | .ctxSigners => leaf (.vec .bytes32 16)
  | .ctxEffectiveTimeMs | .ctxAuthorityCutMs => leaf .u64
  | .ctxLogId | .ctxDomainIdHash | .ctxTxId | .ctxPlanId | .ctxProgramRef => leaf .bytes32
  | .ctxImports => leaf (.vec importTy 8)
  | .ctxStatements => leaf (.vec statementTy 16)
  | .ctxActs => leaf (.vec actTy 16)
  | .ctxAccounts => leaf (.vec accountTy 64)
  | .accept | .reject _ => leaf .outcome

/-- Structural recursion on the protocol's remaining syntax depth, independent of execution fuel. -/
def checkAt (redeemer : Ty) : Nat → List Ty → Expr → Option Checked
  | 0, _, _ => none
  | n+1, env, e => inferNode redeemer (checkAt redeemer n) env e

def checkExpr (env : List Ty) (p : Program) (e : Expr) : Option Checked := do
  let x ← checkAt p.redeemerTy 64 env e
  guard (x.nodes ≤ 4096 && x.depth ≤ 64 && x.folds ≤ 3 && x.scratch ≤ 1048576)
  return x

def checkProgram (p : Program) : Option Checked := do
  guard (p.version == 1 && checkType p.datumTy && checkType p.redeemerTy)
  let x ← checkExpr [p.redeemerTy, p.datumTy] p p.body
  guard (x.ty == .outcome)
  return x

end ChronologLedger.CRL

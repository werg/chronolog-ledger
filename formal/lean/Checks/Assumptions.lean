import Lean
import ChronologLedger

/-! # Assumptions about everything there is

"No two texts have one hash" is true of no hash, so a theorem that assumes it says nothing. This finds assumptions of that
form: a `∀` over an infinite type in what a theorem asks for, or an `∃` in the condition of one, that no `∈` bounds. It
looks through the library's definitions and structures. Most of what it finds is harmless, since a condition says which
one is meant, so `CheckAxioms.lean` has a list of the places somebody has looked at. -/
open Lean Meta
namespace Checks.Assumptions

structure Seen where
  place : Name
  text : String
  deriving BEq, Hashable

/-- What was looked through already, and what was found. -/
abbrev Look := StateRefT (Std.HashSet Name × Std.HashSet Seen) MetaM

def isOurs (env : Environment) (n : Name) : Bool := match env.getModuleIdxFor? n with
  | some i => (`ChronologLedger).isPrefixOf env.header.moduleNames[i.toNat]!
  | none => false
def isSmall (t : Expr) : MetaM Bool := do
  let t ← whnf t
  return t.isConstOf ``Bool || t.isAppOf ``Fin
def bounds (x h : Expr) : Bool := h.isAppOf ``Membership.mem && h.containsFVar x.fvarId!
partial def parts (e : Expr) : List Expr := if e.isAppOf ``And then e.getAppArgs.toList.flatMap parts else [e]
def found (place : Name) (e : Expr) : Look Unit := do
  let shown := toString (← ppExpr e)
  modify fun (a, b) => (a, b.insert ⟨place, shown⟩)

/-- `strong`: the theorem asks for `e`. Otherwise it asks for something wherever `e` holds. -/
partial def look (place : Name) (strong : Bool) (e : Expr) : Look Unit := do
  match ← instantiateMVars e with
  | .forallE n t b bi =>
    let prop ← isProp t
    if prop then look place (!strong) t
    let all ← pure (strong && !prop) <&&> (not <$> isSmall t)
    withLocalDecl n bi t fun x => do
      let body := b.instantiate1 x
      if all then
        let bounded ← forallTelescope body fun hs _ => hs.anyM fun h => return bounds x (← inferType h)
        unless bounded do found place e
      look place strong body
  | .lam n t b bi => withLocalDecl n bi t fun x => look place strong (b.instantiate1 x)
  | .mdata _ e => look place strong e
  | .letE _ _ v b _ => look place strong (b.instantiate1 v)
  | e =>
    let args := e.getAppArgs
    if e.isAppOf ``Exists then
      withLocalDecl `x .default args[0]! fun x => do
        let body ← whnfCore (mkApp args[1]! x)
        if ← pure (!strong && !(parts body).any (bounds x)) <&&> (not <$> isSmall args[0]!) then found place e
        look place strong body
    else if e.isAppOf ``Not then look place (!strong) args[0]!
    else if e.isAppOf ``Iff then
      for a in args do
        look place strong a
        look place (!strong) a
    else if e.isAppOf ``And || e.isAppOf ``Or then for a in args do look place strong a
    else if let .const c us := e.getAppFn then
      if ← pure (isOurs (← getEnv) c) <&&> isProp e then
        let key := if strong then c else .str c "condition"
        unless (← get).1.contains key do
          modify fun (a, b) => (a.insert key, b)
          match (← getEnv).find? c with
          | some (.defnInfo d) => forallTelescope (← inferType (mkConst c us)) fun xs _ => look c strong ((d.value.instantiateLevelParams d.levelParams us).beta xs)
          | some (.inductInfo i) => for k in i.ctors do
              forallTelescope (← inferType (mkConst k us)) fun xs _ => for x in xs.toList.drop i.numParams do
                let t ← inferType x
                if ← isProp t then look c strong t
          | _ => pure ()

/-- All that `names` assume in this form. -/
def all (names : List Name) : MetaM (List Seen) := do
  let go : Look Unit := for n in names do
    forallTelescope (← getConstInfo n).type fun xs _ => for x in xs do
      let t ← inferType x
      if ← isProp t then look n true t
      -- A structure that is given has assumptions among its fields
      else if let .const s us := t.getAppFn then
        if isStructure (← getEnv) s && isOurs (← getEnv) s && !(← get).1.contains s then
          modify fun (a, b) => (a.insert s, b)
          forallTelescope (← inferType (mkConst (getStructureCtor (← getEnv) s).name us)) fun ys _ => for y in ys do
            let t ← inferType y
            if ← isProp t then look s true t
  let (_, (_, seen)) ← go.run ({}, {})
  return seen.toList.mergeSort fun a b => a.place.toString ≤ b.place.toString

end Checks.Assumptions

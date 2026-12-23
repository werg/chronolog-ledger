import Lean
import ChronologLedger

/-! # Applied to examples

A theorem whose hypotheses nothing meets looks proved and says nothing. So the main theorems are applied to examples,
as they stand, and every hypothesis that is left is worked out: one that does not hold, or cannot be worked out, fails.
`CheckAxioms.lean` looks that none is left out. The hashes in the examples are the real ones. -/
open Lean Meta Elab Command Term

/-- Work out each hypothesis of a theorem applied to an example. -/
syntax (name := appliesCommand) "applies " ident " by " term : command
@[command_elab appliesCommand] unsafe def appliesImpl : CommandElab := fun stx => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  liftTermElabM do
    let e ← elabTerm stx[3] none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    unless e.getUsedConstants.contains name do throwError "{name} is not what is applied"
    if e.hasSorry then throwError "the example does not compile"
    let (hypotheses, _, _) ← forallMetaTelescope (← instantiateMVars (← inferType e))
    if hypotheses.isEmpty && !(← isProp (← inferType e)) then throwError "this proves nothing"
    for h in hypotheses do
      let p ← instantiateMVars (← inferType h)
      unless ← isProp p do throwError "left open: {p}"
      if p.hasExprMVar then throwError "left open in {p}"
      let holds ← evalExpr Bool (mkConst ``Bool) (← mkDecide p)
      unless holds do throwError "{name}: the example does not meet{indentExpr p}"
  let done := `Applied ++ name
  unless (← getEnv).contains done do elabCommand (← `(def $(mkIdent (`_root_ ++ done)) : Unit := ()))

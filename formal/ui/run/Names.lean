import Lean
/-! The projections of every structure of a module and the libraries here, by which `translate` knows what fields are called, and the catalogue: `lake env lean --run run/Names.lean Board` -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (args.toArray.map fun a => { module := a.toName }) {}
  let ours := fun (m : Name) => !(`Init).isPrefixOf m && !(`Std).isPrefixOf m && !(`Lean).isPrefixOf m
  for (name, info) in env.constants.map₁.toList do
    if info.type.isConstOf `Ui.Component && (`Ui).isPrefixOf name then IO.println s!"{name}"
    if let .inductInfo _ := info then
      if let some i := env.getModuleIdxFor? name then
        if ours env.header.moduleNames[i.toNat]! then
          if let some s := getStructureInfo? env name then
            for f in s.fieldNames do IO.println s!"{name ++ f}"

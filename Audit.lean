import Saddle
import Lean

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut names : Array Name := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Saddle).isPrefixOf mod do continue
    if info.isAxiom then throwError "Unexpected project axiom {name}"
    if info.isUnsafe then continue
    if info.isTheorem || info.isAxiom || info.isDefinition then
      names := names.push name
  if names.size == 0 then throwError "No project declarations found"
  let mut nThm : Nat := 0
  for name in names.qsort Name.lt do
    let axs ← collectAxioms name
    for ax in axs do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"
    if let some (.thmInfo _) := env.find? name then
      nThm := nThm + 1
      logInfo m!"{name} : {axs}"
  logInfo m!"PASS. Audited {names.size} declarations including {nThm} theorem declarations (generated ones included)."


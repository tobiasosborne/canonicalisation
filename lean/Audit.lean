import Lean
import Canon

/-!
Run after building the library. Inspect the transitive dependencies of every
declaration in our modules, including private helpers and generated declarations.
-/

open Lean Elab Command

run_cmd do
  let header := (← getEnv).header
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut files : Nat := 0
  let mut checked : Nat := 0
  for name in header.moduleNames, mod in header.moduleData do
    unless (`Canon).isPrefixOf name do continue
    files := files + 1
    for info in mod.constants do
      if info.isAxiom then
        throwError "unexpected declaration in {name}: {info.name}"
      for ax in ← liftCoreM (collectAxioms info.name) do
        unless allowed.contains ax do
          throwError "{info.name} in {name} depends on {ax}"
      checked := checked + 1
  unless checked > 0 do throwError "no project declarations found"
  logInfo m!"Axiom audit passed for {checked} declarations across {files} modules."

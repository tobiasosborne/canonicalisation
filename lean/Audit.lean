import Lean
import Canon

/-!
Run from the Lean project root after building the library. Check that the
library covers every source module, then inspect the transitive dependencies
of its declarations, including private helpers and generated declarations.
-/

open Lean Elab Command

run_cmd do
  let header := (← getEnv).header
  for path in ← System.FilePath.walkDir "Canon" do
    if path.extension != some "lean" then continue
    let name := (String.intercalate "." (path.withExtension "").components).toName
    unless header.moduleNames.contains name do
      throwError "unaudited source {path}, import {name} from Canon.lean"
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

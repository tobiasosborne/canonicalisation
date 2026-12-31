import Lean
import Coverage
import Contraction
import Slots
import Transport
import Ward
import Mass

/-! Local version of the repository audit. Only the six proof modules
built into the fresh directory by check.sh are inspected. -/
open Lean Elab Command

run_cmd do
  let header := (← getEnv).header
  let modules := [`Coverage, `Contraction, `Slots, `Transport, `Ward, `Mass]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut seen : Nat := 0
  for name in header.moduleNames, mod in header.moduleData do
    unless modules.contains name do continue
    seen := seen + 1
    for info in mod.constants do
      if info.isAxiom then throwError "unexpected axiom {info.name}"
      for ax in ← liftCoreM (collectAxioms info.name) do
        unless allowed.contains ax do throwError "{info.name} depends on {ax}"
      count := count + 1
  unless seen == modules.length && count != 0 do throwError "incomplete module audit"
  logInfo m!"Audited {count} declarations in {seen} proof modules."

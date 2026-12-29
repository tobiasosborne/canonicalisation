import Canon.ComponentCheck

open Canon.Component

def main (args : List String) : IO UInt32 := do
  try
    let [file,certificate] := args
      | throw (IO.userError "usage: canon-components-check input.network proof.components")
    let x ← IO.ofExcept (parseNetwork (← IO.FS.readFile file))
    let e ← IO.ofExcept (parseEvidence x (← IO.FS.readFile certificate))
    let some s := check x e | throw (IO.userError "invalid partition or class list")
    IO.println s!"verified {s.status} {e.members.length} components in {e.classes.size} classes"
    IO.println s!"symmetries {s.orderText false}"
    IO.println s!"kernel {s.orderText true}"
    return 0
  catch error =>
    IO.eprintln s!"canon-components-check: {error}"
    return 1

import Canon.LineProtocol

open Canon.LineCheck

def main (args : List String) : IO UInt32 := do
  try
    let [path, cert] := args
      | throw (IO.userError "usage: canon-lines-check SYSTEM FOREST")
    let ⟨n, es⟩ ← IO.ofExcept (parseSystem (← IO.FS.readFile path))
    let t ← IO.ofExcept (parseForest n (← IO.FS.readFile cert))
    unless check es t do throw (IO.userError "invalid coefficient forest")
    let free := roots t
    IO.println s!"verified {n} variables {es.size} equations dimension {free.length}"
    IO.println (String.intercalate " " ("roots" :: free.map (fun i => toString i.val)))
    return 0
  catch error =>
    IO.eprintln s!"canon-lines-check: {error}"
    return 1

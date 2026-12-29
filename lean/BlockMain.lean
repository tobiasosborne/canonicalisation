import Canon.BlockProtocol

open Canon

private def signText : Sign → String
  | .positive => "+"
  | .negative => "-"
  | .zero => "0"

def main (args : List String) : IO UInt32 := do
  try
    let [input] := args
      | throw (IO.userError "usage: canon-block-reference <input.blocks>")
    let problem ← IO.ofExcept (Blocks.parse (← IO.FS.readFile input))
    let some answer := Blocks.run problem
      | throw (IO.userError "invalid shape, word length or label")
    let fields := [signText answer.sign, toString answer.total, toString answer.mass]
    IO.println (String.intercalate " " (fields ++ answer.image.map toString))
    return 0
  catch error =>
    IO.eprintln s!"canon-block-reference: {error}"
    return 1

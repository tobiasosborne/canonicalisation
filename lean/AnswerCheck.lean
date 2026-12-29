import Canon.AnswerWord

/-! Independent checker for a single answer-v1 claim and an action-v1 input. -/

open Canon

private def request (text : String) : Except String Answer.Request := do
  if text = "witnesses" then return .witnesses
  let limit ← Tokens.parseAll (Tokens.natural "image budget") text
  return .complete limit

private def sign : Sign → String
  | .positive => "+"
  | .negative => "-"
  | .zero => "0"

def main (args : List String) : IO UInt32 := do
  try
    let [input, claim, level] := args
      | throw (IO.userError "usage: canon-answer-check <action> <answer> <witnesses | max-images>")
    let scope ← IO.ofExcept (request level)
    let p ← IO.ofExcept (parseProblem (← IO.FS.readFile input))
    let q ← IO.ofExcept (Answer.parse p.n p.m (← IO.FS.readFile claim))
    match Answer.check p q scope with
    | .rejected =>
      IO.eprintln "rejected answer"
      return 1
    | .inconclusive =>
      IO.eprintln "inconclusive (unsigned image budget)"
      return 2
    | .accepted =>
      match scope with
      | .witnesses =>
        let zero := if q.sign = .zero then ", zero witnessed" else ""
        IO.println s!"reachable {q.image.val} (stabiliser at least {q.order}{zero})"
      | .complete _ =>
        IO.println s!"verified {sign q.sign} {q.image.val} (stabiliser {q.order})"
      return 0
  catch error =>
    IO.eprintln s!"invalid input or answer ({error})"
    return 1

import Canon.Protocol
import Canon.Solve

open Canon

private def signText : Sign → String
  | .positive => "+"
  | .negative => "-"
  | .zero => "0"

private def writeFields (output : IO.FS.Stream) (fields : List String) (indices : List Nat) : IO Unit :=
  output.putStrLn (String.intercalate " " (fields ++ indices.map toString))

private def writePath (output : IO.FS.Stream) (name : String) (path : List Nat) : IO Unit :=
  writeFields output [name, toString path.length] path

private def writeCertificate (certificate : Certificate) : IO Unit := do
  let output ← IO.getStdout
  output.putStrLn s!"orbit-v1 {certificate.edges.length}"
  for (parent, generator) in certificate.edges do
    output.putStrLn s!"{parent} {generator}"
  let claim := certificate.claim
  writeFields output ["result", signText claim.sign] claim.image
  writePath output "word" claim.path
  if let some path := claim.opposite then
    writePath output "opposite" path
  output.flush

def main (args : List String) : IO UInt32 := do
  try
    let [input, budgetText] := args
      | throw (IO.userError "usage: canon-reference <input.action> <max-signed-states>")
    let budget := if budgetText.toSlice.all Char.isDigit then budgetText.toNat? else none
    let some budget := budget
      | throw (IO.userError "expected max-signed-states as ASCII decimal digits")
    let problem ← IO.ofExcept ((parseProblem (← IO.FS.readFile input)).mapError
      (fun error => s!"{input}: {error}"))
    match solve problem budget with
    | .invalid => throw (IO.userError "invalid action")
    | .exhausted => throw (IO.userError s!"signed orbit exceeds the state budget of {budget}")
    | .ok certificate => writeCertificate certificate
    return 0
  catch error =>
    IO.eprintln s!"canon: {error}"
    return 1

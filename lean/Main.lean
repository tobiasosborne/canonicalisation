import Canon.CosetProtocol
import Canon.Protocol

open Canon

private def signText : Sign → String
  | .positive => "+"
  | .negative => "-"
  | .zero => "0"

def main (args : List String) : IO UInt32 := do
  try
    let [input, proof] := args
      | throw (IO.userError "usage: canon-check <input.action> <proof>")
    let problem ← IO.ofExcept ((parseProblem (← IO.FS.readFile input)).mapError
      (fun error => s!"{input}: {error}"))
    let text ← IO.FS.readFile proof
    if isCosetProof text then
      let q ← IO.ofExcept ((parseCoset problem.n problem.m text).mapError
        (fun error => s!"{proof}: {error}"))
      let some a := CompactCoset.check problem q
        | throw (IO.userError "coset verification failed")
      IO.println (s!"verified {signText q.claim.sign} {q.claim.image.val} " ++
        s!"(group {a.groupOrder}, stabiliser {a.stabiliserOrder}, {a.orbit} unsigned states)")
    else
      let certificate ← IO.ofExcept ((parseCertificate problem.n text).mapError
        (fun error => s!"{proof}: {error}"))
      unless verify problem certificate do
        throw (IO.userError "verification failed")
      let claim := certificate.claim
      IO.println s!"verified {signText claim.sign} {claim.image} ({certificate.edges.length + 1} signed states)"
    return 0
  catch error =>
    IO.eprintln s!"canon-check: {error}"
    return 1

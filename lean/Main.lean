import Canon.PairProtocol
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
      | throw (IO.userError "usage: canon-check <input> <proof>")
    let source ← IO.FS.readFile input
    let text ← IO.FS.readFile proof
    if PairCheck.isWiring source then
      let (n, xs) ← IO.ofExcept ((PairCheck.parseWiring source).mapError
        (fun error => s!"{input}: {error}"))
      let c ← IO.ofExcept ((PairCheck.parseProof n text).mapError
        (fun error => s!"{proof}: {error}"))
      unless PairCheck.verify n xs c do
        throw (IO.userError "paired verification failed")
      IO.println (s!"verified {signText c.sign} {c.image} " ++
        s!"(parts {c.parts}, stabiliser {c.stabiliser}, orbit {c.orbit})")
      return 0
    let problem ← IO.ofExcept ((parseProblem source).mapError
      (fun error => s!"{input}: {error}"))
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

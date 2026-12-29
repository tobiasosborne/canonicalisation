import Canon.Tokens

namespace Canon
open Tokens

/-- Parse an `action-v1` input. Semantic validation is performed by `verify`. -/
def parseProblem (text : String) : Except String Problem :=
  parseAll (do
    expect "action-v1"
    let n ← natural "word length"
    let m ← natural "alphabet size"
    let k ← natural "generator count"
    let input ← readMany (natural "input label") n
    let generators ← readMany (generator n m) k
    return { n, m, input, generators }) text

/-- Parse an `orbit-v1` certificate for an input word of length `n`. -/
def parseCertificate (n : Nat) (text : String) : Except String Certificate :=
  parseAll (do
    expect "orbit-v1"
    let count ← natural "edge count"
    let edges ← readMany edge count
    expect "result"
    let sign ← resultSign
    let image ← readMany (natural "result label") n
    let path ← readPath "word"
    let opposite ← match sign with
      | .zero => some <$> readPath "opposite"
      | _ => pure none
    return { edges, claim := { image, sign, path, opposite } }) text

end Canon

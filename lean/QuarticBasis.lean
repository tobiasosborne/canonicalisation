import Canon.Quartic.Certificate

/-! Stream the per-row checks and verify full topology coverage at EOF. -/

open Canon.Quartic

private def parse (ordinary : Bool) (n : Nat) (line : String) : Option Certificate.Claim := do
  let fields := (line.trimAscii.toString.splitOn " ").toArray
  guard ((← fields[0]?).toNat? == some n)
  let count := n*(n+1)/2
  guard (fields.size ≥ count+3)
  let data ← (fields.extract 1 (count+1)).mapM String.toNat?
  let order ← fields[count+1]!.toNat?
  let d ← fields[count+2]!.toNat?
  let graph : Canon.QuarticCheck.Row := ⟨n,data.toList,order,d⟩
  if ordinary then
    guard (fields.size == count+3+d)
    let masks ← (fields.extract (count+3) fields.size).toList.mapM String.toNat?
    return ⟨graph,.ordinary masks⟩
  guard (fields.size == count+3+4*d)
  let mut claim := []
  for k in [0:d] do
    let start := count+3+4*k
    let r ← fields[start]!.toNat?
    let a ← fields[start+1]!.toInt?
    let b ← fields[start+2]!.toInt?
    let half ← fields[start+3]!.toNat?
    guard (half ≤ 1)
    claim := Descriptor.mk r ⟨a,b⟩ (half == 1) :: claim
  return ⟨graph,.fourier claim.reverse⟩

def main (args : List String) : IO Unit := do
  let ordinary := args.head? == some "--ordinary"
  let [degree, file] := (if ordinary then args.drop 1 else args)
    | throw (IO.userError "expected [--ordinary] DEGREE FILE")
  let some n := degree.toNat? | throw (IO.userError "expected natural degree")
  if n > 12 then throw (IO.userError "degree exceeds 12")
  let input ← IO.FS.Handle.mk file .read
  let mut rows := 0
  let mut total := 0
  let mut entries := []
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some c := parse ordinary n line
      | throw (IO.userError s!"malformed basis row {rows+1}")
    let some e := Certificate.row n c
      | throw (IO.userError s!"invalid basis row {rows+1}")
    rows := rows+1
    total := total + e.dim
    entries := e :: entries
  if !Canon.QuarticCheck.complete n entries.reverse then
    throw (IO.userError "atlas coverage failed")
  IO.println s!"checked {rows} rows, {total} basis elements"

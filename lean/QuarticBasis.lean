import Canon.Quartic.Basis

/-! Check each row from `quartic basis N` independently. This command
does not check absence of duplicate or missing topologies. -/

open Canon.Quartic

private def parse (n : Nat) (line : String) : Option (Matrix × Nat × List Descriptor) := do
  let fields := (line.trimAscii.toString.splitOn " ").toArray
  guard ((← fields[0]?).toNat? == some n)
  let count := n*(n+1)/2
  guard (fields.size ≥ count+3)
  let data ← (fields.extract 1 (count+1)).mapM String.toNat?
  let matrix : Matrix := fun a b =>
    let i := min a b
    let j := max a b
    data[i*n-i*(i-1)/2+(j-i)]?.getD 0
  let order ← fields[count+1]!.toNat?
  let d ← fields[count+2]!.toNat?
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
  return (matrix, order, claim.reverse)

def main (args : List String) : IO Unit := do
  let [degree, file] := args | throw (IO.userError "expected DEGREE FILE")
  let some n := degree.toNat? | throw (IO.userError "expected natural degree")
  if n > 12 then throw (IO.userError "degree exceeds 12")
  let input ← IO.FS.Handle.mk file .read
  let mut rows := 0
  let mut total := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (m, order, claim) := parse n line
      | throw (IO.userError s!"malformed basis row {rows+1}")
    if !verifyBasis n m order claim then
      throw (IO.userError s!"invalid basis row {rows+1}")
    rows := rows+1
    total := total+claim.length
  if rows == 0 then throw (IO.userError "no rows")
  IO.println s!"checked {rows} rows, {total} basis elements"

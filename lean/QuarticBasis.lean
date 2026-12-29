import Canon.Quartic.Monomial

/-! Check each row from `quartic basis N` independently. This command
does not check absence of duplicate or missing topologies. -/

open Canon.Quartic

private def parse (ordinary : Bool) (n : Nat) (line : String) : Option (Nat × Bool) := do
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
  if ordinary then
    guard (fields.size == count+3+d)
    let masks ← (fields.extract (count+3) fields.size).toList.mapM String.toNat?
    return (d, Ordinary.verify n matrix order masks)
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
  return (d, verifyBasis n matrix order claim.reverse)

def main (args : List String) : IO Unit := do
  let ordinary := args.head? == some "--ordinary"
  let [degree, file] := (if ordinary then args.drop 1 else args)
    | throw (IO.userError "expected [--ordinary] DEGREE FILE")
  let some n := degree.toNat? | throw (IO.userError "expected natural degree")
  if n > 12 then throw (IO.userError "degree exceeds 12")
  let input ← IO.FS.Handle.mk file .read
  let mut rows := 0
  let mut total := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (d, valid) := parse ordinary n line
      | throw (IO.userError s!"malformed basis row {rows+1}")
    if !valid then
      throw (IO.userError s!"invalid basis row {rows+1}")
    rows := rows+1
    total := total + d
  if rows == 0 then throw (IO.userError "no rows")
  IO.println s!"checked {rows} rows, {total} basis elements"

import Canon.PhaseCheck

/-! Read four Rust witnesses. The equations are fixed independently in Lean. -/
open Canon.Torus Canon.PhaseCheck.Examples

private def phase (s : String) : Option Turn := do
  let [n,d] := s.splitOn "/" | none
  let n ← n.toNat?
  let d ← d.toNat?
  guard (n < d)
  return Turn.ofRat ((n : Rat) / (d : Rat))

private def replay (input : String) : Option Bool := do
  let [klein,sign,point,reg,""] := input.splitOn "\n" | none
  let "klein" :: z := klein.splitOn " " | none
  let "sign" :: x := sign.splitOn " " | none
  let "point" :: y := point.splitOn " " | none
  let "regular" :: v := reg.splitOn " " | none
  let a ← z.mapM String.toInt?
  let b ← x.mapM phase
  let c ← y.mapM String.toInt?
  let d ← v.mapM phase
  return checkKlein a && checkSign b && checkPoint c && checkRegular d

def main : IO UInt32 := do
  if replay (← (← IO.getStdin).readToEnd) == some true then
    IO.println "verified two gauges and two obstructions"
    return 0
  IO.eprintln "invalid pointed examples or certificates"
  return 1

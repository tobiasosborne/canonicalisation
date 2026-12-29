import Canon.DefectTrace
import Std.Internal.Parsec.ByteArray

/-! Text adapter for the typed defect-v1 checker. Parsing and I/O are
outside the theorem. Input counts are checked before allocating arrays. -/

open Std.Internal.Parsec Std.Internal.Parsec.ByteArray
open Canon.Defect

private def white (c : UInt8) : Bool :=
  c == 32 || c == 9 || c == 10 || c == 12 || c == 13

private def remaining : Parser Nat := fun it => .success it it.remainingBytes

private def gap : Parser Unit := do
  let some c ← peek? | return ()
  if !white c then fail "missing token separator"
  ws
  if (← peek?) == some 12 then
    let _ ← takeWhileAtMost white (← remaining)
    return ()

private def number : Parser Nat := digits <* gap

private def signed : Parser Bool :=
  ((skipByteChar '+' *> pure false) <|> (skipByteChar '-' *> pure true)) <* gap

private def bit : Parser Bool :=
  ((skipByteChar '0' *> pure false) <|> (skipByteChar '1' *> pure true)) <* gap

private def operation : Parser Op := do
  if (← peek?) == some 'm'.toUInt8 then
    skipByteChar 'm'
    gap
    return .measure (← number) (← number) (← bit) (← bit)
  let inv ← signed
  return .braid (← number) inv

private def parse (bytes : Nat) : Parser Trace := do
  let _ ← takeWhileAtMost white bytes
  skipString "defect-v1"
  gap
  let n ← number
  if n % 2 ≠ 0 || n > 2^31 || n > bytes then fail "invalid defect count"
  let signs : Canon.Crossed.Signs := ⟨← signed, ← signed, ← signed⟩
  let minusSide ← signed
  let k ← number
  if k > bytes then fail "invalid operation count"
  let mut channels := #[]
  for _ in [:n/2] do channels := channels.push (← bit)
  let mut ops := #[]
  for _ in [:k] do ops := ops.push (← operation)
  skipString "final"
  gap
  let halves ← number
  let mut output := #[]
  for _ in [:n/2] do output := output.push (← number, ← number, ← bit)
  eof
  return ⟨signs, minusSide, channels, ops.toList, halves, output⟩

def main : IO UInt32 := do
  let input := (← (← IO.getStdin).readToEnd).toUTF8
  match (parse input.size).run input with
  | .error msg =>
    IO.eprintln s!"invalid defect trace at {msg}"
    return 1
  | .ok t =>
    if check t then
      let probability := if t.halves = 0 then "1" else s!"2^-{t.halves}"
      IO.println s!"verified {2*t.channels.size} defects, {t.ops.length} operations, probability {probability}"
      return 0
    IO.eprintln "invalid defect trace or certificate"
    return 1

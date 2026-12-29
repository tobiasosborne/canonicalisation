import Canon.Quartic.Directory

/-! Read the Rust directory format and apply the checked transition
once per row. Each batch reads its predecessor from the same immutable
file. Only one batch per worker and the compact graph entries survive. -/
open Canon.Quartic.Directory

private def record (bytes : ByteArray) (i n : Nat) : Cell := Id.run do
  let mut digits := []
  for k in [0:n] do
    let x := bytes[i+k]!.toNat
    digits := x % 16 :: x / 16 :: digits
  let mut stop := 0
  for k in [0:4] do
    stop := 256 * stop + bytes[i+n+(3-k)]!.toNat
  return ⟨digits.reverse, stop⟩

private structure Batch where
  entries : List Canon.QuarticCheck.Entry
  answer : Option String
  stop : Nat

private def checkBatch (bytes : ByteArray) (n first last : Nat) (query : Option Nat) :
    Except String Batch := do
  let mut answer := none
  let mut entries := []
  let mut prev := none
  let mut start := 0
  if first > 0 then
    let cell := record bytes (9+(first-1)*(n+4)) n
    prev := some cell.digits
    start := cell.stop
  for i in [first:last] do
    let cell := record bytes (9+i*(n+4)) n
    let some (claim,e) := step n start prev cell
      | throw s!"invalid index record at rank {i}"
    if let some k := query then
      if start ≤ k && k < cell.stop then
        let j := k-start
        let some d := claim.basis[j]? | throw "invalid basis interval"
        answer := some s!"basis @{k}  diagram {i}  local {j}  descriptor ({d.root}, {d.a}, {d.b}, {d.half})"
    entries := e :: entries
    prev := some cell.digits
    start := cell.stop
  return ⟨entries.reverse,answer,start⟩

def main (args : List String) : IO Unit := do
  let progress := args.head? == some "--progress"
  let (file, query) ← match (if progress then args.drop 1 else args) with
    | [file] => pure (file, none)
    | [file, rank] =>
      let some k := rank.toNat? | throw (IO.userError "expected a natural basis rank")
      pure (file, some k)
    | _ => throw (IO.userError "expected [--progress] INDEX [BASIS_RANK]")
  let bytes ← IO.FS.readBinFile file
  unless bytes.size ≥ 9 && bytes.extract 0 8 == "QUARTIC\x01".toUTF8 do
    throw (IO.userError "invalid index header")
  let n := bytes[8]!.toNat
  unless n ≤ 12 && (bytes.size-9) % (n+4) == 0 do
    throw (IO.userError "unsupported degree or truncated index")
  let length := (bytes.size-9) / (n+4)
  let mut answer := none
  let mut results := []
  let mut stop := 0
  let mut queue : Std.Queue (Task (Except String Batch)) := ∅
  let batches := (length+255)/256
  -- Bounded FIFO to preserve file order without scheduling all jobs at once.
  for b in [0:batches+7] do
    if b < batches then
      let t := Task.spawn fun _ => checkBatch bytes n (256*b) (min length (256*(b+1))) query
      queue := queue.enqueue t
    if b ≥ 7 then
      let some (t,rest) := queue.dequeue? | throw (IO.userError "missing batch")
      queue := rest
      match t.get with
      | .error msg => throw (IO.userError msg)
      | .ok chunk =>
        results := chunk.entries :: results
        stop := chunk.stop
        if chunk.answer.isSome then answer := chunk.answer
        if progress && ((b-6) % 256 == 0 || b-6 == batches) then
          IO.eprintln s!"checked {min length (256*(b-6))}/{length} records, {stop} elements"
  unless Canon.QuarticCheck.complete n results.reverse.flatten do
    throw (IO.userError "incomplete index or duplicate diagram")
  IO.println s!"indexed degree {n}  diagrams {length}  basis {stop}"
  if query.isSome then
    let some text := answer | throw (IO.userError "basis rank out of range")
    IO.println text

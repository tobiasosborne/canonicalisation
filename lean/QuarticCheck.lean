import Canon.QuarticCheck.Atlas

open Canon.QuarticCheck

/-- Read decimal numbers separated by single spaces. -/
private def numbers (line : String) : Option (Array Nat) :=
  let bytes := line.toUTF8
  let rec go (i : Nat) : Nat → Nat → Bool → Array Nat → Option (Array Nat)
    | 0, k, digit, out => if digit then some (out.push k) else none
    | fuel + 1, k, digit, out =>
      let c := bytes.get! i
      if 48 ≤ c && c ≤ 57 then go (i + 1) fuel (10 * k + (c - 48).toNat) true out
      else if c == 32 && digit then go (i + 1) fuel 0 false (out.push k)
      else none
  go 0 bytes.size 0 false #[]

private def parseRow (n : Nat) (line : String) : Option Row := do
  let xs ← numbers line
  let k := n * (n + 1) / 2
  guard (xs.size == k + 3)
  return { degree := xs[0]!, edges := (xs.extract 1 (k + 1)).toList, order := xs[k + 1]!,
           dim := xs[k + 2]! }

private partial def readBatch (input : IO.FS.Stream) (n size line : Nat) (rows : List Row) :
    IO (List Row × Nat × Bool) := do
  if size == 0 then return (rows.reverse, line, true)
  let text ← input.getLine
  if text.isEmpty then return (rows.reverse, line, false)
  let body := if text.endsWith "\n" then (text.dropEnd 1).toString else text
  let some row := parseRow n body
    | throw (IO.userError s!"line {line}: expected {n * (n + 1) / 2 + 3} decimal fields")
  readBatch input n (size - 1) (line + 1) (row :: rows)

private structure Batch where
  first : Nat
  rows : List Row
  task : Task (Option (List Entry))

private def failure (n : Nat) (b : Batch) : String := Id.run do
  let mut line := b.first
  for row in b.rows do
    if (checkRow n row).isNone then return s!"line {line}: row rejected"
    line := line + 1
  return s!"line {b.first}: batch rejected"

private partial def loop (input : IO.FS.Stream) (n line : Nat) (more : Bool)
    (queue : Std.Queue Batch) (busy : Nat) (done : List (List Entry)) : IO (List (List Entry)) := do
  if more && busy < 12 then
    let (rows, next, more) ← readBatch input n 256 line []
    let task := Task.spawn fun _ => checkRows n rows
    loop input n next more (queue.enqueue { first := line, rows, task }) (busy + 1) done
  else
    match queue.dequeue? with
    | none => return done
    | some (b, queue) =>
      match b.task.get with
      | none => throw (IO.userError (failure n b))
      | some es => loop input n line more queue (busy - 1) (es :: done)

def main (args : List String) : IO UInt32 := do
  try
    let (degree, input) ← match args with
      | [degree] => pure (degree, ← IO.getStdin)
      | [degree, file] => pure (degree, IO.FS.Stream.ofHandle (← IO.FS.Handle.mk file .read))
      | _ => throw (IO.userError "usage: quartic-check <degree> [rows]")
    let some n := degree.toNat? | throw (IO.userError "expected a decimal degree")
    let entries := (← loop input n 1 true ∅ 0 []).reverse.flatten
    unless mass n entries == oddProduct (2 * n) do
      throw (IO.userError s!"orbit sizes add to {mass n entries}, expected {oddProduct (2 * n)}")
    unless complete n entries do
      throw (IO.userError "two rows have the same fingerprint")
    let dim := entries.foldl (fun k e => k + e.dim) 0
    IO.println s!"verified degree {n}: {entries.length} diagrams, {oddProduct (2 * n)} matchings, curvature dimension {dim}"
    return 0
  catch error =>
    IO.eprintln s!"quartic-check: {error}"
    return 1

import Canon.Quartic.Compact

/-!
# Streaming replay of compact basis files

Each line holds the degree, the upper triangle, the symmetry order, the
dimension and one quadruple `root a b half` per element. Fields are decimal
integers separated by single spaces. Batches of lines are parsed and checked
by separate tasks. Only the entries needed for coverage are kept.
-/

namespace Canon.Quartic.Compact

open Canon.QuarticCheck

/-- Read signed decimal numbers separated by single spaces. -/
def numbers (line : String) : Option (Array Int) :=
  let bytes := line.toUTF8
  let rec go (i : Nat) : Nat → Nat → Bool → Bool → Array Int → Option (Array Int)
    | 0, k, neg, digit, out =>
      if digit then some (out.push (if neg then -(k : Int) else k)) else none
    | fuel + 1, k, neg, digit, out =>
      let c := bytes.get! i
      if 48 ≤ c && c ≤ 57 then go (i + 1) fuel (10 * k + (c - 48).toNat) neg true out
      else if c == 32 && digit then
        go (i + 1) fuel 0 false false (out.push (if neg then -(k : Int) else k))
      else if c == 45 && !digit && !neg then go (i + 1) fuel 0 true false out
      else none
  go 0 bytes.size 0 false false #[]

def natural (x : Int) : Option Nat := if 0 ≤ x then some x.toNat else none

/-- Read the last `k` quadruples in front of the elements already read. -/
def readElements (xs : Array Int) (start : Nat) : Nat → List Element → Option (List Element)
  | 0, out => some out
  | k + 1, out => do
    let i := start + 4 * k
    let root ← natural xs[i]!
    let half := xs[i + 3]!
    guard (half == 0 || half == 1)
    readElements xs start k (⟨root, xs[i + 1]!, xs[i + 2]!, half == 1⟩ :: out)

/-- Read a row whose length agrees with its degree and dimension. -/
def parse (n : Nat) (line : String) : Option Claim := do
  let xs ← numbers line
  let k := n * (n + 1) / 2
  guard (k + 3 ≤ xs.size)
  let degree ← natural xs[0]!
  let edges ← (xs.extract 1 (k + 1)).toList.mapM natural
  let order ← natural xs[k + 1]!
  let dim ← natural xs[k + 2]!
  guard (xs.size == k + 3 + 4 * dim)
  let basis ← readElements xs (k + 3) dim []
  return ⟨⟨degree, edges, order, dim⟩, basis⟩

/-- Parse and check one batch of lines. -/
def checkLines (n : Nat) (lines : List String) : Option (List Entry) :=
  lines.mapM (parse n) >>= checkRows n

private partial def readBatch (input : IO.FS.Stream) : Nat → List String → IO (List String × Bool)
  | 0, lines => return (lines.reverse, true)
  | size + 1, lines => do
    let text ← input.getLine
    if text.isEmpty then return (lines.reverse, false)
    let body := if text.endsWith "\n" then (text.dropEnd 1).toString else text
    readBatch input size (body :: lines)

private structure Batch where
  first : Nat
  lines : List String
  task : Task (Option (List Entry))

private def failure (n : Nat) (b : Batch) : String := Id.run do
  let mut line := b.first
  for text in b.lines do
    match parse n text with
    | none => return s!"malformed basis row {line}"
    | some c => if (checkRow n c).isNone then return s!"invalid basis row {line}"
    line := line + 1
  return s!"invalid batch at row {b.first}"

private partial def loop (input : IO.FS.Stream) (n line : Nat) (more : Bool)
    (queue : Std.Queue Batch) (busy : Nat) (done : List (List Entry)) : IO (List (List Entry)) := do
  if more && busy < 8 then
    let (lines, more) ← readBatch input 64 []
    let task := Task.spawn fun _ => checkLines n lines
    loop input n (line + lines.length) more (queue.enqueue { first := line, lines, task })
      (busy + 1) done
  else
    match queue.dequeue? with
    | none => return done
    | some (b, queue) =>
      match b.task.get with
      | none => throw (IO.userError (failure n b))
      | some es => loop input n line more queue (busy - 1) (es :: done)

/-- Check a file or standard input, then test coverage of all graphs. -/
def replay (args : List String) : IO UInt32 := do
  try
    let (degree, input) ← match args with
      | [degree] => pure (degree, ← IO.getStdin)
      | [degree, file] => pure (degree, IO.FS.Stream.ofHandle (← IO.FS.Handle.mk file .read))
      | _ => throw (IO.userError "usage: quartic-compact <degree> [rows]")
    let some n := degree.toNat? | throw (IO.userError "expected a decimal degree")
    if n > 12 then throw (IO.userError "degree exceeds 12")
    let entries := (← loop input n 1 true ∅ 0 []).reverse.flatten
    unless mass n entries == oddProduct (2 * n) do
      throw (IO.userError s!"orbit sizes add to {mass n entries}, expected {oddProduct (2 * n)}")
    unless complete n entries do
      throw (IO.userError "two rows have the same fingerprint")
    let dim := entries.foldl (fun k e => k + e.dim) 0
    IO.println s!"verified degree {n}: {entries.length} diagrams, {dim} basis elements"
    return 0
  catch error =>
    IO.eprintln s!"quartic-compact: {error}"
    return 1

end Canon.Quartic.Compact

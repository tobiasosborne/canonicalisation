import Canon.Quartic.Complete

/-!
# Streaming replay of compact basis files

Each line holds the degree, the upper triangle, the symmetry order, the
dimension and one quadruple `root a b half` per element. Fields are decimal
integers separated by single spaces. Batches of lines are parsed and checked
by separate tasks. Only the entries needed for coverage are kept. `stream` is
the same loop for any row format.

`accepted` is the statement about the lines of a file. The loop that reads
them and joins the batches is not covered by a theorem.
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

/-- Parse and check one line. -/
def checkLine (n : Nat) (line : String) : Except String Entry :=
  match parse n line with
  | none => .error "malformed basis row"
  | some c =>
    match checkRow n c with
    | none => .error "invalid basis row"
    | some e => .ok e

/-- Check a batch of lines, and number the first one that fails. -/
def checkLines (check : String → Except String Entry) : Nat → List String →
    Except String (List Entry)
  | _, [] => .ok []
  | k, line :: lines =>
    match check line with
    | .error reason => .error s!"{reason} {k}"
    | .ok e =>
      match checkLines check (k + 1) lines with
      | .error reason => .error reason
      | .ok es => .ok (e :: es)

/-- Batches can be checked separately. -/
theorem checkLines_append {check : String → Except String Entry} {lines more : List String}
    {es fs : List Entry} {k m : Nat} (h : checkLines check k lines = .ok es)
    (h' : checkLines check m more = .ok fs) :
    checkLines check k (lines ++ more) = .ok (es ++ fs) := by
  have number (xs : List String) : ∀ {gs : List Entry} (i j : Nat),
      checkLines check i xs = .ok gs → checkLines check j xs = .ok gs := by
    induction xs with
    | nil => exact fun _ _ h => h
    | cons x xs ih =>
      intro gs i j h
      rw [checkLines] at h ⊢
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i e hx _ hs he
          cases h
          simp only [ih _ (j + 1) he]
  induction lines generalizing es k with
  | nil => cases h; exact number _ _ _ h'
  | cons line lines ih =>
    rw [checkLines] at h
    rw [List.cons_append, checkLines]
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i e hx _ hs he
        cases h
        simp only [ih he]
        rfl

theorem checkLines_sound {n k : Nat} {lines : List String} {es : List Entry}
    (h : checkLines (checkLine n) k lines = .ok es) :
    ∃ cs, lines.mapM (parse n) = some cs ∧ checkRows n cs = some es := by
  induction lines generalizing es k with
  | nil => cases h; exact ⟨[], rfl, rfl⟩
  | cons line lines ih =>
    rw [checkLines] at h
    split at h
    · cases h
    · rename_i e hx
      split at h
      · cases h
      · rename_i es' hs
        cases h
        obtain ⟨cs, hc, ok⟩ := ih hs
        rw [checkLine] at hx
        split at hx
        · cases hx
        · rename_i c hp
          split at hx
          · cases hx
          · rename_i e' he
            cases hx
            exact ⟨c :: cs, by simp [List.mapM_cons, hp, hc], by simp only [checkRows, he, ok]⟩

/-- If every line passes and the entries are complete, then the parsed claims
give a basis of all curvature contractions of degree `n`. -/
theorem accepted {n k : Nat} {lines : List String} {es : List Entry}
    (h : checkLines (checkLine n) k lines = .ok es) (ok : complete n es = true) :
    ∃ cs, lines.mapM (parse n) = some cs ∧ ∃ M, Complete (n := n) cs M := by
  obtain ⟨cs, hc, rows⟩ := checkLines_sound h
  exact ⟨cs, hc, complete_sound rows ok⟩

private partial def readBatch (input : IO.FS.Stream) : Nat → List String → IO (List String × Bool)
  | 0, lines => return (lines.reverse, true)
  | size + 1, lines => do
    let text ← input.getLine
    if text.isEmpty then return (lines.reverse, false)
    let body := if text.endsWith "\n" then (text.dropEnd 1).toString else text
    readBatch input size (body :: lines)

private partial def loop (input : IO.FS.Stream) (check : String → Except String Entry) (line : Nat)
    (more : Bool) (queue : Std.Queue (Task (Except String (List Entry)))) (busy : Nat)
    (done : List (List Entry)) : IO (List (List Entry)) := do
  if more && busy < 8 then
    let (lines, more) ← readBatch input 64 []
    let task := Task.spawn fun _ => checkLines check line lines
    loop input check (line + lines.length) more (queue.enqueue task) (busy + 1) done
  else
    match queue.dequeue? with
    | none => return done
    | some (task, queue) =>
      match task.get with
      | .error reason => throw (IO.userError reason)
      | .ok es => loop input check line more queue (busy - 1) (es :: done)

/-- Check the rows of a file or of standard input, then test coverage of all
graphs. The arguments are the degree and an optional path. -/
def stream (name : String) (check : Nat → String → Except String Entry) (args : List String) :
    IO UInt32 := do
  try
    let (degree, input) ← match args with
      | [degree] => pure (degree, ← IO.getStdin)
      | [degree, file] => pure (degree, IO.FS.Stream.ofHandle (← IO.FS.Handle.mk file .read))
      | _ => throw (IO.userError s!"usage: {name} <degree> [rows]")
    let some n := degree.toNat? | throw (IO.userError "expected a decimal degree")
    if n > 12 then throw (IO.userError "degree exceeds 12")
    let entries := (← loop input (check n) 1 true ∅ 0 []).reverse.flatten
    unless mass n entries == oddProduct (2 * n) do
      throw (IO.userError s!"orbit sizes add to {mass n entries}, expected {oddProduct (2 * n)}")
    unless complete n entries do
      throw (IO.userError "two rows have the same fingerprint")
    let dim := entries.foldl (fun k e => k + e.dim) 0
    IO.println s!"verified degree {n}: {entries.length} diagrams, {dim} basis elements"
    return 0
  catch error =>
    IO.eprintln s!"{name}: {error}"
    return 1

def replay (args : List String) : IO UInt32 := stream "quartic-compact" checkLine args

end Canon.Quartic.Compact

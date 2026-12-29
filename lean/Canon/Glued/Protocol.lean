import Canon.Glued.Check
import Canon.Tokens

/-!
# Replay of two separate files

Input and certificate use whitespace-delimited tokens. The input determines
the width of every row. All indices are zero-based. The endpoint tables
must round-trip to the word that was read.
-/

namespace Canon.Glued.Protocol

open QuarticCheck Tokens

variable {n : Nat}

def word (w : Vector (Slot n) (4 * n)) :=
  (List.finRange (4 * n)).map fun s => (w s).val

def slots (n : Nat) (xs : List Nat) : Option {w : Vector (Slot n) (4 * n) // word w = xs} :=
  let w := tab fun i : Slot n =>
    let j := xs[i.val]?.getD (4 * n)
    if h : j < 4 * n then (⟨j, h⟩ : Slot n) else i
  if e : word w = xs then some ⟨w, e⟩ else none

def matching (n : Nat) (xs : List Nat) : Option {M : Matching n // word M.mate = xs} := do
  let ⟨m, hm⟩ ← slots n xs
  if h : allFin (4 * n) (fun s => m (m s) == s && m s != s) then
    have e (s : Slot n) : m (m s) = s ∧ m s ≠ s := by
      simpa only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] using allFin_iff.mp h s
    return ⟨⟨m, fun s => (e s).1, fun s => (e s).2⟩, hm⟩
  else none

def move (n : Nat) (xs : List Nat) : Option {g : Move n // word g.push = xs} := do
  let ⟨p, hp⟩ ← slots n xs
  let q := tab fun s : Slot n => (findFin fun t => p t == s).getD s
  if h : allFin (4 * n) (fun s =>
      q (p s) == s && p (q s) == s &&
      vertex (p s) == vertex (p (slot (vertex s) 0)) &&
      vertex (q s) == vertex (q (slot (vertex s) 0))) then
    have e (s : Slot n) : ((q (p s) = s ∧ p (q s) = s) ∧
        vertex (p s) = vertex (p (slot (vertex s) 0))) ∧
        vertex (q s) = vertex (q (slot (vertex s) 0)) := by
      simpa only [Bool.and_eq_true, beq_iff_eq] using allFin_iff.mp h s
    return ⟨⟨p, q, fun s => (e s).1.1.1, fun s => (e s).1.1.2,
      fun s => (e s).1.2, fun s => (e s).2⟩, hp⟩
  else none

structure Problem where
  left : Nat
  right : Nat
  body : Input

def Problem.degree (p : Problem) := p.left + p.right
def Problem.cut (p : Problem) := initial p.degree p.left

private def row (label : String) (width : Nat) : Parser (List Nat) := do
  expect label
  readMany (natural "slot") width

def problem : Parser Problem := do
  expect "quartic-gluing-v1"
  let l ← natural "left degree"
  let r ← natural "right degree"
  if l + r > 12 then throw "expected at most twelve vertices"
  let a ← row "left" (4 * l)
  let b ← row "right" (4 * r)
  expect "joining"
  let k ← natural "leg count"
  if k > 4 * min l r then throw "more legs than slots"
  let f ← readMany (natural "leg") k
  return ⟨l, r, a, b, f⟩

private def readMatching (n : Nat) (label : String) : Parser (Matching n) := do
  let some M := matching n (← row label (4 * n))
    | throw s!"invalid {label} matching"
  return M.val

/-- Inject the side's local slots as a consecutive block in the caller's
order, fixing the entire complement. -/
def extend (n offset : Nat) (xs : List Nat) : List Nat :=
  List.range offset ++ xs.map (offset + ·) ++
  (List.range (4 * n)).drop (offset + xs.length)

private def readMove (n offset width : Nat) : Parser (Move n) := do
  let xs ← readMany (natural "image") width
  unless xs.all (· < width) do throw "slot image out of range"
  let some g := move n (extend n offset xs)
    | throw "expected a block permutation"
  return g.val

private def generators (label : String) (n offset width : Nat) : Parser (List (Move n)) := do
  expect label
  let count ← natural "generator count"
  if width == 0 && count != 0 then throw "expected no generators on an empty set"
  readMany (readMove n offset width) count

private def numerator : Parser Int := do
  let t ← nextToken "numerator"
  if (t.dropPrefix '-').all Char.isDigit then
    if let some z := t.toInt? then return z
  throw "expected a signed decimal numerator"

private def term (n : Nat) : Parser (Nat × Rat) := do
  let mask ← natural "mask"
  if mask ≥ 2 ^ n then throw "mask out of range"
  let a ← numerator
  let b ← natural "denominator"
  if b == 0 || a.natAbs.gcd b != 1 then throw "expected a reduced fraction with positive denominator"
  return (mask, mkRat a b)

private def orders (label : String) : Parser (Nat × Nat × Nat) := do
  expect label
  return (← natural "order", ← natural "image order", ← natural "kernel order")

def claim (p : Problem) : Parser (Claim p.degree) := do
  let n := p.degree
  expect "glued-v1"
  let input ← readMatching n "mates"
  let rep ← readMatching n "representative"
  expect "transport"
  let transport ← readMove n 0 (4 * n)
  expect "orders"
  let order ← natural "full order"
  let orbit ← natural "orbit size"
  let marked ← natural "marked order"
  let placements ← natural "placements"
  let matchings ← natural "matchings"
  let (l, li, lk) ← orders "left"
  let (r, ri, rk) ← orders "right"
  expect "signs"
  let signs : Signs := ⟨← resultSign, ← resultSign, ← resultSign, ← resultSign, ← resultSign⟩
  let gs ← generators "full-generators" n 0 (4 * n)
  let hs ← generators "marked-generators" n 0 (4 * n)
  let ls ← generators "left-generators" n 0 (4 * p.left)
  let rs ← generators "right-generators" n (4 * p.left) (4 * p.right)
  expect "basis"
  let d ← natural "basis length"
  if d > 2 ^ n then throw "too many basis entries"
  let basis ← readMany (term n) d
  return ⟨input, rep, transport, ⟨order, gs⟩, ⟨marked, hs⟩, ⟨⟨l, ls⟩, li, lk⟩,
    ⟨⟨r, rs⟩, ri, rk⟩, orbit, placements, matchings, signs, basis⟩

/-- The executable can only return a successfully verified result. -/
structure Checked where
  supplied : Problem
  answer : Claim supplied.degree
  valid : Verified supplied.body supplied.cut answer

def replay (input certificate : String) : Except String Checked := do
  let p ← parseAll problem input
  let r ← parseAll (claim p) certificate
  if ok : check p.body p.cut r then
    return ⟨p, r, check_sound ok⟩
  else throw "certificate does not verify against this gluing"

theorem replay_supplied {input certificate : String} {c : Checked}
    (h : replay input certificate = .ok c) :
    parseAll problem input = .ok c.supplied ∧
    parseAll (claim c.supplied) certificate = .ok c.answer := by
  unfold replay at h
  cases a : parseAll problem input with
  | error e => simp [a, bind, Except.bind] at h
  | ok p =>
    cases b : parseAll (claim p) certificate with
    | error e => simp [a, b, bind, Except.bind] at h
    | ok r =>
      simp only [a, b, bind, Except.bind] at h
      split at h
      · cases h; exact ⟨rfl, b⟩
      · cases h

end Canon.Glued.Protocol

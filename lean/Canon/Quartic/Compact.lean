import Canon.QuarticCheck.Atlas

/-!
# Compact bases read off the checked labels

A compact element is a frequency word, a multiplier `a + b * ω` and a flag for
the factor one half. The checker for graph rows already labels every word by
its orbit and an exponent. One pass over the roots of that table lists the
expected elements. No orbit is traversed again.

An element is a rational combination of contractions along the diagram of the
row. `Soundness` proves that the accepted elements are a basis of all such
combinations modulo the curvature relations.
-/

namespace Canon.Quartic.Compact

open Canon.QuarticCheck

/-- The combination `Tr ((a + b * ω) E_root)`, halved when `half` is set. -/
structure Element where
  root : Nat
  a : Int
  b : Int
  half : Bool
  deriving DecidableEq, Repr, Inhabited

/-- A graph row together with the elements claimed for it. -/
structure Claim where
  graph : Row
  basis : List Element

/-- The multiplier of an orbit that conjugation maps to itself. The conjugate
of the root value is `ω ^ k` times that value, with a minus sign in odd degree. -/
def multiplier (odd : Bool) (k : Nat) : Int × Int :=
  match odd, k with
  | false, 0 => (1, 0)
  | false, 1 => (-1, -1)
  | false, _ => (0, 1)
  | true, 0 => (1, 2)
  | true, 1 => (1, -1)
  | true, _ => (-2, -1)

variable {N : Nat}

/-- Elements at a live root `r`. The orbit of the complementary word belongs to
a root `p`. Its elements are listed at the smaller of `r` and `p`. -/
@[inline] def block (odd : Bool) (L : Labels N) (r : Fin N) : List Element :=
  let l := L.lab ⟨N - 1 - r.val, by omega⟩
  let p := l / 3
  if p < r.val then []
  else if p = r.val then
    let z := multiplier odd (l % 3)
    [⟨r.val, z.1, z.2, true⟩]
  else [⟨r.val, 1, 0, false⟩, ⟨r.val, 0, 1, false⟩]

/-- Prepend the elements at the roots below `k`. -/
def collect (odd : Bool) (L : Labels N) : (k : Nat) → k ≤ N → List Element → List Element
  | 0, _, out => out
  | k + 1, h, out =>
    collect odd L k (Nat.le_of_succ_le h)
      (if alive L ⟨k, h⟩ then block odd L ⟨k, h⟩ ++ out else out)

def elements (odd : Bool) (L : Labels N) : List Element := collect odd L N (Nat.le_refl N) []

/-- Check a graph row and its elements against the same generators and labels. -/
def checkRow (n : Nat) (c : Claim) : Option Entry :=
  if c.graph.degree = n then
    match realise n c.graph.edges with
    | none => none
    | some M =>
      let d := strong (ends M.val)
      match symmetries M.val d with
      | none => none
      | some (S, k) =>
        let Ts := S.map fun g => table g.val
        let L := label Ts
        if k = c.graph.order ∧ consistent Ts L ∧ countFin (2 ^ n) (alive L) = c.graph.dim ∧
            c.basis.length = c.graph.dim ∧ c.basis = elements (n % 2 == 1) L then
          some { print := total d, order := c.graph.order, dim := c.graph.dim }
        else none
  else none

/-- Check claims in order, stopping at the first failure. -/
def checkRows (n : Nat) : List Claim → Option (List Entry)
  | [] => some []
  | c :: cs =>
    match checkRow n c with
    | none => none
    | some e =>
      match checkRows n cs with
      | none => none
      | some es => some (e :: es)

end Canon.Quartic.Compact

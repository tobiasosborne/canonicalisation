import Canon.Quartic.Fourier

/-! Character factors after averaging over permutations of parallel edges. -/
namespace Canon.Quartic.Character

abbrev Pair := Int × Int
abbrev Matrix := Pair × Pair

def axis (g : Phase) (j : Fin 3) : Fin 3 := g.2 + if g.1 then -j else j

def after (g h : Phase) : Phase := (g.1 ^^ h.1, axis g h.2)

def pairing (j : Fin 3) : Pair :=
  if j = 0 then (1, 0) else if j = 1 then (0, 1) else (-1, -1)

def image (g : Phase) (j : Fin 3) : Pair :=
  let v := pairing (axis g j)
  if g.1 then (-v.1, -v.2) else v

def matrix (g : Phase) : Matrix := (image g 0, image g 1)

def act (m : Matrix) (v : Pair) : Pair :=
  (m.1.1 * v.1 + m.2.1 * v.2, m.1.2 * v.1 + m.2.2 * v.2)

def product (m n : Matrix) : Matrix := (act m n.1, act m n.2)

def character (g : Phase) : Int := if g.1 then 0 else if g.2 = 0 then 2 else -1

theorem pair_action : ∀ g j, act (matrix g) (pairing j) = image g j := by
  simp only [Prod.forall]
  decide +kernel

theorem composite : ∀ g h, matrix (after g h) = product (matrix g) (matrix h) := by
  simp only [Prod.forall]
  decide +kernel

/-- The diagonal sum for a whole directed cycle is the trace of the
ordered composite, also when the first move is a reflection. -/
theorem cycle_trace (gs : List Phase) :
    let m := (gs.map matrix).foldl (fun u v => product v u) (matrix (false,0))
    m.1.1 + m.2.2 = character (gs.foldl (fun u v => after v u) (false,0)) := by
  suffices ∀ g, let m := (gs.map matrix).foldl (fun u v => product v u) (matrix g)
                m.1.1 + m.2.2 = character (gs.foldl (fun u v => after v u) g) from
    this (false,0)
  induction gs with
  | nil => simp only [List.map_nil, List.foldl_nil, Prod.forall]; decide +kernel
  | cons g gs ih =>
    intro h
    simp only [List.map_cons, List.foldl_cons, ← composite]
    exact ih (after g h)

/-- The repeated pair singles out an axis. The sum-zero relation
makes the two displayed columns independent at every such axis. -/
def evenLine (j : Fin 3) : Pair :=
  let p := pairing (j + 1)
  let q := pairing (j - 1)
  (p.1 - q.1, p.2 - q.2)

theorem split : ∀ j, let a := pairing j; let b := evenLine j
    a.1*b.2 - a.2*b.1 = 2 := by decide +kernel

theorem transport : ∀ g j,
    act (matrix g) (evenLine j) = evenLine (axis g j) ∧
    act (matrix g) (pairing j) =
      let v := pairing (axis g j); if g.1 then (-v.1,-v.2) else v := by
  simp only [Prod.forall]
  decide +kernel

/-- A simultaneous exchange at a double edge preserves exactly the
equal-parity labels. A loop reversal preserves exactly even parity. -/
def parity (odd : Bool) : Int := if odd then -1 else 1

theorem constraints : ∀ a b,
    (parity a * parity b = 1 ↔ a = b) ∧ (parity a = 1 ↔ a = false) := by
  decide +kernel

/-- A tensor with coefficients (a,b,c,d) in the two binary bases.
A cyclic shift has columns (0,1), (-1,-1). Reflection in zero has
columns (-1,0), (1,1). Fixing both leaves one symmetric line. -/
theorem diagonal_invariants (a b c d : Rat) :
    ((d = a ∧ d - c = b ∧ d - b = c ∧ a-b-c+d = d) ∧
     (a-b-c+d = a ∧ d - b = b ∧ d - c = c)) ↔
    a = 2*b ∧ c = b ∧ d = 2*b := by grind

end Canon.Quartic.Character

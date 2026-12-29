import Canon.FibonacciBraid

/-!
Twists, link numbers and the torus relations. Everything is a polynomial
identity in a root z of 1 + z + z² + z³ + z⁴. No square root of the total
dimension is taken. The link matrix is invertible exactly where five is.
-/

namespace Canon.Fibonacci
open Lean.Grind Charge
variable {K : Type} [CommRing K]

/-- The quantum dimension 1/a = 1 + a of τ. -/
def dimension (z : K) : Charge → K
  | one => 1
  | tau => 1 + parameter z

def channels (a b : Charge) (term : Charge → K) : K :=
  (fuse a b).foldr (fun c acc => term c + acc) 0

/-- Close two linked strands. -/
def link (z : K) (a b : Charge) : K :=
  channels a b fun c => dimension z c * (braid z a b c * braid z b a c)

def twist (z : K) : Charge → K
  | one => 1
  | tau => z*z*z

def times (A B : Charge → Charge → K) (i j : Charge) : K :=
  A i one * B one j + A i tau * B tau j

def total (z : K) : K := dimension z one * dimension z one + dimension z tau * dimension z tau

/-- The Gauss sum of the twists of the root z. The root z⁴ gives the other sum. -/
def gauss (z : K) : K := 1 + dimension z tau * dimension z tau * twist z tau

def gaussInverse (z : K) : K := 1 + dimension z tau * dimension z tau * (z*z)

variable {z : K}

theorem dimension_mul (h : Fifth z) (a b : Charge) :
    dimension z a * dimension z b = channels a b (dimension z) := by
  have r := h.root
  cases a <;> cases b <;> simp only [dimension, channels, fuse, List.foldr] <;> grind

/-- The trace of a curl is the dimension times the twist. -/
theorem twist_exact (h : Fifth z) (a : Charge) :
    channels a a (fun c => dimension z c * braid z a a c) = dimension z a * twist z a := by
  have p := h.power
  unfold Fifth at h
  cases a <;> simp only [dimension, channels, fuse, List.foldr, braid, twist, parameter] <;> grind

theorem balanced (h : Fifth z) (a b c : Charge) (m : c ∈ fuse a b) :
    braid z a b c * braid z b a c * (twist z a * twist z b) = twist z c := by
  have p := h.power
  cases a <;> cases b <;> cases c <;>
    first
      | exact absurd m (by decide)
      | (simp only [braid, twist]; grind)

theorem link_values (h : Fifth z) : link z one one = 1 ∧ link z one tau = dimension z tau ∧
    link z tau one = dimension z tau ∧ link z tau tau = -1 := by
  have p := h.power
  unfold Fifth at h
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [link, dimension, channels, fuse, List.foldr, braid, parameter] <;> grind

/-- S² = D² because every charge is its own dual. -/
theorem link_square (h : Fifth z) (a b : Charge) :
    times (link z) (link z) a b = if a = b then total z else 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := link_values h
  cases a <;> cases b <;> simp [times, h1, h2, h3, h4, total, dimension] <;> grind

/-- (ST)³ = p₊ S². -/
theorem torus (h : Fifth z) (a b : Charge) :
    let st := fun i j => link z i j * twist z j
    times (times st st) st a b = gauss z * times (link z) (link z) a b := by
  obtain ⟨h1,h2,h3,h4⟩ := link_values h
  have p := h.power
  have r := h.root
  unfold Fifth at h
  cases a <;> cases b <;>
    simp only [times, h1, h2, h3, h4, gauss, dimension, twist, parameter] at * <;> grind

theorem gauss_product (h : Fifth z) : gauss z * gaussInverse z = total z := by
  have p := h.power
  have r := h.root
  unfold Fifth at h
  simp only [gauss, gaussInverse, total, dimension, twist, parameter] at *
  grind

/-- The ratio of the Gauss sums, exp(2πi c/4), is a tenth root of unity. -/
theorem central_charge (h : Fifth z) : gauss z = -(z*z*z*z) * gaussInverse z := by
  have p := h.power
  have r := h.root
  unfold Fifth at h
  simp only [gauss, gaussInverse, dimension, twist, parameter] at *
  grind

/-- The Verlinde sum. The factor `parameter z` is the inverse of the link
number of τ with the unit. -/
theorem verlinde (h : Fifth z) (a b c : Charge) :
    link z a one * link z b one * link z c one +
      link z a tau * link z b tau * link z c tau * parameter z =
    if c ∈ fuse a b then total z else 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := link_values h
  have r := h.root
  cases a <;> cases b <;> cases c <;>
    simp [h1, h2, h3, h4, total, dimension, fuse] <;> grind

theorem unit_link (h : Fifth z) : link z one tau * parameter z = 1 := by
  rw [(link_values h).2.1]
  have r := h.root
  simp only [dimension]
  grind

/-- The square of the total dimension is five times a unit. -/
theorem total_square (h : Fifth z) :
    total z * total z = 5 * (dimension z tau * dimension z tau) := by
  have r := h.root
  simp only [total, dimension]
  grind

/-- The braiding is nondegenerate exactly where five is invertible. -/
theorem nondegenerate_iff (h : Fifth z) :
    (∃ y, total z * y = 1) ↔ ∃ y : K, 5 * y = 1 := by
  have s := total_square h
  have r := h.root
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨dimension z tau * dimension z tau * (y * y), by grind⟩
  · rintro ⟨y,hy⟩
    refine ⟨total z * (y * (parameter z * parameter z)), ?_⟩
    have : dimension z tau * parameter z = 1 := by simp only [dimension]; grind
    grind

end Canon.Fibonacci

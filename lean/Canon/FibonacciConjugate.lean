import Canon.Fibonacci

/-!
Consequences of the classification. Galois conjugation exchanges the two
normal forms and is a gauge change only where five vanishes. The parameter
is rigid when five is cancellable. Fusion trees are counted by Fibonacci
numbers, so no list of natural dimensions exists.
-/

namespace Canon.Fibonacci
open Lean.Grind Charge
variable {K : Type} [CommRing K]

/-! ### Galois conjugation -/

/-- The other root. In Q(√5) the substitution √5 ↦ -√5 sends a to this value. -/
def conjugate (a : K) : K := -1 - a

theorem conjugate_root {a : K} (h : a * a + a = 1) :
    conjugate a * conjugate a + conjugate a = 1 := by
  unfold conjugate; grind

theorem discriminant {a : K} (h : a * a + a = 1) : (2 * a + 1) * (2 * a + 1) = 5 := by grind

/-- Without zero divisors there are no other roots. -/
theorem roots (domain : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0) {a b : K}
    (ha : a * a + a = 1) (hb : b * b + b = 1) : b = a ∨ b = conjugate a := by
  have : (b - a) * (b - conjugate a) = 0 := by unfold conjugate; grind
  rcases domain _ _ this with h | h
  · left; grind
  · right; grind

/-- Conjugate tables are gauge equivalent only at a double root. -/
theorem conjugate_equivalent (a : K) :
    Equivalent (table a) (table (conjugate a)) ↔ 2 * a + 1 = 0 := by
  rw [separated]
  unfold conjugate
  constructor <;> intro h <;> grind

theorem conjugate_inequivalent {a : K} (h : a * a + a = 1) (five : (5 : K) ≠ 0) :
    ¬Equivalent (table a) (table (conjugate a)) := by
  rw [conjugate_equivalent]
  intro zero
  have := discriminant h
  rw [zero] at this
  apply five
  grind

/-- A homomorphism of coefficient rings, given by the laws used here. -/
structure Hom (K L : Type) [CommRing K] [CommRing L] where
  map : K → L
  one : map 1 = 1
  add : ∀ x y, map (x + y) = map x + map y
  mul : ∀ x y, map (x * y) = map x * map y

namespace Hom
variable {L : Type} [CommRing L] (s : Hom K L)

theorem zero : s.map 0 = 0 := by
  have h := s.add 0 0
  have e : (0 : K) + 0 = 0 := by grind
  rw [e] at h
  grind

theorem neg (x : K) : s.map (-x) = -s.map x := by
  have h := s.add x (-x)
  have e : x + -x = 0 := by grind
  rw [e, s.zero] at h
  grind

def apply (F : Table K) : Table L := fun a b c d e f => s.map (F a b c d e f)

theorem table (a : K) : s.apply (table a) = Fibonacci.table (s.map a) := by
  funext a b c d e f
  simp only [apply]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [Fibonacci.table, s.one, s.neg]

/-- Change of coefficients maps gauge orbits into gauge orbits. -/
theorem equivalent {F G : Table K} (h : Equivalent F G) : Equivalent (s.apply F) (s.apply G) := by
  obtain ⟨g,h⟩ := h
  refine ⟨⟨fun a b c => s.map (g.v a b c), fun a b c => s.map (g.w a b c), ?_⟩, ?_⟩
  · intro a b c
    rw [← s.mul, g.inv, s.one]
  · intro a b c d e f m
    simp only [apply, ← h a b c d e f m, transform, s.mul]

theorem invariant (F : Table K) : invariant (s.apply F) = s.map (invariant F) := by
  simp only [Fibonacci.invariant, apply, s.mul]

end Hom

/-- An automorphism moving a to its conjugate sends the whole gauge class of
`table a` to the class of the conjugate table. -/
theorem conjugate_class (s : Hom K K) {a : K} (move : s.map a = conjugate a) {F : Table K}
    (h : Equivalent F (table a)) : Equivalent (s.apply F) (table (conjugate a)) := by
  have := s.equivalent h
  rwa [s.table, move] at this

/-! ### Rigidity away from five -/

/-- A square-zero change of the parameter is trivial if five is cancellable. -/
theorem rigid (five : ∀ x : K, 5 * x = 0 → x = 0) {a e : K} (ha : a * a + a = 1)
    (hb : (a + e) * (a + e) + (a + e) = 1) (small : e * e = 0) : e = 0 := by
  apply five
  have h : (2 * a + 1) * e = 0 := by grind
  have := discriminant ha
  grind

/-- At a double root every square-zero parameter gives an inequivalent table. -/
theorem deforms {a e : K} (ha : a * a + a = 1) (double : 2 * a + 1 = 0) (small : e * e = 0) :
    Pentagon (table (a + e)) ∧ (Equivalent (table a) (table (a + e)) ↔ e = 0) := by
  refine ⟨sufficient _ (by grind), ?_⟩
  rw [separated]
  constructor <;> intro h <;> grind

/-! ### Dimensions and fusion paths -/

/-- A fibre functor would give τ a natural dimension with d² = 1 + d. -/
theorem no_dimension (d : Nat) : d * d ≠ 1 + d := by
  intro h
  by_cases small : d ≤ 1
  · have := Nat.mul_le_mul small (Nat.le_refl d)
    omega
  · have := Nat.mul_le_mul (show 2 ≤ d by omega) (Nat.le_refl d)
    omega

theorem no_character (d : Charge → Nat) : ¬FusionSpace.Character fuse d := by
  intro h
  have unit := h.mul one one
  have square := h.mul tau tau
  have pos := h.pos one
  simp [fuse] at unit square
  have : d one = 1 := by
    apply Nat.eq_of_mul_eq_mul_right pos
    omega
  exact no_dimension (d tau) (by omega)

def fibonacci : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fibonacci n + fibonacci (n+1)

/-- Trees with n leaves τ are literal channel lists, counted by Fibonacci numbers. -/
theorem paths_fibonacci (n : Nat) :
    (FusionSpace.paths all fuse one tau (n+1) one).length = fibonacci n ∧
    (FusionSpace.paths all fuse one tau (n+1) tau).length = fibonacci (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [FusionSpace.paths, FusionSpace.paths]
    simp [all, fuse, fibonacci] at ih ⊢
    omega

/-- The repeated-squaring algorithm returns the same two numbers. -/
theorem powers_fibonacci (n : Nat) :
    FusionSpace.power (FusionSpace.transfer all) (FusionSpace.sq all)
      (fun i => if i = one then 1 else 0) (FusionSpace.matrix fuse tau) (n+1) =
    fun j => match j with
      | one => fibonacci n
      | tau => fibonacci (n+1) := by
  rw [FusionSpace.count_exact]
  funext j
  cases j
  · exact (paths_fibonacci n).1
  · exact (paths_fibonacci n).2

end Canon.Fibonacci

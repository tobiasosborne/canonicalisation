import Canon.FibonacciPaths

/-!
The braid group on any number of Fibonacci strands. Crossing two strands changes
one interior label of a fusion path by F · R · F⁻¹. The crossings satisfy the
braid relations and the skein relation. The weighted trace satisfies the Markov
identities, so its framing-corrected value is constant on Markov classes.
-/

namespace Canon.Fibonacci
open Lean.Grind Charge
variable {K : Type} [CommRing K]

/-! ### The braid relations -/

section
variable {z : K}

/-- The crossing of the last two of n + 2 strands. -/
def cross (z : K) (n : Nat) : Matrix K (n+2) := act n (entry (parameter z) (braid z))

/-- The inverse crossing. Its symbols are those of z⁴ = z⁻¹. -/
def uncross (z : K) (n : Nat) : Matrix K (n+2) :=
  act n (entry (parameter z) (braid (z*z*z*z)))

theorem cross_supported (n : Nat) : Supported (cross z n) := (entry_local _ _).supported n
theorem uncross_supported (n : Nat) : Supported (uncross z n) := (entry_local _ _).supported n

theorem crossing_inverse (h : Fifth z) (x y y' w : Charge) :
    entry (parameter z) (braid z) x y one w *
          entry (parameter z) (braid (z*z*z*z)) x one y' w +
        entry (parameter z) (braid z) x y tau w *
          entry (parameter z) (braid (z*z*z*z)) x tau y' w = between x y y' w := by
  have p := h.power
  have r := h.root
  unfold Fifth at h
  cases x <;> cases y <;> cases y' <;> cases w <;>
    simp [entry, between, fuse, table, braid] <;> grind

theorem cross_uncross (h : Fifth z) (n : Nat) : mul (cross z n) (uncross z n) = unit (n+2) := by
  rw [cross, uncross, act_mul, unit_act]
  exact congrArg _ (funext fun x => funext fun y => funext fun y' => funext fun w =>
    crossing_inverse h x y y' w)

theorem uncross_cross (h : Fifth z) (n : Nat) : mul (uncross z n) (cross z n) = unit (n+2) := by
  have k := cross_uncross h.mirror n
  have e : z*z*z*z*(z*z*z*z)*(z*z*z*z)*(z*z*z*z) = z := by have := h.power; grind
  simp only [cross, uncross, parameter_mirror h, e] at k ⊢
  exact k

/-- σ - z³ σ⁻¹ = (z² - z) id. -/
theorem skein (h : Fifth z) (n : Nat) (p q : Path (n+2)) :
    cross z n p q - z*z*z * uncross z n p q = (z*z - z) * unit (n+2) p q := by
  rw [unit_act]
  simp only [cross, uncross, act]
  split
  · have k := h.power
    have r := h.root
    unfold Fifth at h
    generalize last p.1.1 = x
    generalize p.1.2 = y
    generalize q.1.2 = y'
    generalize p.2 = w
    cases x <;> cases y <;> cases y' <;> cases w <;>
      simp [entry, between, fuse, table, braid] <;> grind
  · grind

/-- The entries of a crossing as polynomials in z. -/
def value (z : K) : Charge → Charge → Charge → Charge → K
  | one, tau, tau, one => z*z
  | one, tau, tau, tau => -z
  | tau, tau, tau, one => -z
  | tau, one, one, tau => -(z*z*z + z + 1)
  | tau, one, tau, tau => z*z*z + z*z + z + 1
  | tau, tau, one, tau => -(z*z*z + 1)
  | tau, tau, tau, tau => z*z*z + z*z + 1
  | _, _, _, _ => 0

theorem entry_value (h : Fifth z) : entry (parameter z) (braid z) = value z := by
  have k := h.power
  have r := h.root
  unfold Fifth at h
  have e : parameter z = z + z*z*z*z := rfl
  generalize parameter z = a at *
  funext x y y' w
  cases x <;> cases y <;> cases y' <;> cases w <;>
    simp [entry, value, fuse, table, braid] <;> grind

/-- The braid relation for adjacent crossings, for any number of strands. -/
theorem yang_baxter (h : Fifth z) (n : Nat) :
    mul (mul (widen (cross z n)) (cross z (n+1))) (widen (cross z n)) =
      mul (mul (cross z (n+1)) (widen (cross z n))) (cross z (n+1)) := by
  rw [cross, cross, act_succ, widen_act, actTwo_mul, actTwo_mul, actTwo_mul, actTwo_mul,
    entry_value h]
  unfold Fifth at h
  refine congrArg _ (funext fun x => funext fun u => funext fun v => funext fun w => ?_)
  obtain ⟨u1,u2⟩ := u
  obtain ⟨v1,v2⟩ := v
  cases x <;> cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> cases w <;>
    simp [value, fuse] <;> grind

end

end Canon.Fibonacci

import Std

/-! Local algebra of the independent modular check. The grid and its
orthogonality checks are inputs. Work over an arbitrary commutative
ring so the statements also cover the modular operations. -/
set_option autoImplicit false
namespace Adjacent.Replay
variable {K : Type} [Lean.Grind.CommRing K]

/-- At fixed denominator degree k the pivot vanishes for i=k-1.
The analytic value there uses the integral of y^(k-1)/(1-y). -/
theorem fixed_denominator (x i k edge m prev r : K)
    (ibp : i*prev+(i+1-k)*x*m = edge)
    (pivot : ((i+1-k)*x)*r = 1) :
    m = (edge-i*prev)*r := by
  have := congrArg (fun z => z*r) ibp
  have := congrArg (fun z => m*z) pivot
  grind

/-- Solve for the coefficients of the polynomial in the logarithm. -/
theorem interpolate_log (a b c half : K) (unit : 2*half = 1) :
    let up := a+b+c
    let down := a-b+c
    (up-down)*half = b ∧ (up+down)*half-a = c := by
  have := congrArg (fun z => z*b) unit
  have := congrArg (fun z => z*(a+c)) unit
  dsimp
  grind

def evaluate {I : Type} (basis : Int → I → K) : List (Int × K) → I → K
  | [],_ => 0
  | (i,c)::ps,w => c*basis i w + evaluate basis ps w

def coeff (m : Int) : List (Int × K) → K
  | [] => 0
  | (i,c)::ps => (if i = m then c else 0) + coeff m ps

/-- A linear projection (weighted sum over grid points) that singles
out the basis vector w^m recovers its coefficient on the whole support.
Repeated exponents and arbitrary summation order are allowed. -/
theorem grid_exact {I : Type} (basis : Int → I → K) (m : Int)
    (project : (I → K) → K)
    (zero : project (fun _ => 0) = 0)
    (linear : ∀ (c : K) f g, project (fun w => c*f w + g w) = c*project f + project g)
    (ps : List (Int × K))
    (orthogonal : ∀ i c, (i,c) ∈ ps → project (basis i) = if i = m then 1 else 0) :
    project (evaluate basis ps) = coeff m ps := by
  induction ps with
  | nil => exact zero
  | cons pair ps ih =>
    obtain ⟨i,c⟩ := pair
    have e : evaluate basis ((i,c)::ps) =
        fun w => c*basis i w + evaluate basis ps w := by funext w; rfl
    rw [e,linear,orthogonal i c (by simp),ih (fun j u h => orthogonal j u (by simp [h])),coeff]
    split <;> grind

/-- Either direction of J_p(m) - J_p(m+1) = J_(p-1)(m). -/
theorem cutoff_shift (v w z : K) :
    v-w=z ↔ (w=v-z ∧ v=w+z) := by grind

/-- The extra constant at the lower cutoff is retained, including the
m < -1 case. The integral of the geometric sum is already signed. -/
theorem cutoff_ibp (n r v base edge j accum : K)
    (step : n*v = base-edge+j*accum) (unit : n*r = 1) :
    v = (base-edge+j*accum)*r := by
  rw [←step]
  have := congrArg (fun z => z*v) unit
  grind

/-- Coefficients through s² in (s-r)(a+b s+c s²) times the inverse
of r+1-m. Extracting a second derivative then doubles the last slot. -/
theorem endpoint_step (r t u a b c : K) (unit : t*u = 1) :
    t*(-r*a*u) = -r*a ∧ t*((a-r*b)*u) = a-r*b ∧
    t*(2*(b-r*c)*u) = 2*b-2*r*c := by
  have := congrArg (fun z => z*(-r*a)) unit
  have := congrArg (fun z => z*(a-r*b)) unit
  have := congrArg (fun z => z*(2*(b-r*c))) unit
  grind

end Adjacent.Replay

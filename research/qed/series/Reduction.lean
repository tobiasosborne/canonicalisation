import Std

/-! Algebraic consequences of the vacuum IBP hypotheses. No analytic
    integration or assertion of the validity of dimensional regularisation. -/
set_option autoImplicit false
namespace Vacuum

/-- Sufficient local criterion for an exact, terminating reduction.
    The integral functional is external. Branches may have signed weights. -/
structure Rules (I : Type) where
  rank : I → Nat
  children : I → List (Rat × I)
  terminal : I → Rat
  descends : ∀ i w j, (w,j) ∈ children i → rank j < rank i

def combine {I : Type} (f : I → Rat) : List (Rat × I) → Rat
  | [] => 0
  | (a,i)::xs => a*f i + combine f xs

theorem combine_congr {I : Type} {f g : I → Rat} (xs : List (Rat × I))
    (h : ∀ a i, (a,i) ∈ xs → f i = g i) : combine f xs = combine g xs := by
  induction xs with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨a,i⟩ := pair
    rw [combine, combine, h a i (by simp), ih (fun b j hj => h b j (by simp [hj]))]

def reduce {I : Type} (r : Rules I) : Nat → I → Rat
  | 0, i => r.terminal i
  | k+1, i => r.terminal i + combine (reduce r k) (r.children i)

/-- Any supplied master data and IBP identities force all reachable values.
    In particular the result is independent of surplus recursion depth. -/
theorem reduction_exact {I : Type} (r : Rules I) (integral : I → Rat)
    (ibp : ∀ i, integral i = r.terminal i + combine integral (r.children i))
    (k : Nat) (i : I) (enough : r.rank i < k) : reduce r k i = integral i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [reduce, combine_congr (g := integral)]
    · exact (ibp i).symm
    · intro w j mem
      have := r.descends i w j mem
      exact ih j (by omega)

theorem reduction_unique {I : Type} (r : Rules I) (x y : I → Rat)
    (hx : ∀ i, x i = r.terminal i + combine x (r.children i))
    (hy : ∀ i, y i = r.terminal i + combine y (r.children i)) : x = y := by
  funext i
  exact (reduction_exact r x hx (r.rank i + 1) i (by omega)).symm.trans
    (reduction_exact r y hy (r.rank i + 1) i (by omega))

/-- Solve the equal-mass two-line IBP system. The t+4 term is essential.
    The two inhomogeneous terms include index shifts on the opposite edge. -/
theorem bubble_step (a b h t I X Y U V : Rat)
    (hx : 2*a*X + (t+2)*b*Y = (2*a+b-2*h)*I + b*U)
    (hy : (t+2)*a*X + 2*b*Y = (a+2*b-2*h)*I + a*V) :
    a*t*(t+4)*X =
      t*((a+2*b-2*h)*I + a*V) + 2*(b-a)*I + 2*a*V - 2*b*U := by
  have eq := congrArg (fun z => (t+2)*z) hy
  grind

/-- Express M_j(e-1,f) using the adjacent two moments. The second hypothesis
    is the radial total derivative, with the factor B(0) kept explicit. -/
theorem radial_step (h e f j B X prev shifted low : Rat)
    (shift : shifted = prev - 4*X)
    (ibp : (h-e+1-f+j*(h-2))*shifted +
      (4*(h-e)-2*j)*X + 2*j*B*low = 0) :
    (4*(f-1)-j*(4*h-6))*X =
    (e-1+f+2*j-(j+1)*h)*prev - 2*j*B*low := by
  subst shifted
  grind

/-- Feynman-parameter IBP for adjacent dimensions, after multiplying
    through by the gamma prefactors. -/
theorem dimension_step (h t T B C : Rat)
    (boundary : T = (2*h-1)*C + 2*(1+t/4)*B) :
    (2*h-1)*C = T - (t+4)*B/2 := by grind

/-- Square the shift and retain the scaleless term explicitly. -/
theorem dimension_square (h t T B C : Rat)
    (boundary : T = (2*h-1)*C + 2*(1+t/4)*B) :
    4*(2*h-1)*(2*h-1)*t*C*C =
    (t*t*t+8*t*t+16*t)*B*B - 4*T*(t*t+4*t)*B + 4*t*T*T := by
  subst T
  grind

/-- Numerator transfer for the two branches of a massless triangle.
    A triangle with a zero line is passed to the boundary rules. -/
theorem triangle_descends (a b c d f : Nat)
    (ha : 0 < a) (hd : 0 < d) (hf : 0 < f) :
    (a-1)+d+f < a+d+f ∧ a+(d-1)+f < a+d+f ∧ a+d+(f-1) < a+d+f ∧
    (a-1)+(b+1)+c+d+f = a+b+c+d+f := by omega

theorem adjacent_descends (b e : Nat) (hb : 0 < b) (he : 0 < e) :
    b+(e-1) < b+e ∧ (b-1)+e < b+e := by omega

theorem bubble_descends (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    a+b < (a+1)+b ∧ (a+1)+(b-1) < (a+1)+b ∧ (a-1)+(b+1) < (a+1)+b := by omega

/-- Solve one mixed dimension shift directly from the radial IBP and
    the one-bubble parameter boundary term. -/
theorem mixed_shift (h l m e t b c I prev J K higher : Rat)
    (radial : (h-e+l+m-3)*prev + (4*(h-e)-4)*I + 2*b*J + 2*c*K = 0)
    (shift : (2*l-1)*higher = t*J - (prev+4*I)/2) :
    2*(l+m-2)*I = ((h-e+l+m-3)*t+b)*J + c*K -
      (h-e+l+m-3)*(2*l-1)*higher := by
  have eq := congrArg (fun z => (h-e+l+m-3)*z) shift
  grind

/-- Feynman reflection, including the k=0 and k=1 seeds. -/
def reflected (v : Rat) : Nat → Rat
  | 0 => 2
  | 1 => 1
  | k+2 => reflected v (k+1) - v*reflected v k

theorem reflected_exact (x : Rat) (k : Nat) :
    reflected (x*(1-x)) k = x^k + (1-x)^k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [reflected, Rat.pow_zero] <;> grind
    | 1 => simp [reflected, Rat.pow_one] <;> grind
    | n+2 =>
      rw [reflected, ih (n+1) (by omega), ih n (by omega)]
      simp only [Rat.pow_succ]
      grind

/-- The order-independent master projection uses only 1, G and B.
    The analytic hypotheses are the indicated truncated product rules. -/
theorem master_projection (constant gammaLead bubbleLead zeta finiteG finiteB : Rat)
    (g : finiteG = 8*zeta*gammaLead) (b : finiteB = 7*zeta*bubbleLead) :
    constant + finiteG + finiteB = constant + (8*gammaLead+7*bubbleLead)*zeta := by
  grind

end Vacuum

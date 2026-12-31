import Std

/-! ABAB, fixed ratio of two short arcs. The two polynomial identities
hold for arbitrary Mellin index l after the factors listed in arcs.md
have been cleared. The l=0 residue is separate. -/
set_option autoImplicit false
namespace Corner

theorem numerator (X Y x y b M G : Rat) :
    let A := X-b
    let C := Y-b
    let P := X*(Y-y)+(x-b)*b
    let Q := Y*(X-x)+(y-b)*b
    let R := (x-b)*(y-b)-(X-x)*(Y-y)
    M*(C*P+A*Q)-G*b*R =
      M*(X*X*Y+X*Y*Y-X*Y*x-X*Y*y-X*b*b-Y*b*b)
      +(G-2*M)*(X*Y*b-X*b*y-Y*b*x-b*b*b)+(G-M)*b*b*(x+y) := by
  dsimp
  grind

set_option maxHeartbeats 1500000 in
theorem first (l e : Rat) :
    let L := l-e
    let a := 2*l-1
    let b := 2*l+1
    let d := 4-2*e
    let m := d-2
    let f := d*d-6*d+4
    let unit := 2*e-1
    unit*(-2*d*m*m*(l*b+L*a)*(L+1)+d*(2*m*m-f)*L*a*b) =
      -2*(2-e)*(8*e*(e-1)^2*(L+1)*a*b+8*unit*(e-1)^2*L*(L+1)*a
        -8*(e-1)^2*L*(L+1)*b -4*unit*(e*e-3*e+3)*L*a*b) := by
  dsimp
  grind

set_option maxHeartbeats 4000000 in
theorem second (l e : Rat) :
    let L := l-e
    let a := 2*l-1
    let b := 2*l+1
    let d := 4-2*e
    let m := d-2
    let M := m*m*m
    let G := m*(d*d-10*d+8)
    let unit := 2*e-1
    let N := 2*M*((3-e)*(l*b+L*a)*(L+1)*(L+2)
                    -l*(L+2)^2*L*b-(L+3)*(L+1)^2*L*a)
      +(G-2*M)*(1-l-L)*L*(L+2)*a*b
      +2*(G-M)*l*L*((l-1)*(L+2)*b+(L+1)^2*a)
    unit*N =
      -2*(1-e)*(3-e)*(-8*e*(e-1)^2*(L+1)*(L+2)*a*b
        +4*(3*e-2)*unit*L*(L+1)*(L+2)*a
        +4*(e*e-3*e+4)*unit*L*(L+2)*a*b
        -8*unit*L*(L+1)*a*b-4*(3*e-2)*L*(L+1)*(L+2)*b) := by
  dsimp
  grind

/-- The l=0 row of the dimensionally regulated corner. The two
terms give 8(e-1) and 8(e-1)^2/(e-2)^2 respectively. -/
theorem leading (e : Rat) :
    8*(e-1)*(e-2)^2+8*(e-1)^2 =
    (-6+6*e-e^2/2)*(e-2)^2+e^3*(e/2) := by grind

/-- Cleared derivative kernel. x=1/l, a=1/(2l-1), b=1/(2l+1),
c=1/(l+1), d=1/(l+2). The harmonic from (1-e)_l/l! is external. -/
theorem slope (x a b c d : Rat) :
    let s₁ := 8*b-8*a+12*c*c+8*x
    let s₂ := -4*b+4*a+2*d+4*d*d+2*c-8*c*c-4*x
    s₁+s₂ = 4*b-4*a+2*d+4*d*d+2*c+4*c*c+4*x := by
  dsimp
  grind

/-- Telescoping bases, cleared of l and all simple denominators. -/
theorem sums (l : Rat) :
    let a := 2*l-1
    let b := 2*l+1
    let c := l+1
    let d := l+2
    (-8)*(a+b)*c+12*a*b = 16*l*(a-b)*c+12*a*b ∧
    4*(a+b)*c*d+4*a*b*c-8*a*b*d =
      8*l*(b-a)*c*d+4*a*b*c-8*a*b*d ∧
    4*(a-b)*l*c*c*d*d+2*a*b*l*c*c*d+4*a*b*l*c*c+
      2*a*b*l*c*d*d+4*a*b*l*d*d+4*a*b*c*c*d*d =
      -8*(a+b)*l*l*c*c*d*d-2*a*b*l*l*c*c*d-2*a*b*l*l*c*c
      -6*a*b*l*l*c*d*d-4*a*b*l*l*d*d+16*a*b*l*c*c*d*d+4*a*b*c*c*d*d := by
  dsimp
  grind

theorem harmonicDifference (z logTwo : Rat) :
    let E := -8*(2*logTwo-1)+2*(3/2)+6-2*(z-5/4)-4*(z-1)+4*z
    let HD := -16*logTwo+2*(z+1)+4*z
    E-HD = 43/2-8*z := by
  dsimp
  grind

/-- Logarithmic edge term. reg1 includes the differentiated regular
beta moments. The two endpoint zeta(2) terms cancel locally. -/
theorem triangle (a reg reg1 H S z : Rat) :
    reg1-2*z*a-H*reg+2*a*(S/2+z) = a*S+reg1-H*reg := by grind

theorem projectivePoles (M H h reg : Rat) :
    -12*M+6*M = -6*M ∧
    16*M*H-4*M*h-reg+M*(-1-16*H+4*h) = -M-reg := by grind

/-- Common unresolved angular moment C cancels between prescriptions. -/
theorem conversion (H h S s z C : Rat) :
    let gamma := fun u : Rat => 2*u+4*z
    let beta := fun u : Rat => 2*u+3*z
    let dim := (-1/2+43/2-8*z-C-6*z)+1-7*H+3*S
    let arc := -8*gamma S+8*H+2*gamma s-6*h-C
                -2*(-8*beta S+2*beta s)
    dim-arc = 22-26*z-13*S+4*s-15*H+6*h := by
  dsimp
  grind

theorem harmonicStep (H H₂ x : Rat) :
    (H+x)^2-(H₂+x*x) = H*H-H₂+2*H*x := by grind

end Corner

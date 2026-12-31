import Std

/-! Conditional algebra for the crossed moment stream. Integration, continuation,
    the boundary data and the correspondence with C++ remain hypotheses. -/
set_option autoImplicit false
namespace ScalarMoments

/-- After multiplying by ε³, keep the constant through cubic coefficients. -/
structure Jet where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  deriving DecidableEq

def plus (x y : Jet) : Jet :=
  ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d⟩

def lin (p q : Rat) (x : Jet) : Jet :=
  ⟨p*x.a, p*x.b+q*x.a, p*x.c+q*x.b, p*x.d+q*x.c⟩

def solve (p q : Rat) (x : Jet) : Jet :=
  let a := x.a/p
  let b := (x.b-q*a)/p
  let c := (x.c-q*b)/p
  ⟨a,b,c,(x.d-q*c)/p⟩

theorem solve_exact (p q : Rat) (x : Jet) (valid : p ≠ 0) :
    solve p q (lin p q x) = x := by
  have div (a : Rat) : p*a/p = a := by rw [Rat.mul_comm, Rat.mul_div_cancel valid]
  simp only [solve,lin,div,Rat.add_sub_cancel]

theorem lin_exact (p q : Rat) (x : Jet) (valid : p ≠ 0) :
    lin p q (solve p q x) = x := by
  have div (a : Rat) : p*(a/p) = a := by rw [Rat.mul_comm, Rat.div_mul_cancel valid]
  simp only [solve,lin,div,Rat.sub_add_cancel]

/-- Checked integer division by a constant multiplier is sufficient after
    clearing a nonzero common scale. This also covers changing the scale. -/
theorem clear_scale (s p q : Rat) (x y : Jet)
    (eq : lin p q (lin s 0 x) = lin s 0 y) (nz : s ≠ 0) :
    lin p q x = y := by
  have commute : lin p q (lin s 0 x) = lin s 0 (lin p q x) := by
    simp only [lin,Jet.mk.injEq]
    grind
  rw [commute] at eq
  have := congrArg (solve s 0) eq
  rwa [solve_exact _ _ _ nz, solve_exact _ _ _ nz] at this

/-- A zero pivot loses the finite coefficient. -/
example : lin 0 (-2) ⟨0,0,0,0⟩ = lin 0 (-2) ⟨0,0,0,1⟩ := by simp [lin]

section Algebra
variable {K : Type} [Lean.Grind.CommRing K]

/-- Passing the radial variable between two Bessel factors. -/
theorem transfer (m r h z fm fm1 fm2 fr fr1 fr2 : K)
    (raiseM : fm = (m-h)*fm1+z*fm2)
    (raiseR : fr2 = (r+2-h)*fr1+z*fr) :
    fm*fr = (m-h)*fm1*fr + fm2*fr2 - (r+2-h)*fm2*fr1 := by
  subst fm fr2
  grind

/-- The extra equation obtained from the next layer without computing it. -/
def compat (M h a b c d : K) :=
  (3-2*h)*a + (4*h-3*M-2)*b + (2*M-2*h-3)*c + (M-2)*d

theorem left_null (M h a b c d A B C D : K)
    (r0 : (M+4-3*h)*a = A+3*B)
    (r1 : (M+4-3*h-(2-h))*b + (M+1-h)*a = A+B+2*C)
    (r2 : (M+4-3*h-2*(2-h))*c + 2*(M-h)*b = 2*B+C+D)
    (r3 : (M+4-3*h-3*(2-h))*d + 3*(M-1-h)*c = 3*C+D) :
    compat M h a b c d = 0 := by
  calc
    compat M h a b c d = (M+4-3*h)*a -
        ((M+4-3*h-(2-h))*b + (M+1-h)*a) -
        ((M+4-3*h-2*(2-h))*c + 2*(M-h)*b) +
        ((M+4-3*h-3*(2-h))*d + 3*(M-1-h)*c) := by
      clear r0 r1 r2 r3
      unfold compat
      grind
    _ = 0 := by rw [r0,r1,r2,r3]; grind

/-- Three current Euler equations plus next-layer compatibility uniquely
    determine the four anchors. x,0,y,z is the particular solution. -/
theorem massive_solve (M h a b c d x y z t inv half : K)
    (r0 : a+3*b = x) (r1 : a+b+2*c = x+2*y) (r2 : 2*b+c+d = y+z)
    (constraint : compat M h a b c d = 0)
    (step : (4*M+8-8*h)*t = compat M h x 0 y z)
    (unit : (4*M+8-8*h)*inv = 1) (two : 2*half = 1) :
    a = x-3*t ∧ b = t ∧ c = y+t ∧ d = z-3*t := by
  have ha : a = x-3*b := by grind
  have hc : c = y+b := by
    have eq : 2*(c-y-b) = 0 := by grind
    have := congrArg (fun w => half*w) eq
    have := congrArg (fun w => (c-y-b)*w) two
    grind
  have hd : d = z-3*b := by grind
  rw [ha,hc,hd] at constraint
  unfold compat at constraint step
  have eq : (4*M+8-8*h)*(b-t) = 0 := by grind
  have := congrArg (fun w => inv*w) eq
  have := congrArg (fun w => (b-t)*w) unit
  grind

/-- Subtract the fixed-momentum IBPs and use the result to isolate one
    raised line. Here m≥2. The m=1 difference vanishes by reflection. -/
theorem bubble_anchor (m h t B U X Y T : K)
    (one : 2*X+(t+2)*Y = (2*m+1-2*h)*B+(m-1)*U)
    (two : (t+2)*X+2*Y = (m+2-2*h)*B+T) :
    t*(X-Y) = T-(m-1)*(2*B-(B-U)) ∧
    4*X = (m+2-2*h)*B+T-t*X+2*(X-Y) := by grind

/-- Normalize a triangle IBP with a unit first electron and d>0.
    z stands for b! c! (d-1)! times the common inverse gamma factor. -/
theorem triangle_scale (p b c d z X B C A D : K)
    (ibp : p*X = (b+1)*(B-A)+(c+1)*(C-D)) :
    p*(z*d*X) = z*d*(b+1)*B + z*d*(c+1)*C -
      z*d*(b+1)*A - d*(z*(c+1)*D) := by
  have := congrArg (fun w => z*d*w) ibp
  grind

theorem adjacent_scale (p i j z A T B : K)
    (ibp : p*A = (i+1)*(T-B)) :
    p*(z*j*A) = z*j*(i+1)*T - j*(z*(i+1)*B) := by
  have := congrArg (fun w => z*j*w) ibp
  grind

/-- The routed Gaussian determinant gives the sixteen marked shifts in
    the independent dimensional check. -/
theorem determinant (a b c d u v : K) :
    (a+b+u)*(c+d+u)*(b+c+v)-2*u*b*c-(a+b+u)*c*c-
      (c+d+u)*b*b-(b+c+v)*u*u =
    (a+b+c+d)*u*v + (a+b)*(c+d)*v + (a+d)*(b+c)*u +
      a*b*c+a*b*d+a*c*d+b*c*d := by grind

/-- Eliminate a raised first electron by the total mass derivative.
    The two photon marks, if present, multiply the entire equation. -/
theorem remove_first (x a b c d M h weight : K)
    (euler : (M+4-3*h)*x = a+b+c+d) :
    weight*a = weight*(M+4-3*h)*x - weight*b - weight*c - weight*d := by
  have := congrArg (fun w => weight*w) euler
  grind

end Algebra

theorem massive_regular (M H : Nat) (large : 6 < M) (limit : H ≤ 4) :
    8*H < 4*M+8 := by omega

theorem adjacent_exception (H i k e f : Nat)
    (p : 2*H = 2*e+i+1) (q : 2*H = 2*f+k+1)
    (he : 0 < e) (hf : 0 < f) (limit : H ≤ 4) :
    i ≤ 5 ∧ k ≤ 5 ∧ i = 2*(H-e)-1 ∧ k = 2*(H-f)-1 := by omega

theorem crossed_exception (H b c d e f : Nat)
    (p : 2*H = 2*f+b+c+2) (q : 2*H = 2*e+d+c+2)
    (he : 0 < e) (hf : 0 < f) (limit : H ≤ 4) :
    b ≤ 4 ∧ c ≤ 4 ∧ d ≤ 4 ∧ c < 2*(H-e)-1 ∧ c < 2*(H-f)-1 ∧
    b = 2*(H-f)-2-c ∧ d = 2*(H-e)-2-c ∧ b+c+d+e+f ≤ 10 := by omega

/-- Count a gamma pole from its constant argument. All slopes here are
    nonzero. A denominator gamma with a pole contributes minus one. -/
def pole (n bound : Nat) : Int := if n ≤ bound then 1 else 0

theorem tad_sunset_order (H i j e : Nat) :
    1 + pole H e + pole (i+j+2+e) (2*H) + pole (i+1+e) H +
      pole (j+1+e) H - pole (i+j+2+2*e) (2*H) ≤ 3 := by
  unfold pole
  grind

theorem central_order (H i k u : Nat) :
    pole u H + pole (i+k+2+u) (3*H) + pole (i+1+u) (2*H) +
      pole (k+1+u) (2*H) - pole (i+k+2+2*u) (4*H) ≤ 3 := by
  unfold pole
  grind

/-- Promoting the next Bessel pair of indices uses one lower sum or a
    smaller total on the same layer. -/
theorem massive_indices (m n r : Nat) (hm : 2 ≤ m) :
    m-1+n+r+1 = m+n+r ∧ m-2+n+(r+1)+1 = m+n+r ∧
    m-2+n+(r+2) = m+n+r ∧ m-2+n < m+n := by omega

theorem anchor_indices (m r e : Nat) (hm : 0 < m) (he : 0 < e) :
    m-1+r+(e+1) = m+r+e ∧ m-1 < m ∧
    m-1+r+e+1 = m+r+e ∧ m+r+(e-1)+1 = m+r+e := by omega

theorem bubble_indices (m n r e : Nat) (hn : 0 < n) (he : 0 < e) :
    m+1+(n-1)+r+e = m+n+r+e ∧ n-1 < n ∧
    m+(n-1)+r+e+1 = m+n+r+e ∧ m+n+r+(e-1)+1 = m+n+r+e := by omega

theorem pinch_indices (i j k e f : Nat) (hj : 0 < j) (he : 0 < e) :
    i+1+j+k+(e-1)+f = i+j+k+e+f ∧ e-1+f < e+f ∧
    i+1+(j-1)+k+e+f = i+j+k+e+f ∧
    i+(j-1)+(k+1)+e+f = i+j+k+e+f ∧ j-1 < j ∧
    i+(j-1)+k+e+f+1 = i+j+k+e+f := by omega

/-- Multiplication by a regular linear pivot preserves the first four
    Laurent powers independently of the unknown tail. -/
theorem jet_tail (x : Jet) (p q z tail : Rat) :
    let y := lin p q x
    (p+z*q)*(x.a + z*x.b + z*z*x.c + z*z*z*x.d + z^4*tail) =
      y.a + z*y.b + z*z*y.c + z*z*z*y.d + z^4*(q*x.d+(p+z*q)*tail) := by
  dsimp [lin]
  grind

/-- Low layers may have a non-rational pole. In either projection take
    z to be the image of ζ(3). The unit integral fixes the banana slope. -/
theorem unit_projection (g3 g4 v0 slope finite z : Rat)
    (gamma3 : g3 = 8*z) (gamma4 : g4 = 0) (banana0 : v0 = 7*z)
    (unit : finite = (-1/3)*g4-g3+2*v0+(2/3)*slope)
    (input : finite = 6*z) : slope = 0 := by
  grind

/-- After multiplying by ε, retain both the pole and the finite
    ζ(3) multiplier under the checked Q and V valuation bounds. -/
theorem zeta_projection (q4 q3 qtail v1 v0 vtail e : Rat) :
    8*(q4+e*q3+e*e*qtail) + 7*(v1+e*v0+e*e*vtail) =
      8*q4+7*v1+e*(8*q3+7*v0)+e*e*(8*qtail+7*vtail) := by grind

/-- The nonzero electron slots in X(0,b,c,d;e,f). Photon power zero
    denotes a bubble boundary. Indices with a photon power ≥ H are
    outside the domain and may be extended by zero as terminal rows. -/
structure Index where
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat

def size (i : Index) := i.b+i.c+i.d+i.e+i.f

def rank (i : Index) := (i.e+i.f)*(size i+1) + i.b+i.d

def pivot (H : Nat) (i : Index) : Rat :=
  2*H - 2*(i.f : Rat) - i.b - i.c - 2

def orient (H : Nat) (i : Index) : Index :=
  if pivot H i = 0 then ⟨i.d,i.c,i.b,i.f,i.e⟩ else i

def left (i : Index) : Index := { i with b := i.b+1, f := i.f-1 }
def right (i : Index) : Index := { i with c := i.c+1, f := i.f-1 }
def lower (i : Index) : Index := { i with c := i.c+1, d := i.d-1 }

theorem orient_preserves (H : Nat) (i : Index) :
    size (orient H i) = size i ∧ rank (orient H i) = rank i := by
  unfold orient
  split
  · simp only [rank,size]
    rw [show i.d+i.c+i.b+i.f+i.e = i.b+i.c+i.d+i.e+i.f by omega,
      Nat.add_comm i.f i.e]
    omega
  · simp

theorem lower_photon (i j : Index)
    (same : size j = size i) (less : i.e+i.f = j.e+j.f+1) :
    rank j < rank i := by
  unfold rank
  rw [same,less,Nat.succ_mul]
  have bound : j.b+j.d ≤ size i := by unfold size at *; omega
  omega

theorem photon_children (i : Index) (hf : i.f ≠ 0) :
    rank (left i) < rank i ∧ rank (right i) < rank i := by
  constructor <;> apply lower_photon <;> simp only [size,left,right] <;> omega

theorem same_photon (i : Index) (hd : i.d ≠ 0) : rank (lower i) < rank i := by
  have same : size (lower i) = size i := by simp only [size,lower]; omega
  unfold rank
  rw [same]
  simp only [lower]
  omega

/-- At d=0 the d-pinch is an adjacent graph and carries unit weight. -/
def rhs (A : Nat → Nat → Nat → Nat → Nat → Jet) (f : Index → Jet) (i : Index) : Jet :=
  let a := A (i.b+1) i.c i.d i.e i.f
  let d := if i.d = 0 then A (i.c+1) i.b 0 i.e i.f else lin i.d 0 (f (lower i))
  plus (plus (f (left i)) (f (right i))) (lin (-1) 0 (plus a d))

abbrev Adjacent := Nat → Nat → Nat → Nat → Nat → Jet

theorem rhs_congr (A : Adjacent) (f g : Index → Jet) (i : Index)
    (hf : i.f ≠ 0) (smaller : ∀ j, rank j < rank i → f j = g j) :
    rhs A f i = rhs A g i := by
  obtain ⟨l,r⟩ := photon_children i hf
  unfold rhs
  rw [smaller _ l,smaller _ r]
  by_cases hd : i.d = 0
  · simp [hd]
  · simp [hd, smaller _ (same_photon i hd)]

/-- Fuel is only for the specification. The stream stores a layer once,
    in increasing e+f and then increasing b+d. -/
def reduce (H : Nat) (A : Adjacent) (boundary : Index → Jet) : Nat → Index → Jet
  | 0, i => boundary i
  | k+1, i =>
    let j := orient H i
    if j.e = 0 ∨ j.f = 0 ∨ pivot H j = 0 ∨ H ≤ j.e ∨ H ≤ j.f then boundary i
    else solve (pivot H j) (-2) (rhs A (reduce H A boundary k) j)

/-- Analytic input in the original, undivided form. -/
def Valid (H : Nat) (A : Adjacent) (boundary X : Index → Jet) : Prop :=
  ∀ i, let j := orient H i
       if j.e = 0 ∨ j.f = 0 ∨ pivot H j = 0 ∨ H ≤ j.e ∨ H ≤ j.f then boundary i = X i
       else lin (pivot H j) (-2) (X i) = rhs A X j

theorem reduce_exact (H : Nat) (A : Adjacent) (boundary X : Index → Jet)
    (ibp : Valid H A boundary X) (k : Nat) (i : Index) (fuel : rank i < k) :
    reduce H A boundary k i = X i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have localEq := ibp i
    rw [reduce]
    dsimp only at localEq ⊢
    split
    · next h => rwa [ite_eq_left h] at localEq
    · next h =>
      rw [ite_eq_right h] at localEq
      have hf : (orient H i).f ≠ 0 := fun p => h (.inr (.inl p))
      have hp : pivot H (orient H i) ≠ 0 := fun p => h (.inr (.inr (.inl p)))
      rw [rhs_congr A _ X _ hf, ← localEq, solve_exact _ _ _ hp]
      intro j hj
      rw [(orient_preserves H i).2] at hj
      exact ih j (by omega)

theorem reduce_unique (H : Nat) (A : Adjacent) (boundary X Y : Index → Jet)
    (hx : Valid H A boundary X) (hy : Valid H A boundary Y) : X = Y := by
  funext i
  exact (reduce_exact H A boundary X hx (rank i+1) i (by omega)).symm.trans
    (reduce_exact H A boundary Y hy (rank i+1) i (by omega))

/-- A channel of a meromorphic coefficient, before truncation. -/
abbrev Channel := Int → Rat
def AtLeast (m : Int) (x : Channel) : Prop := ∀ n, n < m → x n = 0

/-- A regular linear pivot cannot manufacture a pole. The existence of
    some finite lower bound on the solution is essential. -/
theorem regular_order (x : Channel) (p q : Rat) (m : Int)
    (tail : ∃ k, AtLeast k x) (unit : p ≠ 0)
    (eq : ∀ n, n < m → p*x n + q*x (n-1) = 0) : AtLeast m x := by
  obtain ⟨k, start⟩ := tail
  have grow (s : Nat) : ∀ n : Int, n < k+s → n < m → x n = 0 := by
    induction s with
    | zero =>
      intro n hn _
      exact start n (by omega)
    | succ s ih =>
      intro n hn low
      have step := eq n low
      rw [ih (n-1) (by omega) (by omega)] at step
      grind
  intro n hn
  exact grow (n+1-k).toNat n (by omega) hn

/-- Select the stronger bound off the small layers. For Q use (-3,1),
    for V use (0,1), and for P+Q use (-3,0). -/
def cutoff (H : Nat) (base loss : Int) (i : Index) :=
  if size i + 4 ≤ 3*H then base-loss else base

def channelRhs (X : Index → Channel) (A : Index → Channel)
    (i : Index) (n : Int) :=
  X (left i) n + X (right i) n - A i n -
    (if i.d = 0 then 0 else (i.d : Rat)*X (lower i) n)

/-- A is the complete sum of the adjacent contributions. The seed
    condition includes both the bubble boundaries and double resonance. -/
theorem crossed_order (H : Nat) (base loss : Int) (X A : Index → Channel)
    (tail : ∀ i, ∃ k, AtLeast k (X i))
    (adj : ∀ i, AtLeast (cutoff H base loss i) (A i))
    (ibp : ∀ i, let j := orient H i
      if j.e = 0 ∨ j.f = 0 ∨ pivot H j = 0 ∨ H ≤ j.e ∨ H ≤ j.f then AtLeast (cutoff H base loss i) (X i)
      else ∀ n, pivot H j * X i n + (-2) * X i (n-1) = channelRhs X A j n)
    (i : Index) : AtLeast (cutoff H base loss i) (X i) := by
  suffices ∀ k : Nat, ∀ r, rank r < k → AtLeast (cutoff H base loss r) (X r) from
    this (rank i+1) i (by omega)
  intro k
  induction k with
  | zero => intro r hr; omega
  | succ k ih =>
    intro r hr
    have eq := ibp r
    dsimp only at eq
    split at eq
    · exact eq
    · next nonterminal =>
      let j := orient H r
      have hf : j.f ≠ 0 := fun h => nonterminal (.inr (.inl h))
      have hp : pivot H j ≠ 0 := fun h => nonterminal (.inr (.inr (.inl h)))
      obtain ⟨hs,hk⟩ : size j = size r ∧ rank j = rank r := orient_preserves H r
      apply regular_order _ _ (-2) _ (tail r) hp
      intro n hn
      have low (u : Index) (sz : size u = size j) : n < cutoff H base loss u := by
        unfold cutoff
        rw [sz,hs]
        exact hn
      have child (u : Index) (less : rank u < rank j) (sz : size u = size j) :
          X u n = 0 := ih u (by omega) n (low u sz)
      obtain ⟨l,t⟩ := photon_children j hf
      rw [eq n]
      change channelRhs X A j n = 0
      unfold channelRhs
      rw [child _ l (by simp only [size,left]; omega),
          child _ t (by simp only [size,right]; omega), adj j n (low j rfl)]
      split
      · grind
      · next hd =>
        rw [child _ (same_photon j hd) (by simp only [size,lower]; omega)]
        grind

/-- Applying the zero of the inverse radial gamma restores the high
    layer bound. Any remaining regular unit preserves that support. -/
theorem inverse_scale_zero (H : Nat) (base : Int) (i : Index) (x : Channel)
    (support : AtLeast (cutoff H base 1 i) x) :
    AtLeast base (fun n => if size i + 4 ≤ 3*H then x (n-1) else x n) := by
  intro n hn
  unfold cutoff at support
  split
  · next h => rw [ite_eq_left h] at support; exact support _ (by omega)
  · next h => rw [ite_eq_right h] at support; exact support _ hn

end ScalarMoments

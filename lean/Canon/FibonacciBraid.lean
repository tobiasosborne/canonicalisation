import Canon.FibonacciClass

/-!
Braidings of the Fibonacci fusion rules over an arbitrary commutative ring.
Every consistent braiding is gauge equivalent to the one determined by a root
z of 1 + z + z² + z³ + z⁴. It has R^{ττ}_1 = z², R^{ττ}_τ = -z and a = z + z⁴.
-/

namespace Canon.Fibonacci
open Lean.Grind Charge
variable {K : Type} [CommRing K]

/-- `R a b c` exchanges the factors of the vertex a b → c. -/
abbrev Crossing (K : Type) := Charge → Charge → Charge → K

/-- Move c past a, then past b. -/
def steps (F : Table K) (R : Crossing K) (a b c d x y : Charge) : K :=
  R a c x * (F a c b d x y * R b c y)

/-- Move c past the product of a and b. -/
def together (F : Table K) (R : Crossing K) (a b c d x y : Charge) : K :=
  (fuse a b).foldr (fun f acc =>
    if d ∈ fuse f c then F c a b d x f * (R f c d * F a b c d f y) + acc else acc) 0

def Hexagon (F : Table K) (R : Crossing K) : Prop :=
  ∀ a b c d x y, x ∈ fuse a c → d ∈ fuse x b → y ∈ fuse b c → d ∈ fuse a y →
    steps F R a b c d x y = together F R a b c d x y

/-- Both hexagons. The second one uses R̄^{ab}_c = (R^{ba}_c)⁻¹. -/
structure Braided (F : Table K) (R S : Crossing K) : Prop where
  inverse : ∀ a b c, R a b c * S a b c = 1
  over : Hexagon F R
  under : Hexagon F (fun a b c => S b a c)

/-- The two hexagon families have thirty scalar equations. -/
def hexagonCells : List (Charge × Charge × Charge × Charge × Charge × Charge) :=
  all.flatMap fun a => all.flatMap fun b => all.flatMap fun c =>
  (fuse a c).flatMap fun x => (fuse b c).flatMap fun y =>
  ((fuse x b).filter fun d => decide (d ∈ fuse a y)).map fun d => (a,b,c,d,x,y)

theorem hexagon_count : 2 * hexagonCells.length = 30 ∧ hexagonCells.Nodup := by decide +kernel

theorem mem_hexagonCells (a b c d x y : Charge) : (a,b,c,d,x,y) ∈ hexagonCells ↔
    x ∈ fuse a c ∧ d ∈ fuse x b ∧ y ∈ fuse b c ∧ d ∈ fuse a y := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases y <;> decide

/-- The defining property of the fifth root. -/
def Fifth (z : K) : Prop := 1 + z + z*z + z*z*z + z*z*z*z = 0

def braid (z : K) : Crossing K
  | tau, tau, one => z*z
  | tau, tau, tau => -z
  | _, _, _ => 1

/-- The F-parameter z + z⁻¹ of a braided normal form. -/
def parameter (z : K) : K := z + z*z*z*z

theorem Fifth.power {z : K} (h : Fifth z) : z*z*z*z*z = 1 := by unfold Fifth at h; grind

theorem Fifth.mirror {z : K} (h : Fifth z) : Fifth (z*z*z*z) := by
  have := h.power
  unfold Fifth at *
  grind

theorem Fifth.square {z : K} (h : Fifth z) : Fifth (z*z) := by
  have := h.power
  unfold Fifth at *
  grind

theorem Fifth.root {z : K} (h : Fifth z) :
    parameter z * parameter z + parameter z = 1 := by
  have := h.power
  unfold Fifth parameter at *
  grind

theorem parameter_mirror {z : K} (h : Fifth z) : parameter (z*z*z*z) = parameter z := by
  have := h.power
  unfold parameter
  grind

/-- Squaring the root exchanges the two fusion classes. -/
theorem parameter_square {z : K} (h : Fifth z) :
    parameter (z*z) = -1 - parameter z := by
  have := h.power
  unfold Fifth parameter at *
  grind

theorem braid_hexagon {z : K} (h : Fifth z) : Hexagon (table (parameter z)) (braid z) := by
  have p := h.power
  have r := h.root
  unfold Fifth at h
  intro a b c d x y h1 h2 h3 h4
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;>
    first
      | exact absurd h1 (by decide)
      | exact absurd h3 (by decide)
      | (cases d <;>
          first
            | exact absurd h2 (by decide)
            | exact absurd h4 (by decide)
            | (simp [steps, together, table, braid, fuse, parameter] at * <;> grind))

/-- Every root gives both hexagons. The inverse crossing is the braid of z⁴. -/
theorem braided_sufficient {z : K} (h : Fifth z) :
    Braided (table (parameter z)) (braid z) (braid (z*z*z*z)) := by
  have p := h.power
  refine ⟨?_, braid_hexagon h, ?_⟩
  · intro a b c
    cases a <;> cases b <;> cases c <;> simp only [braid] <;> grind
  · have m := braid_hexagon h.mirror
    rw [parameter_mirror h] at m
    have swap : (fun a b c => braid (z*z*z*z) b a c) = braid (z*z*z*z) := by
      funext a b c
      cases a <;> cases b <;> rfl
    rw [swap]
    exact m

/-- The first hexagon and invertible unit crossings already determine R. -/
theorem braid_forced {a : K} (R : Crossing K)
    (units : ∀ p q r, r ∈ fuse p q → p = one ∨ q = one → ∃ y, R p q r * y = 1)
    (h : Hexagon (table a) R) (ha : a * a + a = 1) :
    Fifth (-R tau tau tau) ∧ a = parameter (-R tau tau tau) ∧
      ∀ p q r, r ∈ fuse p q → R p q r = braid (-R tau tau tau) p q r := by
  obtain ⟨u0,k0⟩ := units one one one (by decide) (by decide)
  obtain ⟨u1,k1⟩ := units one tau tau (by decide) (by decide)
  obtain ⟨u2,k2⟩ := units tau one tau (by decide) (by decide)
  have e0 := h one one one one one one (by decide) (by decide) (by decide) (by decide)
  have e1 := h one one tau tau tau tau (by decide) (by decide) (by decide) (by decide)
  have e2 := h one tau one tau one tau (by decide) (by decide) (by decide) (by decide)
  have e3 := h tau tau one tau tau tau (by decide) (by decide) (by decide) (by decide)
  have e4 := h tau tau tau one tau tau (by decide) (by decide) (by decide) (by decide)
  have e5 := h tau tau tau tau one one (by decide) (by decide) (by decide) (by decide)
  have e6 := h tau tau tau tau one tau (by decide) (by decide) (by decide) (by decide)
  have e7 := h tau tau tau tau tau tau (by decide) (by decide) (by decide) (by decide)
  simp [steps, together, table, fuse] at e0 e1 e2 e3 e4 e5 e6 e7
  have l : R one tau tau = 1 := by grind
  have m : R tau one tau = 1 := by grind
  have o : R one one one = 1 := by grind
  have r : R tau tau one = R tau tau tau * R tau tau tau := by grind
  have square : R tau tau one * R tau tau one = a + R tau tau tau := by
    have : a * (R tau tau one * R tau tau one - a - R tau tau tau) = 0 := by grind
    grind
  have quadratic : -(R tau tau tau * R tau tau tau) = 1 + a * R tau tau tau := by
    have : a * (R tau tau tau * R tau tau tau + 1 + a * R tau tau tau) = 0 := by grind
    grind
  have value : a = parameter (-R tau tau tau) := by unfold parameter; grind
  refine ⟨by unfold Fifth; grind, value, ?_⟩
  intro p q t mem
  cases p <;> cases q <;> cases t <;>
    first
      | exact absurd mem (by decide)
      | (simp only [braid]; grind)

/-! ### Gauges of braided systems -/

def turn (G : Gauge K) (R : Crossing K) : Crossing K := fun a b c =>
  G.v b a c * G.w a b c * R a b c

def SameCrossing (R T : Crossing K) : Prop := ∀ a b c, c ∈ fuse a b → R a b c = T a b c

/-- Hexagons read admissible entries only. -/
theorem Hexagon.same {F F' : Table K} {R R' : Crossing K} (hF : Same F F')
    (hR : SameCrossing R R') (h : Hexagon F R) : Hexagon F' R' := by
  have flip {p q r : Charge} (m : r ∈ fuse p q) : r ∈ fuse q p := by
    revert m; cases p <;> cases q <;> cases r <;> decide
  intro a b c d x y h1 h2 h3 h4
  have key := h a b c d x y h1 h2 h3 h4
  have hs : steps F R a b c d x y = steps F' R' a b c d x y := by
    unfold steps
    rw [hR _ _ _ h1, hR _ _ _ h3, hF _ _ _ _ _ _ ⟨h1,h2,flip h3,h4⟩]
  have ht : together F R a b c d x y = 1 * together F' R' a b c d x y := by
    apply sum_scale
    intro f mf md
    rw [hR _ _ _ md, hF _ _ _ _ _ _ ⟨flip h1,h2,mf,flip md⟩, hF _ _ _ _ _ _ ⟨mf,md,h3,h4⟩]
    grind
  rw [← hs, key, ht]
  grind

/-- A gauge multiplies both sides of a hexagon by the same scalar. -/
theorem gauge_hexagon (G : Gauge K) {F : Table K} {R : Crossing K} (h : Hexagon F R) :
    Hexagon (transform G F) (turn G R) := by
  intro a b c d x y h1 h2 h3 h4
  have key := h a b c d x y h1 h2 h3 h4
  let s := G.v c a x * G.v x b d * (G.w b c y * G.w a y d)
  have hs : steps (transform G F) (turn G R) a b c d x y = s * steps F R a b c d x y := by
    have g1 := G.inv a c x
    have g2 := G.inv c b y
    simp only [steps, transform, turn, s]
    grind
  have ht : together (transform G F) (turn G R) a b c d x y = s * together F R a b c d x y := by
    apply sum_scale
    intro f _ _
    have g1 := G.inv a b f
    have g2 := G.inv c f d
    have g3 := G.inv f c d
    simp only [transform, turn, s]
    generalize F c a b d x f = X
    generalize F a b c d f y = Y
    generalize R f c d = Z
    calc
      _ = s * (X * (Z * Y)) * (G.v a b f * G.w a b f) * (G.v c f d * G.w c f d) *
          (G.v f c d * G.w f c d) := by simp only [s]; grind
      _ = _ := by rw [g1, g2, g3]; simp only [s]; grind
  rw [hs, ht, key]

/-- A gauge must transport F and R together. -/
def BraidEquivalent (F : Table K) (R : Crossing K) (F' : Table K) (R' : Crossing K) : Prop :=
  ∃ G : Gauge K, Same (transform G F) F' ∧ SameCrossing (turn G R) R'

/-- R^{ττ}_τ does not depend on the gauge. -/
theorem BraidEquivalent.crossing {F F' : Table K} {R R' : Crossing K}
    (h : BraidEquivalent F R F' R') : R tau tau tau = R' tau tau tau := by
  obtain ⟨G,_,h⟩ := h
  have := h tau tau tau (by decide)
  have g := G.inv tau tau tau
  simp only [turn] at this
  grind

def CrossingsInvertible (R : Crossing K) : Prop :=
  ∀ p q r, r ∈ fuse p q → p = one ∨ q = one → ∃ y, R p q r * y = 1

/-- Complete classification of braidings up to vertex gauge. The pentagon, the
first hexagon and invertible unit symbols imply everything else. -/
theorem braided_classification (F : Table K) (R : Crossing K) (units : UnitsInvertible F)
    (crossings : CrossingsInvertible R) (pentagon : Pentagon F) (hexagon : Hexagon F R) :
    Fifth (-R tau tau tau) ∧
      BraidEquivalent F R (table (parameter (-R tau tau tau))) (braid (-R tau tau tau)) := by
  obtain ⟨⟨G,hG⟩,root⟩ := classification F units pentagon
  have same : (turn G R) tau tau tau = R tau tau tau := by
    have g := G.inv tau tau tau
    simp only [turn]
    grind
  have forced := braid_forced (turn G R) (by
    intro p q r m unit
    obtain ⟨y,hy⟩ := crossings p q r m unit
    refine ⟨G.w q p r * G.v p q r * y, ?_⟩
    have g1 := G.inv p q r
    have g2 := G.inv q p r
    simp only [turn]
    grind) ((gauge_hexagon G hexagon).same hG (fun _ _ _ _ => rfl)) root
  rw [same] at forced
  refine ⟨forced.1, G, ?_, forced.2.2⟩
  rw [← forced.2.1]
  exact hG

/-- Roots of 1 + z + z² + z³ + z⁴ are complete and independent invariants. -/
theorem braided_separated (z w : K) :
    BraidEquivalent (table (parameter z)) (braid z) (table (parameter w)) (braid w) ↔ z = w := by
  constructor
  · intro h
    have := h.crossing
    simp only [braid] at this
    grind
  · rintro rfl
    refine ⟨⟨fun _ _ _ => 1, fun _ _ _ => 1, by intros; grind⟩, ?_, ?_⟩
    · intro a b c d e f _
      simp only [transform]
      grind
    · intro a b c _
      simp only [turn]
      grind

/-- Without zero divisors one root determines all the others. -/
theorem four_roots (domain : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0) {z w : K}
    (hz : Fifth z) (hw : Fifth w) : w = z ∨ w = z*z ∨ w = z*z*z ∨ w = z*z*z*z := by
  have p := hz.power
  have outer : (w - z) * (w - z*z*z*z) = w*w - parameter z * w + 1 := by
    unfold parameter; grind
  have inner : (w - z*z) * (w - z*z*z) = w*w + (1 + parameter z) * w + 1 := by
    unfold Fifth parameter at *; grind
  have r := hz.root
  have : ((w - z) * (w - z*z*z*z)) * ((w - z*z) * (w - z*z*z)) = 0 := by
    rw [outer, inner]
    unfold Fifth at hw
    grind
  rcases domain _ _ this with h | h <;> rcases domain _ _ h with h | h <;> grind

/-- The four roots are different unless five vanishes. -/
theorem roots_distinct {z : K} (h : Fifth z) (five : (5 : K) ≠ 0) :
    [z, z*z, z*z*z, z*z*z*z].Nodup := by
  have p := h.power
  have one : z = 1 → False := by
    intro e
    apply five
    unfold Fifth at h
    rw [e] at h
    grind
  have e1 : z ≠ z*z := fun e => one (by grind)
  have e2 : z ≠ z*z*z := fun e => one (by grind)
  have e3 : z ≠ z*z*z*z := fun e => one (by grind)
  have e4 : z*z ≠ z*z*z := fun e => one (by grind)
  have e5 : z*z ≠ z*z*z*z := fun e => one (by grind)
  have e6 : z*z*z ≠ z*z*z*z := fun e => one (by grind)
  simp [e1, e2, e3, e4, e5, e6]

/-! ### Transparent braidings -/

def Symmetric (R : Crossing K) : Prop := ∀ a b c, c ∈ fuse a b → R a b c * R b a c = 1

theorem symmetric_iff {z : K} (h : Fifth z) : Symmetric (braid z) ↔ z = 1 := by
  have p := h.power
  constructor
  · intro s
    have := s tau tau tau (by decide)
    simp only [braid] at this
    grind
  · rintro rfl a b c _
    cases a <;> cases b <;> cases c <;> simp only [braid] <;> grind

/-- A symmetric Fibonacci braiding exists exactly in characteristic five. -/
theorem symmetric_five : (∃ z : K, Fifth z ∧ Symmetric (braid z)) ↔ (5 : K) = 0 := by
  constructor
  · rintro ⟨z,h,s⟩
    have := (symmetric_iff h).mp s
    subst this
    unfold Fifth at h
    grind
  · intro five
    have h : Fifth (1 : K) := by unfold Fifth; grind
    exact ⟨1, h, (symmetric_iff h).mpr rfl⟩

end Canon.Fibonacci

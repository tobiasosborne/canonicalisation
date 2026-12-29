import Canon.Turn

/-! Compile gauge shifts to integer rows. Coordinates containing an
identity have coefficient zero, so the solver never needs a phase there. -/

namespace Canon.Pointed.Bar

open Composition Lean.Grind Torus
variable {C R G X P : Type} [IntModule P]

/-- A complete enumeration of a coordinate type, without duplicates. -/
structure Enum (C : Type) where
  items : List C
  nd : items.Nodup
  full : ∀ c, c ∈ items

variable [DecidableEq C]

def single (j k : C) : Int := if j = k then 1 else 0

theorem dot_single (cs : Enum C) (x : C → P) (j : C) :
    dot cs.items (single j) x = x j := by
  have eq := witness_exact cs.items cs.nd cs.full [] j x
  exact eq

def face (allowed : C → Bool) (j : C) : C → Int :=
  if allowed j then single j else fun _ => 0

def pin (allowed : C → Bool) (x : C → P) (j : C) : P :=
  if allowed j then x j else 0

theorem dot_face (cs : Enum C) (allowed : C → Bool) (x : C → P) (j : C) :
    dot cs.items (face allowed j) x = pin allowed x j := by
  unfold face pin
  split
  · exact dot_single cs x j
  · exact dot_zero _ _

omit [DecidableEq C] in
theorem dot_diff (cs : Enum C) (u v : C → Int) (x : C → P) :
    dot cs.items (fun k => u k - v k) x = dot cs.items u x - dot cs.items v x := by
  simpa only [Int.one_mul, IntModule.one_zsmul] using dot_row cs.items u v 1 x

variable [DecidableEq G] [DecidableEq X] {K : Group G} (A : RightAction K X)

def allow₁ (B : Group G) (v : X × G) : Bool := decide (v.2 ≠ B.one)
def allow₂ (B : Group G) (v : X × G × G) : Bool := decide (v.2.1 ≠ B.one ∧ v.2.2 ≠ B.one)

def matrix₁ : Matrix (X × G × G) (X × G) :=
  fun (x,g,h) j =>
    face (allow₁ K) (A.act x g,h) j -
      (face (allow₁ K) (x,K.mul g h) j - face (allow₁ K) (x,g) j)

def matrix₂ : Matrix (X × G × G × G) (X × G × G) :=
  fun (x,g,h,k) j =>
    (face (allow₂ K) (A.act x g,h,k) j - face (allow₂ K) (x,K.mul g h,k) j) -
    (face (allow₂ K) (x,g,h) j - face (allow₂ K) (x,g,K.mul h k) j)

def lift₁ (B : Group G) (u : X × G → P) (x : X) (g : G) : P := pin (allow₁ B) u (x,g)
def lift₂ (B : Group G) (u : X × G × G → P) (x : X) (g h : G) : P := pin (allow₂ B) u (x,g,h)

theorem compile₁ (cs : Enum (X × G)) (u : X × G → P) (x : X) (g h : G) :
    Torus.apply cs.items (matrix₁ A) u (x,g,h) = d₁ A (lift₁ K u) x g h := by
  unfold Torus.apply matrix₁
  simp only [dot_diff, dot_face, d₁, lift₁]
  grind

theorem compile₂ (cs : Enum (X × G × G)) (u : X × G × G → P) (x : X) (g h k : G) :
    Torus.apply cs.items (matrix₂ A) u (x,g,h,k) = d₂ A (lift₂ K u) x g h k := by
  unfold Torus.apply matrix₂
  simp only [dot_diff, dot_face, d₂, lift₂]
  grind

/-- Generic existence and equivalence test for any finite presentation.
The normal forms are relative to the chosen enumeration. -/
def plan [DecidableEq R] (rs : Enum R) (cs : Enum C) (D : Matrix R C) : Echelon cs.items D :=
  echelon rs.items cs.items D rs.nd cs.nd rs.full cs.full

theorem classify (roots : Roots P) (rs : Enum (X × G × G)) (cs : Enum (X × G))
    (a b : X × G × G → P) :
    (plan rs cs (matrix₁ A)).normal roots a = (plan rs cs (matrix₁ A)).normal roots b ↔
      ∃ u, ∀ x g h, b (x,g,h) = a (x,g,h) + d₁ A (lift₁ K u) x g h := by
  rw [Echelon.classifies]
  apply exists_congr
  intro u
  constructor
  · intro h x g k
    have := congrFun h (x,g,k)
    rw [compile₁] at this
    grind
  · intro h
    funext ⟨x,g,k⟩
    rw [compile₁]
    have := h x g k
    grind

theorem realise (roots : Roots P) (rs : Enum (X × G × G × G)) (cs : Enum (X × G × G))
    (ω : G → G → G → P) :
    let b : X × G × G × G → P := fun (_,g,h,k) => -ω g h k
    let x := (plan rs cs (matrix₂ A)).solve roots b
    Coherent A ω (lift₂ K x) ↔ ∃ α, Coherent A ω (lift₂ K α) := by
  intro b x
  have eq (u : X × G × G → P) :
      Coherent A ω (lift₂ K u) ↔ Torus.apply cs.items (matrix₂ A) u = b := by
    constructor
    · intro h
      funext ⟨y,g,j,k⟩
      rw [compile₂]
      exact h y g j k
    · intro h y g j k
      rw [← compile₂ A cs, h]
  simp only [eq]
  exact ((plan rs cs (matrix₂ A)).complete roots b).symm

theorem classify₃ (roots : Roots P) (rs : Enum (X × G × G × G)) (cs : Enum (X × G × G))
    (a b : X × G × G × G → P) :
    (plan rs cs (matrix₂ A)).normal roots a = (plan rs cs (matrix₂ A)).normal roots b ↔
      ∃ u, ∀ x g h k, b (x,g,h,k) = a (x,g,h,k) + d₂ A (lift₂ K u) x g h k := by
  rw [Echelon.classifies]
  apply exists_congr
  intro u
  constructor
  · intro h x g k l
    have := congrFun h (x,g,k,l)
    rw [compile₂] at this
    grind
  · intro h
    funext ⟨x,g,k,l⟩
    rw [compile₂]
    have := h x g k l
    grind

/-- A projective sign on C₂ has an exact fourth-root trivialisation.
Evaluate the compiled row and the single-pivot back substitution. -/
def c₂Gauge : Unit × Bool → Turn :=
  let b : Unit × Bool × Bool → Turn := fun (_,a,c) => if a && c then Turn.minus else 0
  backsolve Turn.roots [((),false),((),true)] (matrix₁ (point two)) b
    [(((),true,true),((),true))]

theorem c₂Gauge_exact : c₂Gauge ((),true) = Turn.ofRat (1/4) ∧ c₂Gauge ((),false) = 0 ∧
    ∀ a b, d₁ (point two) (lift₁ two c₂Gauge) () a b =
      if a && b then Turn.minus else 0 := by decide +kernel

end Canon.Pointed.Bar

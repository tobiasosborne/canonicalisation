import Std

/-! Finite-difference Ward identities before projection, the on-shell
projection arithmetic and the all-order local insertion identity. -/
namespace Forests

section Ordered
variable {R : Type} [Lean.Grind.Ring R]

/-- G is the inverse-propagator difference, e.g. the contracted bare
vertex. Only the displayed sides of the propagator laws are needed. -/
theorem ward_line (P Q D E G : R) (pd : D*P = 1) (qe : Q*E = 1)
    (diff : E-D = G) : P-Q = Q*G*P := by
  calc
    _ = (Q*E)*P - Q*(D*P) := by rw [qe, pd]; grind
    _ = Q*G*P := by rw [← diff]; grind

/-- Strip off the two outer vertices. A,B are the middle vertices in
either ordering of the two photon pairs. Read shifted factors from the left. -/
def bare (A B P₁ P₂ P₃ : R) := P₁*A*P₂*B*P₃

def three (A B P₁ P₂ P₃ Q₁ Q₂ Q₃ G : R) :=
  Q₁*G*P₁*A*P₂*B*P₃ +
  Q₁*A*(Q₂*G*P₂)*B*P₃ +
  Q₁*A*Q₂*B*(Q₃*G*P₃)

theorem ward_three (A B P₁ P₂ P₃ Q₁ Q₂ Q₃ G : R)
    (one : P₁-Q₁ = Q₁*G*P₁) (two : P₂-Q₂ = Q₂*G*P₂)
    (three' : P₃-Q₃ = Q₃*G*P₃) :
    bare A B P₁ P₂ P₃ - bare A B Q₁ Q₂ Q₃ =
      three A B P₁ P₂ P₃ Q₁ Q₂ Q₃ G := by
  unfold bare three
  rw [← one, ← two, ← three']
  grind

/-- abba with a two-point child and abab with either vertex child. -/
def prepared (P L w : R) := P*L*P + w*P + P*w

/-- The first three terms are photon insertion before, into and after
the two-point counterterm. The last two come from the two vertex children. -/
def five (P Q L M w G : R) :=
  (Q*G*P)*L*P + Q*(w*G)*P + Q*M*(Q*G*P) +
  w*(Q*G*P) + (Q*G*P)*w

theorem ward_five (P Q L M w G : R)
    (prop : P-Q = Q*G*P) (ct : L-M = w*G) :
    prepared P L w - prepared Q M w = five P Q L M w G := by
  unfold prepared five
  rw [← prop, ← ct]
  grind

theorem ward_local (D E w δ G : R) (diff : E-D = G) :
    (δ-w*D) - (δ-w*E) = w*G := by
  rw [← diff]
  grind

/-- The inverse on the internal line cancels. No derivative acts on
the on-shell constants in this preparatory step. -/
theorem reduce_children (P D w δ : R) (inv : D*P = 1) :
    prepared P (δ-w*D) w = w*P + P*δ*P := by
  unfold prepared
  have h : P*(w*D)*P = P*w := by
    rw [← Lean.Grind.Semiring.mul_assoc, Lean.Grind.Semiring.mul_assoc (P*w), inv]
    grind
  calc
    _ = P*δ*P - P*(w*D)*P + w*P + P*w := by grind
    _ = _ := by rw [h]; grind

/-- All orders, conditional on the geometric sum and the two displayed
factorisations. May be used in a truncated power series ring. -/
theorem all_orders (S V W M propagator massPropagator : R)
    (ward : V = W) (field : S = -W + (1+W)*M)
    (dyson : propagator*(1-S) = 1)
    (mass : (1-M)*massPropagator = 1) :
    propagator*(1+V) = massPropagator := by
  have h : (1+V)*(1-M) = 1-S := by rw [ward, field]; grind
  calc
    _ = propagator*(1+V)*((1-M)*massPropagator) := by rw [mass]; grind
    _ = propagator*((1+V)*(1-M))*massPropagator := by grind
    _ = massPropagator := by rw [h, dyson]; grind

/-- A line in a (possibly truncated) series ring. The last two entries
are geometric sums of prepared self insertions and mass insertions. -/
structure Line (R : Type) where
  D : R
  P : R
  selfSeries : R
  massSeries : R

structure Valid (l : Line R) (W Δ : R) : Prop where
  left : l.D*l.P = 1
  right : l.P*l.D = 1
  dyson : l.selfSeries*(1-(-W+(1+W)*(Δ*l.P))) = 1
  massL : (1-Δ*l.P)*l.massSeries = 1
  massR : l.massSeries*(1-Δ*l.P) = 1

/-- Pair the incoming vertex correction with the outgoing line. -/
def dressed (W : R) (l : Line R) := l.P*(l.selfSeries*(1+W))

theorem shifted_inverse (l : Line R) (W Δ : R) (h : Valid l W Δ) :
    (l.D-Δ)*dressed W l = 1 ∧ dressed W l*(l.D-Δ) = 1 := by
  have series := all_orders _ W W _ _ _ rfl rfl h.dyson h.massL
  unfold dressed
  rw [series]
  constructor
  · have eq : (l.D-Δ)*l.P = 1-Δ*l.P := by
      calc
        _ = l.D*l.P-Δ*l.P := by grind
        _ = _ := by rw [h.left]
    rw [← Lean.Grind.Semiring.mul_assoc, eq, h.massL]
  · have eq : l.D-Δ = (1-Δ*l.P)*l.D := by
      calc
        _ = l.D-Δ*(l.P*l.D) := by rw [h.right]; grind
        _ = _ := by grind
    rw [eq, ← Lean.Grind.Semiring.mul_assoc,
        Lean.Grind.Semiring.mul_assoc l.P, h.massR]
    grind [h.right]

variable {α : Type}

/-- The final unpaired vertex carries one extra Z. -/
def chain (B prop : α → R) (last : R) : List α → R
  | [] => last
  | x::xs => B x * prop x * chain B prop last xs

theorem terminal_factor (B prop : α → R) (last Z : R) (xs : List α) :
    chain B prop (last*Z) xs = chain B prop last xs * Z := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [chain, chain, ih]; grind

/-- Insert the extra photon at each internal gap, shifting the factors
to its left. No insertion can go outside the two terminal sites. -/
def inserted (B P Q : α → R) (G last : R) : List α → R
  | [] => 0
  | x::xs =>
      B x * (Q x * G * P x) * chain B P last xs +
      B x * Q x * inserted B P Q G last xs

theorem telescope (B P Q : α → R) (G last : R) (xs : List α)
    (line : ∀ x ∈ xs, P x - Q x = Q x * G * P x) :
    chain B P last xs - chain B Q last xs = inserted B P Q G last xs := by
  induction xs with
  | nil => simp only [chain, inserted]; grind
  | cons x xs ih =>
    rw [chain, chain, inserted, ← line x (by simp),
        ← ih (fun y hy => line y (by simp [hy]))]
    grind

/-- The order-h Ward step. W and Δ are lower-order series. The same
surplus terminal factor multiplies self and vertex cores. -/
theorem prepared_ward (B : α → R) (p q : α → Line R) (G last W Δ : R)
    (xs : List α) (valid : ∀ x ∈ xs, Valid (p x) W Δ ∧ Valid (q x) W Δ)
    (momentum : ∀ x ∈ xs, (q x).D - (p x).D = G) :
    chain B (dressed W ∘ p) (last*(1+W)) xs -
    chain B (dressed W ∘ q) (last*(1+W)) xs =
      inserted B (dressed W ∘ p) (dressed W ∘ q) G last xs * (1+W) := by
  have line (x) (hx : x ∈ xs) :
      dressed W (p x) - dressed W (q x) = dressed W (q x)*G*dressed W (p x) := by
    apply ward_line _ _ ((p x).D-Δ) ((q x).D-Δ)
    · exact (shifted_inverse _ _ _ (valid x hx).1).1
    · exact (shifted_inverse _ _ _ (valid x hx).2).2
    · rw [← momentum x hx]; grind
  rw [terminal_factor, terminal_factor,
      ← telescope B (dressed W ∘ p) (dressed W ∘ q) G last xs line]
  grind

end Ordered

section Projection
variable {K : Type} [Lean.Grind.CommRing K]

/-- Constant and linear coefficients of the prepared self-energy at
the physical pole. The Ward limit gives the negative slope for the
corresponding bare vertex. These conditions fix both local insertions. -/
theorem on_shell (sigma slope mass wave vertex : K)
    (pole : sigma + mass = 0)
    (residue : slope - wave = 0)
    (thomson : -slope + vertex = 0) :
    mass = -sigma ∧ wave = slope ∧ vertex = wave := by grind

/-- The genuine second bare-mass coefficient is independent of the
one-loop wavefunction coefficient. The on-shell projection acts on
the prepared amplitude, including its three children. -/
theorem second_pole (σ₁ σ₂ σm δ τ w : K)
    (first : σ₁ + δ = 0)
    (second : (σ₂ + w*σ₁ + δ*σm) + (τ + w*δ) = 0) :
    τ = -(σ₂ + δ*σm) := by grind

end Projection
end Forests

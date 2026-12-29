import Canon.FibonacciClass

/-!
Positivity over an ordered commutative ring. A table can preserve positive
square lengths of the vertices without being orthogonal in the given basis.
Positive lengths exist exactly when the invariant is positive. An orthogonal
table in the same class exists exactly when the invariant is a square.
-/

namespace Canon.Fibonacci
open Lean.Grind Charge
variable {K : Type} [CommRing K]

/-- F-moves preserve the tree lengths h(ab→e) h(ec→d). All entries are real. -/
def Preserved (h : Charge → Charge → Charge → K) (F : Table K) : Prop :=
  ∀ a b c d e x, e ∈ fuse a b → d ∈ fuse e c → x ∈ fuse a b → d ∈ fuse x c →
    (fuse b c).foldr (fun f acc => if d ∈ fuse a f then
      F a b c d e f * F a b c d x f * (h b c f * h a f d) + acc else acc) 0 =
    if e = x then h a b e * h e c d else 0

def Orthogonal (F : Table K) : Prop := Preserved (fun _ _ _ => 1) F

/-- Lengths of the normal form. Only the cup has a length other than one. -/
def lengths (a : K) : Charge → Charge → Charge → K
  | tau, tau, one => 1 + a
  | _, _, _ => 1

theorem preserved_normal {a : K} (root : a * a + a = 1) : Preserved (lengths a) (table a) := by
  intro a b c d e x h1 h2 h3 h4
  cases a <;> cases b <;> cases c <;> cases e <;> cases x <;>
    first
      | exact absurd h1 (by decide)
      | exact absurd h3 (by decide)
      | (cases d <;>
          first
            | exact absurd h2 (by decide)
            | exact absurd h4 (by decide)
            | (simp [table, lengths, fuse] <;> grind))

/-- Rescaling the basis multiplies square lengths by squares. -/
theorem preserved_gauge (G : Gauge K) {h : Charge → Charge → Charge → K} {F : Table K}
    (p : Preserved h F) :
    Preserved (fun a b c => G.v a b c * G.v a b c * h a b c) (transform G F) := by
  intro a b c d e x h1 h2 h3 h4
  have key := p a b c d e x h1 h2 h3 h4
  rw [sum_scale (fuse b c) (fun f => d ∈ fuse a f) _
    (fun f => F a b c d e f * F a b c d x f * (h b c f * h a f d))
    (G.v a b e * G.v e c d * (G.v a b x * G.v x c d)), key]
  · split
    · rename_i same
      subst same
      grind
    · grind
  · intro f _ _
    have g1 := G.inv b c f
    have g2 := G.inv a f d
    simp only [transform]
    generalize F a b c d e f = X
    generalize F a b c d x f = Y
    calc
      _ = G.v a b e * G.v e c d * (G.v a b x * G.v x c d) * (X * Y * (h b c f * h a f d)) *
          (G.v b c f * G.w b c f) * (G.v b c f * G.w b c f) *
          (G.v a f d * G.w a f d) * (G.v a f d * G.w a f d) := by grind
      _ = _ := by rw [g1, g2]; grind

theorem Same.preserved {h : Charge → Charge → Charge → K} {F F' : Table K} (s : Same F F')
    (p : Preserved h F) : Preserved h F' := by
  intro a b c d e x h1 h2 h3 h4
  rw [← p a b c d e x h1 h2 h3 h4, sum_scale (fuse b c) (fun f => d ∈ fuse a f) _
    (fun f => F a b c d e f * F a b c d x f * (h b c f * h a f d)) 1]
  · grind
  · intro f hf hd
    rw [s _ _ _ _ _ _ ⟨h1,h2,hf,hd⟩, s _ _ _ _ _ _ ⟨h3,h4,hf,hd⟩]
    grind

/-- Orthogonality of the two rows of the matrix block. -/
theorem cup_length {a : K} (root : a * a + a = 1) {h : Charge → Charge → Charge → K}
    (p : Preserved h (table a)) :
    a * (h tau tau one * h tau one tau) = h tau tau tau * h tau tau tau := by
  have := p tau tau tau tau one tau (by decide) (by decide) (by decide) (by decide)
  simp [table, fuse] at this
  have : a * (a * (h tau tau one * h tau one tau) - h tau tau tau * h tau tau tau) = 0 := by
    grind
  grind

/-- An orthogonal table over K exists in the class exactly when a is a square. -/
theorem orthogonal_iff {a : K} (root : a * a + a = 1) :
    (∃ F, Equivalent (table a) F ∧ Orthogonal F) ↔ ∃ w, w * w = a := by
  constructor
  · rintro ⟨F,e,o⟩
    obtain ⟨G,same⟩ := e.symm
    have p := cup_length root (same.preserved (preserved_gauge G o))
    have g1 := G.inv tau tau one
    have g2 := G.inv tau one tau
    let s := G.w tau tau one * G.w tau one tau
    refine ⟨G.v tau tau tau * G.v tau tau tau * s, ?_⟩
    have unit : G.v tau tau one * G.v tau one tau * s = 1 := by simp only [s]; grind
    generalize s = s at unit ⊢
    calc
      _ = G.v tau tau tau * G.v tau tau tau * 1 * (G.v tau tau tau * G.v tau tau tau * 1) *
          (s * s) := by grind
      _ = a * (G.v tau tau one * G.v tau one tau * s) * (G.v tau tau one * G.v tau one tau * s) :=
        by rw [← p]; grind
      _ = a := by rw [unit]; grind
  · rintro ⟨w,hw⟩
    let G : Gauge K := {
      v := fun a b c => match a, b, c with
        | tau, tau, one => w
        | _, _, _ => 1
      w := fun p q r => match p, q, r with
        | tau, tau, one => w * (1 + a)
        | _, _, _ => 1
      inv := by intro a b c; cases a <;> cases b <;> cases c <;> grind }
    refine ⟨transform G (table a), ⟨G, fun _ _ _ _ _ _ _ => rfl⟩, ?_⟩
    intro a b c d e x h1 h2 h3 h4
    cases a <;> cases b <;> cases c <;> cases e <;> cases x <;>
      first
        | exact absurd h1 (by decide)
        | exact absurd h3 (by decide)
        | (cases d <;>
            first
              | exact absurd h2 (by decide)
              | exact absurd h4 (by decide)
              | (simp [transform, G, table, fuse] <;> grind))

section Order
variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

def Positive (h : Charge → Charge → Charge → K) : Prop := ∀ a b c, c ∈ fuse a b → 0 < h a b c

/-- A consistent table preserves positive lengths exactly when a > 0. -/
theorem positive_iff {F : Table K} (units : UnitsInvertible F) (pentagon : Pentagon F) :
    (∃ h, Positive h ∧ Preserved h F) ↔ 0 < invariant F := by
  obtain ⟨⟨G,hG⟩,root⟩ := classification F units pentagon
  have square (x : K) (y : K) (h : x * y = 1) : 0 < x * x := by
    have nonzero : x ≠ 0 := by
      rintro rfl
      have := OrderedRing.zero_lt_one (R := K)
      grind
    have := OrderedRing.sq_pos nonzero
    grind
  constructor
  · rintro ⟨h,pos,p⟩
    have c := cup_length root (hG.preserved (preserved_gauge G p))
    have lengthen (a b c : Charge) (m : c ∈ fuse a b) : 0 < G.v a b c * G.v a b c * h a b c :=
      OrderedRing.mul_pos (square _ _ (G.inv a b c)) (pos a b c m)
    have l1 := OrderedRing.mul_pos (lengthen tau tau one (by decide)) (lengthen tau one tau (by decide))
    have l2 := OrderedRing.mul_pos (lengthen tau tau tau (by decide)) (lengthen tau tau tau (by decide))
    rw [← c] at l2
    rcases OrderedRing.mul_pos_iff.mp l2 with ⟨h,_⟩ | ⟨_,h⟩
    · exact h
    · grind
  · intro pos
    obtain ⟨G',hG'⟩ := Equivalent.symm ⟨G,hG⟩
    refine ⟨_, ?_, hG'.preserved (preserved_gauge G' (preserved_normal root))⟩
    intro a b c _
    apply OrderedRing.mul_pos (square _ _ (G'.inv a b c))
    have := OrderedRing.zero_lt_one (R := K)
    cases a <;> cases b <;> cases c <;> simp only [lengths] <;> grind

/-- Exactly one of two conjugate classes is positive. -/
theorem one_positive {a : K} (root : a * a + a = 1) : 0 < a ↔ ¬0 < -1 - a := by
  have one := OrderedRing.zero_lt_one (R := K)
  constructor
  · intro h
    grind
  · intro h
    apply Classical.byContradiction
    intro small
    have : a * (a + 1) = 1 := by grind
    have := OrderedRing.mul_nonpos_of_nonpos_of_nonneg (a := a) (b := a + 1) (by grind) (by grind)
    grind

/-- In a negative class the invariant entry already exceeds one in size. -/
theorem entry_exceeds {a : K} (root : a * a + a = 1) (small : a < 0) : 1 < a * a := by grind

end Order

end Canon.Fibonacci

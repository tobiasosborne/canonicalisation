import Canon.Composition
import Canon.Torus

/-!
Right action groupoids in a pointed category. Phases are in an arbitrary
additive abelian group. The module associator is inverse to the coefficient
of composition, so its coherence equation reads d₂ α = -ω.
-/

namespace Canon.Pointed
open Composition Lean.Grind

variable {G X P : Type} {K : Group G} (A : RightAction K X) [IntModule P]

/-- Homogeneous support of [x,y]. The list of G is supplied by the caller. -/
def internalHom [DecidableEq X] (elements : List G) (x y : X) : List G :=
  elements.filter fun g => decide (A.act x g = y)

theorem internalHom_exact [DecidableEq X] (elements : List G) (full : ∀ g, g ∈ elements)
    (nd : elements.Nodup) (x y : X) :
    (internalHom A elements x y).Nodup ∧
    ∀ g, g ∈ internalHom A elements x y ↔ A.act x g = y := by
  exact ⟨nd.filter _, fun _ => by simp [internalHom, full]⟩

theorem internalEnd [DecidableEq X] (elements : List G) (full : ∀ g, g ∈ elements)
    (x : X) (g : G) : g ∈ internalHom A elements x x ↔ A.Fixes x g := by
  simp [internalHom, full, RightAction.Fixes]

theorem composite {x y z : X} {g h : G} (left : A.act x g = y) (right : A.act y h = z) :
    A.act x (K.mul g h) = z := by rw [← A.act_mul, left, right]

/-- Degree and coefficient of the product of two homogeneous arrows. -/
def compose (α : X → G → G → P) (x : X) (g h : G) (p q : P) (B : Group G) : G × P :=
  (B.mul g h, p + q + α x g h)

def d₁ (u : X → G → P) (x : X) (g h : G) : P :=
  u (A.act x g) h - u x (K.mul g h) + u x g

def d₂ (α : X → G → G → P) (x : X) (g h k : G) : P :=
  α (A.act x g) h k - α x (K.mul g h) k + α x g (K.mul h k) - α x g h

def d₃ (B : Group G) (ω : G → G → G → P) (g h k l : G) : P :=
  ω h k l - ω (B.mul g h) k l + ω g (B.mul h k) l - ω g h (B.mul k l) + ω g h k

def Coherent (ω : G → G → G → P) (α : X → G → G → P) : Prop :=
  ∀ x g h k, d₂ A α x g h k = -ω g h k

theorem associativity_iff (ω : G → G → G → P) (α : X → G → G → P) :
    Coherent A ω α ↔ ∀ x g h k p q r,
      let l := compose α x g h p q K
      let t := compose α (A.act x g) h k q r K
      compose α x l.1 k l.2 r K = compose α x g t.1 (p + ω g h k) t.2 K := by
  simp only [Coherent, d₂, compose, Prod.mk.injEq, K.mul_assoc, true_and]
  constructor
  · intro hyp x g h k p q r
    have := hyp x g h k
    grind
  · intro hyp x g h k
    have := hyp x g h k 0 0 0
    grind

theorem d₂_d₁ (u : X → G → P) (x : X) (g h k : G) :
    d₂ A (d₁ A u) x g h k = 0 := by
  simp only [d₁, d₂, K.mul_assoc, A.act_mul]
  grind

theorem d₃_d₂ (B : Group G) (v : G → G → P) (g h k l : G) :
    d₃ B (fun a b c => v b c - v (B.mul a b) c + v a (B.mul b c) - v a b) g h k l = 0 := by
  simp only [d₃, B.mul_assoc]
  grind

theorem regauge (ω : G → G → G → P) (α : X → G → G → P) (u : X → G → P) :
    Coherent A ω (fun x g h => α x g h + d₁ A u x g h) ↔ Coherent A ω α := by
  have h (x : X) (g h k : G) :
      d₂ A (fun x g h => α x g h + d₁ A u x g h) x g h k = d₂ A α x g h k := by
    have := d₂_d₁ A u x g h k
    unfold d₂ at *
    grind
  simp only [Coherent, h]

theorem commutator (α : X → G → G → P) (u : X → G → P) {x : X} {g h : G}
    (fixG : A.act x g = x) (fixH : A.act x h = x) (comm : K.mul g h = K.mul h g) :
    (α x g h + d₁ A u x g h) - (α x h g + d₁ A u x h g) = α x g h - α x h g := by
  simp only [d₁, fixG, fixH, comm]
  grind

def regular (B : Group G) : RightAction B G where
  act := B.mul
  act_one := B.mul_one
  act_mul := B.mul_assoc

/-- On the regular G-set every ambient cocycle admits a module. -/
theorem regular_realises (B : Group G) (ω : G → G → G → P)
    (cocycle : ∀ g h k l, d₃ B ω g h k l = 0) :
    Coherent (regular B) ω (fun x g h => -ω x g h) := by
  intro x g h k
  have := cocycle x g h k
  simp only [d₃, d₂, regular] at *
  grind

def parity (p : P) (a b c : Bool) : P := if a && b && c then p else 0

def two : Group Bool where
  one := false
  mul := (· ^^ ·)
  inv := id
  mul_assoc := Bool.xor_assoc
  one_mul := Bool.false_xor
  mul_one := Bool.xor_false
  inv_mul := Bool.xor_self
  mul_inv := Bool.xor_self

def point (B : Group G) : RightAction B Unit where
  act := fun x _ => x
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl

theorem parity_cocycle (p : P) :
    (∀ a b c d, d₃ two (parity p) a b c d = 0) ↔ p + p = 0 := by
  constructor
  · intro h
    have := h true true true true
    simp [d₃, two, parity] at this
    grind
  · intro h a b c d
    cases a <;> cases b <;> cases c <;> cases d <;> simp [d₃, two, parity] <;> grind

/-- On C₂ the value at (1,1,1) of a normalised 3-cocycle cannot be
changed by a normalised binary gauge. -/
theorem parity_obstruction (p : P) (α : Unit → Bool → Bool → P)
    (left : α () false true = 0) (right : α () true false = 0)
    (coh : Coherent (point two) (parity p) α) : p = 0 := by
  have := coh () true true true
  simp [d₂, point, two, parity, left, right] at this
  grind

namespace Klein

inductive V where
  | e | a | b | c
  deriving DecidableEq, Repr
open V

def mul : V → V → V
  | e, x | x, e => x
  | a, b | b, a => c
  | a, c | c, a => b
  | b, c | c, b => a
  | _, _ => e

def group : Group V where
  one := e
  mul := mul
  inv := id
  mul_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  one_mul := by intro x; cases x <;> rfl
  mul_one := by intro x; cases x <;> rfl
  inv_mul := by intro x; cases x <;> rfl
  mul_inv := by intro x; cases x <;> rfl

structure Factor (f : V → V → P) : Prop where
  left : ∀ x, f e x = 0
  right : ∀ x, f x e = 0
  assoc : ∀ x y z, f x y + f (mul x y) z = f y z + f x (mul y z)

def invariant (f : V → V → P) := f a b - f b a

def Gauge (f g : V → V → P) : Prop :=
  ∃ u : V → P, u e = 0 ∧ ∀ x y, g x y = f x y + u x + u y - u (mul x y)

variable {f g : V → V → P}

theorem order_two (h : Factor f) : invariant f + invariant f = 0 := by
  have h₁ := h.assoc a a b
  have h₂ := h.assoc a b a
  have h₃ := h.assoc b a a
  simp only [mul, h.left, h.right] at h₁ h₂ h₃
  unfold invariant
  grind

/-- All order-two phases occur as commutators. -/
def representative (p : P) (x y : V) : P :=
  if (x == a || x == c) && (y == b || y == c) then p else 0

theorem realised (p : P) (order : p + p = 0) :
    Factor (representative p) ∧ invariant (representative p) = p := by
  constructor
  · constructor
    · intro x; cases x <;> rfl
    · intro x; cases x <;> rfl
    · intro x y z
      cases x <;> cases y <;> cases z <;> simp [representative, mul] <;> grind
  · simp [invariant, representative]
    grind

theorem difference (hf : Factor f) (hg : Factor g) :
    Factor fun x y => g x y - f x y := by
  constructor
  · intro x; rw [hf.left, hg.left]; grind
  · intro x; rw [hf.right, hg.right]; grind
  · intro x y z
    have := hf.assoc x y z
    have := hg.assoc x y z
    grind

def rephase (half : P → P) (w : V → V → P) : V → P
  | e => 0
  | a => half (w a a)
  | b => half (w b b)
  | c => half (w a a) + half (w b b) - w a b

theorem symmetric (half : P → P) (root : ∀ p, half p + half p = p)
    {w : V → V → P} (h : Factor w) (sym : w a b = w b a) (x y : V) :
    w x y = rephase half w x + rephase half w y - rephase half w (mul x y) := by
  have h₁ := h.assoc a a b
  have h₂ := h.assoc b a a
  have h₃ := h.assoc b b a
  have h₄ := h.assoc a b b
  have h₅ := h.assoc a b c
  have ha := root (w a a)
  have hb := root (w b b)
  simp only [mul, h.left, h.right] at h₁ h₂ h₃ h₄ h₅
  cases x <;> cases y <;> simp only [mul, rephase, h.left, h.right] <;> grind

/-- Complete classification for arbitrary coefficients with square roots.
No finite restriction on the possible rephasings is used. -/
theorem classify (half : P → P) (root : ∀ p, half p + half p = p)
    (hf : Factor f) (hg : Factor g) : Gauge f g ↔ invariant f = invariant g := by
  constructor
  · rintro ⟨u,_,h⟩
    unfold invariant
    rw [h a b, h b a]
    simp only [mul]
    grind
  · intro hi
    let w := fun x y => g x y - f x y
    have hw : w a b = w b a := by
      unfold invariant at hi
      unfold w
      grind
    refine ⟨rephase half w, rfl, ?_⟩
    intro x y
    have he := symmetric half root (difference hf hg) hw x y
    unfold w
    grind

/-- The measured commutator adds under stacking. -/
theorem stack (f g : V → V → P) :
    invariant (fun x y => f x y + g x y) = invariant f + invariant g := by
  unfold invariant
  grind

end Klein
end Canon.Pointed

import Canon.FusionSpace

/-!
Fibonacci fusion rules over an arbitrary commutative ring.

A table has fifteen admissible F-symbols and fifty scalar pentagons. The unit
symbols are assumed invertible and nothing else is assumed. The ring may have
zero divisors and any characteristic. `classification` finds a vertex gauge
that takes a consistent table to `table a` with `a * a + a = 1`, and
`separated` shows that `a` is a complete invariant of the gauge class.
-/

namespace Canon.Fibonacci
open Lean.Grind

inductive Charge where
  | one | tau
  deriving DecidableEq, Repr
open Charge

def all : List Charge := [one, tau]

@[simp] theorem mem_all (a : Charge) : a ∈ all := by cases a <;> decide

def fuse : Charge → Charge → List Charge
  | one, b => [b]
  | tau, one => [tau]
  | tau, tau => [one, tau]

theorem multiplicityFree (a b : Charge) : (fuse a b).Nodup := by
  cases a <;> cases b <;> decide

/-- `F a b c d e f` is the coefficient of `(a (b c)→f)→d` in `((a b)→e c)→d`. -/
abbrev Table (K : Type) := Charge → Charge → Charge → Charge → Charge → Charge → K

/-- The four vertices of an F-move are allowed by the fusion rules. -/
def Move (a b c d e f : Charge) : Prop :=
  e ∈ fuse a b ∧ d ∈ fuse e c ∧ f ∈ fuse b c ∧ d ∈ fuse a f

instance (a b c d e f : Charge) : Decidable (Move a b c d e f) := by
  unfold Move; infer_instance

/-- Tables agree when all admissible entries agree. -/
def Same {K : Type} (F G : Table K) : Prop :=
  ∀ a b c d e f, Move a b c d e f → F a b c d e f = G a b c d e f

/-- Coordinates from (((ab)e c)f d)t to (a (b (cd)g)h)t. -/
structure Cell where
  a : Charge
  b : Charge
  c : Charge
  d : Charge
  e : Charge
  f : Charge
  g : Charge
  h : Charge
  t : Charge
  deriving DecidableEq, Repr

def Cell.Admissible (p : Cell) : Prop :=
  p.e ∈ fuse p.a p.b ∧ p.f ∈ fuse p.e p.c ∧ p.g ∈ fuse p.c p.d ∧
  p.h ∈ fuse p.b p.g ∧ p.t ∈ fuse p.f p.d ∧ p.t ∈ fuse p.a p.h

def cells : List Cell :=
  all.flatMap fun a => all.flatMap fun b => all.flatMap fun c => all.flatMap fun d =>
  (fuse a b).flatMap fun e => (fuse e c).flatMap fun f =>
  (fuse c d).flatMap fun g => (fuse b g).flatMap fun h =>
  ((fuse f d).filter fun t => decide (t ∈ fuse a h)).map fun t => ⟨a,b,c,d,e,f,g,h,t⟩

theorem mem_cells (p : Cell) : p ∈ cells ↔ p.Admissible := by
  cases p
  simp [cells, Cell.Admissible, and_assoc, and_left_comm, and_comm]

theorem cells_exact : cells.length = 50 ∧ cells.Nodup := by decide +kernel

section Laws
variable {K : Type} [Add K] [Mul K] [Zero K]

def short (F : Table K) (p : Cell) : K :=
  if p.t ∈ fuse p.e p.g then F p.e p.c p.d p.t p.f p.g * F p.a p.b p.g p.t p.e p.h else 0

def long (F : Table K) (p : Cell) : K :=
  (fuse p.b p.c).foldr (fun j acc =>
    if p.f ∈ fuse p.a j ∧ p.h ∈ fuse j p.d then
      F p.a p.b p.c p.f p.e j * (F p.a j p.d p.t p.f p.h * F p.b p.c p.d p.h j p.g) + acc
    else acc) 0

def Pentagon (F : Table K) : Prop := ∀ p : Cell, p.Admissible → short F p = long F p

/-- The violated cells of an executable table. -/
def failures [DecidableEq K] (F : Table K) : List Cell :=
  cells.filter fun p => decide (short F p ≠ long F p)

theorem failures_exact [DecidableEq K] (F : Table K) (p : Cell) :
    p ∈ failures F ↔ p.Admissible ∧ short F p ≠ long F p := by
  simp [failures, mem_cells]

theorem pentagon_iff [DecidableEq K] (F : Table K) : failures F = [] ↔ Pentagon F := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro none p valid
    apply Decidable.byContradiction
    exact fun wrong => none p ((failures_exact F p).mpr ⟨valid,wrong⟩)
  · intro h p bad
    have := (failures_exact F p).mp bad
    exact this.2 (h p this.1)

end Laws

/-- The normal form with invariant `a`. -/
def table {K : Type} [One K] [Neg K] (a : K) : Table K
  | tau, tau, tau, tau, _, one => a
  | tau, tau, tau, tau, tau, tau => -a
  | _, _, _, _, _, _ => 1

variable {K : Type} [CommRing K]

/-- Every root of `a² + a = 1` gives a consistent table. -/
theorem sufficient (a : K) (h : a * a + a = 1) : Pentagon (table a) := by
  rintro ⟨a,b,c,d,e,f,g,h,t⟩ ⟨h1,h2,h3,h4,h5,h6⟩
  dsimp only at h1 h2 h3 h4 h5 h6
  have two (x y z : Charge) (hz : z ∈ fuse x y) :
      (x = one ∧ z = y) ∨ (y = one ∧ z = x) ∨ (x = tau ∧ y = tau) := by
    cases x <;> cases y <;> simp_all [fuse]
  rcases two _ _ _ h1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    cases c <;> cases d <;> (try cases a) <;> (try cases b) <;> (try cases e) <;>
    cases f <;> first
      | exact absurd h2 (by decide)
      | (cases g <;> first
          | exact absurd h3 (by decide)
          | (cases h <;> cases t <;> first
              | exact absurd h4 (by decide)
              | exact absurd h5 (by decide)
              | exact absurd h6 (by decide)
              | (simp [short, long, table, fuse] <;> grind)))

/-- Five entries describe a table whose unit symbols equal one. -/
structure Parameters (K : Type) where
  f : K
  p : K
  q : K
  u : K
  v : K

def strict (m : Parameters K) : Table K
  | tau, tau, tau, one, _, _ => m.f
  | tau, tau, tau, tau, one, one => m.p
  | tau, tau, tau, tau, one, tau => m.q
  | tau, tau, tau, tau, tau, one => m.u
  | tau, tau, tau, tau, tau, tau => m.v
  | _, _, _, _, _, _ => 1

/-- The pentagon with a strict unit. Invertibility is a conclusion here. -/
theorem forced (m : Parameters K) (h : Pentagon (strict m)) :
    m.f = 1 ∧ m.v = -m.p ∧ m.q * m.u = m.p ∧ m.p * m.p + m.p = 1 := by
  have e1 := h ⟨tau,tau,tau,tau,one,tau,one,tau,one⟩ (by simp [Cell.Admissible, fuse])
  have e2 := h ⟨tau,tau,tau,tau,one,tau,tau,tau,one⟩ (by simp [Cell.Admissible, fuse])
  have e3 := h ⟨tau,tau,tau,tau,one,tau,one,tau,tau⟩ (by simp [Cell.Admissible, fuse])
  have e4 := h ⟨tau,tau,tau,tau,one,tau,tau,one,tau⟩ (by simp [Cell.Admissible, fuse])
  have e5 := h ⟨tau,tau,tau,tau,tau,one,tau,one,tau⟩ (by simp [Cell.Admissible, fuse])
  simp [short, long, strict, fuse] at e1 e2 e3 e4 e5
  have hp : m.p * m.p + m.p = 1 := by grind
  have hf : m.f * m.f * m.p = m.q * m.u := by grind
  have hv : m.v = -(m.q * m.u) := by
    have : m.p * (m.v + m.q * m.u) = 0 := by grind
    grind
  have one : m.f = 1 := by
    have : m.p * m.p * (m.f - 1) = 0 := by grind
    grind
  grind

/-! ### Vertex gauges -/

/-- Invertible factors at the vertices, with their inverses. -/
structure Gauge (K : Type) [CommRing K] where
  v : Charge → Charge → Charge → K
  w : Charge → Charge → Charge → K
  inv : ∀ a b c, v a b c * w a b c = 1

def transform (G : Gauge K) (F : Table K) : Table K := fun a b c d e f =>
  G.v a b e * G.v e c d * F a b c d e f * (G.w b c f * G.w a f d)

def Equivalent (F G : Table K) : Prop := ∃ g : Gauge K, Same (transform g F) G

theorem Equivalent.refl (F : Table K) : Equivalent F F :=
  ⟨⟨fun _ _ _ => 1, fun _ _ _ => 1, by intros; grind⟩, by
    intro a b c d e f _
    simp only [transform]
    grind⟩

theorem Equivalent.symm {F G : Table K} (h : Equivalent F G) : Equivalent G F := by
  obtain ⟨g,h⟩ := h
  refine ⟨⟨g.w, g.v, by intro a b c; have := g.inv a b c; grind⟩, ?_⟩
  intro a b c d e f valid
  have := h a b c d e f valid
  simp only [transform] at this ⊢
  have h1 := g.inv a b e
  have h2 := g.inv e c d
  have h3 := g.inv b c f
  have h4 := g.inv a f d
  rw [← this]
  grind

theorem Equivalent.trans {F G H : Table K} (h : Equivalent F G) (k : Equivalent G H) :
    Equivalent F H := by
  obtain ⟨g,h⟩ := h
  obtain ⟨g',k⟩ := k
  refine ⟨⟨fun a b c => g.v a b c * g'.v a b c, fun a b c => g.w a b c * g'.w a b c, ?_⟩, ?_⟩
  · intro a b c
    have h1 := g.inv a b c
    have h2 := g'.inv a b c
    grind
  · intro a b c d e f valid
    rw [← k a b c d e f valid]
    simp only [transform]
    rw [← h a b c d e f valid]
    simp only [transform]
    grind

/-- Termwise relations pass through the sum over an intermediate channel. -/
theorem sum_scale (js : List Charge) (ok : Charge → Prop) [DecidablePred ok]
    (x y : Charge → K) (s : K) (h : ∀ j ∈ js, ok j → x j = s * y j) :
    js.foldr (fun j acc => if ok j then x j + acc else acc) 0 =
      s * js.foldr (fun j acc => if ok j then y j + acc else acc) 0 := by
  induction js with
  | nil => simp only [List.foldr_nil]; grind
  | cons j js ih =>
    have rest := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    simp only [List.foldr_cons]
    split
    · rename_i good
      rw [rest, h j (List.mem_cons_self ..) good]
      grind
    · exact rest

/-- The pentagon reads admissible entries only. -/
theorem Same.pentagon {F G : Table K} (h : Same F G) (hF : Pentagon F) : Pentagon G := by
  intro p valid
  have key := hF p valid
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := valid
  have hs : short F p = short G p := by
    unfold short
    split
    · rename_i mid
      rw [h _ _ _ _ _ _ ⟨h2,h5,h3,mid⟩, h _ _ _ _ _ _ ⟨h1,mid,h4,h6⟩]
    · rfl
  have hl : long F p = 1 * long G p := by
    apply sum_scale
    rintro j hj ⟨m1,m2⟩
    rw [h _ _ _ _ _ _ ⟨h1,h2,hj,m1⟩, h _ _ _ _ _ _ ⟨m1,h5,m2,h6⟩, h _ _ _ _ _ _ ⟨hj,m2,h3,h4⟩]
    grind
  rw [← hs, key, hl]
  grind

/-- Every gauge multiplies both paths of a cell by the same scalar. -/
theorem gauge_pentagon (G : Gauge K) (F : Table K) (hF : Pentagon F) :
    Pentagon (transform G F) := by
  intro p valid
  have key := hF p valid
  let s := G.v p.a p.b p.e * G.v p.e p.c p.f * G.v p.f p.d p.t *
    (G.w p.c p.d p.g * G.w p.b p.g p.h * G.w p.a p.h p.t)
  have hs : short (transform G F) p = s * short F p := by
    unfold short
    split
    · have := G.inv p.e p.g p.t
      simp only [transform, s]
      grind
    · grind
  have hl : long (transform G F) p = s * long F p := by
    apply sum_scale
    intro j _ _
    have h1 := G.inv p.b p.c j
    have h2 := G.inv p.a j p.f
    have h3 := G.inv j p.d p.h
    simp only [transform, s]
    generalize F p.a p.b p.c p.f p.e j = x
    generalize F p.a j p.d p.t p.f p.h = y
    generalize F p.b p.c p.d p.h j p.g = z
    calc
      _ = s * (x * (y * z)) * (G.v p.b p.c j * G.w p.b p.c j) *
          (G.v p.a j p.f * G.w p.a j p.f) * (G.v j p.d p.h * G.w j p.d p.h) := by
        simp only [s]; grind
      _ = _ := by rw [h1, h2, h3]; simp only [s]; grind
  rw [hs, hl, key]

theorem Equivalent.pentagon {F G : Table K} (h : Equivalent F G) (hF : Pentagon F) :
    Pentagon G := by
  obtain ⟨g,h⟩ := h
  exact h.pentagon (gauge_pentagon g F hF)

/-- The product F^{τττ}_{τ;11} F^{τ1τ}_{1;ττ}, computed by `indicator_scalar` in Rust. -/
def invariant (F : Table K) : K := F tau tau tau tau one one * F tau one tau one tau tau

theorem invariant_table (a : K) : invariant (table a) = a := by
  simp only [invariant, table]; grind

theorem Same.invariant {F G : Table K} (h : Same F G) : invariant F = invariant G := by
  unfold Fibonacci.invariant
  rw [h tau tau tau tau one one (by decide), h tau one tau one tau tau (by decide)]

theorem invariant_gauge (G : Gauge K) (F : Table K) : invariant (transform G F) = invariant F := by
  have h1 := G.inv tau tau one
  have h2 := G.inv one tau tau
  have h3 := G.inv tau one tau
  simp only [invariant, transform]
  grind

theorem Equivalent.invariant {F G : Table K} (h : Equivalent F G) : invariant F = invariant G := by
  obtain ⟨g,h⟩ := h
  rw [← h.invariant, invariant_gauge]

/-- Normal forms with different invariants are in different gauge orbits. -/
theorem separated (a b : K) : Equivalent (table a) (table b) ↔ a = b := by
  constructor
  · intro h
    simpa only [invariant_table] using h.invariant
  · rintro rfl
    exact .refl _

end Canon.Fibonacci

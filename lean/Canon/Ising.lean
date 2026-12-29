import Std

/-!
Scalar pentagons for the fixed-species Ising defect. All arithmetic here
uses pairs of integers representing a + b√2. An F entry is stored doubled,
so that a two-step path needs an extra factor of two. No division or
rounding occurs when comparing paths.
-/
namespace Canon.Ising

inductive Charge where
  | one | psi | sigma
  deriving DecidableEq, Repr
open Charge

def all : List Charge := [one, psi, sigma]

@[simp] theorem mem_all (a : Charge) : a ∈ all := by cases a <;> decide

def fuse : Charge → Charge → List Charge
  | one, b => [b]
  | a, one => [a]
  | psi, psi => [one]
  | sigma, sigma => [one, psi]
  | _, _ => [sigma]

theorem multiplicityFree (a b : Charge) : (fuse a b).Nodup := by
  cases a <;> cases b <;> decide

abbrev Scalar := Int × Int

def times (x y : Scalar) : Scalar :=
  (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def plus (x y : Scalar) : Scalar := (x.1 + y.1, x.2 + y.2)

abbrev Table := Charge → Charge → Charge → Charge → Charge → Charge → Scalar

/-- Twice F^{abc}_t[l,r] in the ordered channels one, psi. Only read
on admissible triples. `bad` reverses the bottom right sign. -/
def entry (neg bad : Bool) : Table
  | sigma, sigma, sigma, sigma, l, r =>
    (0, if neg ^^ (!bad && l == psi && r == psi) then -1 else 1)
  | psi, sigma, psi, sigma, _, _
  | sigma, psi, sigma, psi, _, _ => (-2, 0)
  | _, _, _, _, _, _ => (2, 0)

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

def short (F : Table) (p : Cell) : Scalar :=
  if p.t ∈ fuse p.e p.g then
    times (2, 0) (times (F p.e p.c p.d p.t p.f p.g) (F p.a p.b p.g p.t p.e p.h))
  else (0, 0)

def long (F : Table) (p : Cell) : Scalar :=
  (fuse p.b p.c).foldr (fun j acc =>
    if p.f ∈ fuse p.a j ∧ p.h ∈ fuse j p.d then
      plus (times (F p.a p.b p.c p.f p.e j)
        (times (F p.a j p.d p.t p.f p.h) (F p.b p.c p.d p.h j p.g))) acc
    else acc) (0, 0)

def failures (F : Table) : List Cell := cells.filter fun p => decide (short F p ≠ long F p)

theorem failures_exact (F : Table) (p : Cell) :
    p ∈ failures F ↔ p.Admissible ∧ short F p ≠ long F p := by
  simp [failures, mem_cells]

set_option maxHeartbeats 4000000 in
theorem cells_exact : cells.length = 136 ∧ cells.Nodup := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem pentagon (neg : Bool) (p : Cell) (valid : p.Admissible) :
    short (entry neg false) p = long (entry neg false) p := by
  have ok : failures (entry neg false) = [] := by cases neg <;> decide +kernel
  apply Classical.byContradiction
  intro miss
  have h := (failures_exact _ _).mpr ⟨valid, miss⟩
  simp [ok] at h

set_option maxHeartbeats 4000000 in
theorem corruption (neg : Bool) : (failures (entry neg true)).length = 12 := by
  cases neg <;> decide +kernel

section Gauge

variable {P : Type} [Lean.Grind.IntModule P]

abbrev Vertex (P : Type) := Charge → Charge → Charge → P

/-- Additive phase of a change of basis at the four vertices of an F move. -/
def shift (u : Vertex P) (a b c t l r : Charge) : P :=
  u a b l + u l c t - u b c r - u a r t

def boundary (u : Vertex P) (p : Cell) : P :=
  u p.a p.b p.e + u p.e p.c p.f + u p.f p.d p.t -
    u p.c p.d p.g - u p.b p.g p.h - u p.a p.h p.t

theorem short_shift (u : Vertex P) (p : Cell) :
    shift u p.e p.c p.d p.t p.f p.g + shift u p.a p.b p.g p.t p.e p.h =
    boundary u p := by unfold shift boundary; grind

theorem long_shift (u : Vertex P) (p : Cell) (j : Charge) :
    shift u p.a p.b p.c p.f p.e j + shift u p.a j p.d p.t p.f p.h +
    shift u p.b p.c p.d p.h j p.g = boundary u p := by unfold shift boundary; grind

/-- The correction for non-strict unit bases is a second F-symbol. -/
theorem zigzag (u : Vertex P) (a : Charge) :
    shift u a a a a one one + shift u a one a one a a = 0 := by
  unfold shift
  grind

theorem indicator_invariant (u : Vertex P) (left : u one sigma sigma = 0)
    (right : u sigma one sigma = 0) : shift u sigma sigma sigma sigma one one = 0 := by
  unfold shift
  grind

/-- Neither the phase at the vacuum channel nor its magnitude changes
under any normalised vertex gauge. The two tables already differ here. -/
theorem distinct : entry false false sigma sigma sigma sigma one one = (0, 1) ∧
    entry true false sigma sigma sigma sigma one one = (0, -1) := by decide

end Gauge

/-- The nontrivial order-two SPT multiplies the all-odd block by -1. -/
def stack (F : Table) : Table := fun a b c t l r =>
  let x := F a b c t l r
  if a == sigma && b == sigma && c == sigma && t == sigma then (-x.1, -x.2) else x

theorem stack_exact (neg : Bool) : stack (entry neg false) = entry (!neg) false := by
  funext a b c t l r
  cases a <;> cases b <;> cases c <;> cases t <;> try rfl
  cases neg <;> cases l <;> cases r <;> decide

/-- Multiplicities in order one, psi, sigma. Fusion by sigma sends both
invertibles to sigma and sigma to their direct sum. -/
def step (v : Nat × Nat × Nat) : Nat × Nat × Nat := (v.2.2, v.2.2, v.1 + v.2.1)

def powers : Nat → Nat × Nat × Nat
  | 0 => (1, 0, 0)
  | n+1 => step (powers n)

theorem odd (n : Nat) : powers (2*n+1) = (0, 0, 2^n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega, powers, powers, ih, Nat.pow_succ]
    simp [step, Nat.mul_two]

theorem even (n : Nat) : powers (2*n+2) = (2^n, 2^n, 0) := by
  rw [powers, odd]; rfl

theorem million : powers 1000000 = (2^499999, 2^499999, 0) := even 499999

/-- A fibre functor to vector spaces induces a unital dimension character. -/
theorem no_dimension (p s : Nat) (inv : p*p = 1) (square : s*s = 1+p) : False := by
  have hp : p = 1 := by
    by_cases small : p ≤ 1
    · cases p <;> simp_all
    · have big : 2 ≤ p := by omega
      have := Nat.mul_le_mul big big
      omega
  by_cases small : s ≤ 1
  · have := Nat.mul_le_mul small small
    omega
  · have big : 2 ≤ s := by omega
    have := Nat.mul_le_mul big big
    omega

/-- Lift the test to Ising × Vec(Z₂). The extra e-bit on every edge
is forced by the four leaves, including on both competing paths. -/
structure Bits where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq

def extensions : List Bits :=
  [false, true].flatMap fun a => [false, true].flatMap fun b =>
  [false, true].flatMap fun c => [false, true].map fun d => ⟨a,b,c,d⟩

theorem extensions_exact : extensions.length = 16 ∧ extensions.Nodup ∧ ∀ u, u ∈ extensions := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def Ends (u : Bits) (e f g h t : Bool) : Prop :=
  e = (u.a ^^ u.b) ∧ f = (e ^^ u.c) ∧ g = (u.c ^^ u.d) ∧
  h = (u.b ^^ g) ∧ t = (f ^^ u.d) ∧ t = (u.a ^^ h)

theorem bits_forced (u : Bits) (e f g h t : Bool) :
    Ends u e f g h t ↔ e = (u.a ^^ u.b) ∧ f = (u.a ^^ u.b ^^ u.c) ∧
    g = (u.c ^^ u.d) ∧ h = (u.b ^^ u.c ^^ u.d) ∧ t = (u.a ^^ u.b ^^ u.c ^^ u.d) := by
  unfold Ends
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,_⟩; simp
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩; simp

theorem intermediate (u : Bits) {e f g h t : Bool} (he : Ends u e f g h t) :
    t = (e ^^ g) ∧
    (∀ j, (j = (u.b ^^ u.c) ∧ f = (u.a ^^ j) ∧ h = (j ^^ u.d)) ↔ j = (u.b ^^ u.c)) := by
  rcases he with ⟨rfl,rfl,rfl,rfl,rfl,_⟩
  simp

theorem product_count : cells.length * extensions.length = 2176 := by
  rw [cells_exact.1, extensions_exact.1]

end Canon.Ising

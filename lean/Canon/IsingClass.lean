import Canon.Ising

/-!
Derive the Ising associator from the pentagon. In strict unit gauge fix
F(ψψσ), F(σψσ;1), F(ψσσ;1) to one. The eleven remaining coordinates
are unconstrained inputs. No nondegeneracy or characteristic assumption
is needed for the reduced polynomial calculation.
-/

namespace Canon.Ising.Reduced
open Charge Lean.Grind

structure Parameters (K : Type) where
  w : K
  beta : K
  gamma : K
  p : K
  q : K
  r : K
  s : K
  t : K
  u : K
  v : K
  z : K

variable {K : Type} [CommRing K]

def F (m : Parameters K) : Charge → Charge → Charge → Charge → Charge → Charge → K
  | psi, psi, psi, _, _, _ => m.w
  | psi, sigma, psi, sigma, _, _ => m.beta
  | sigma, psi, psi, _, _, _ => m.gamma
  | psi, sigma, sigma, psi, _, _ => m.p
  | sigma, psi, sigma, psi, _, _ => m.q
  | sigma, sigma, psi, one, _, _ => m.r
  | sigma, sigma, psi, psi, _, _ => m.s
  | sigma, sigma, sigma, sigma, one, one => m.t
  | sigma, sigma, sigma, sigma, one, psi => m.u
  | sigma, sigma, sigma, sigma, psi, one => m.v
  | sigma, sigma, sigma, sigma, psi, psi => m.z
  | sigma, sigma, sigma, sigma, _, _ => m.t
  | _, _, _, _, _, _ => 1

def solution (t : K) : Parameters K := ⟨1,-1,1,1,-1,1,1,t,t,t,-t⟩

def left (m : Parameters K) (p : Cell) :=
  if p.t ∈ fuse p.e p.g then F m p.e p.c p.d p.t p.f p.g * F m p.a p.b p.g p.t p.e p.h
  else 0

def right (m : Parameters K) (p : Cell) :=
  (fuse p.b p.c).foldr (fun j acc =>
    if p.f ∈ fuse p.a j ∧ p.h ∈ fuse j p.d then
      F m p.a p.b p.c p.f p.e j *
        (F m p.a j p.d p.t p.f p.h * F m p.b p.c p.d p.h j p.g) + acc
    else acc) 0

def Pentagon (m : Parameters K) : Prop :=
  ∀ c : Cell, c.Admissible → left m c = right m c

/-- Eleven instances of the actual pentagon force the entire reduced table. -/
theorem forced (m : Parameters K) (h : Pentagon m) :
    m = solution m.t ∧ 2 * m.t * m.t = 1 := by
  have hp : m.p = 1 := by
    have := h ⟨psi,psi,sigma,sigma,one,sigma,one,psi,one⟩ (by simp [Cell.Admissible, fuse])
    change 1 * 1 = 1 * (1 * m.p) + 0 at this
    grind
  have hw : m.w = 1 := by
    have := h ⟨psi,psi,sigma,sigma,one,sigma,psi,one,psi⟩ (by simp [Cell.Admissible, fuse])
    change 1 * m.w = 1 * (m.p * 1) + 0 at this
    grind
  have hg : m.gamma = 1 := by
    have := h ⟨sigma,psi,psi,sigma,sigma,sigma,sigma,sigma,one⟩ (by simp [Cell.Admissible, fuse])
    change 1 * 1 = m.gamma * (1 * 1) + 0 at this
    grind
  have hq : m.q = m.beta := by
    have := h ⟨psi,sigma,psi,sigma,sigma,sigma,sigma,one,psi⟩ (by simp [Cell.Admissible, fuse])
    change m.q * m.p = m.beta * (m.p * 1) + 0 at this
    grind
  have hs : m.s = m.r := by
    have := h ⟨psi,sigma,sigma,psi,sigma,one,sigma,one,psi⟩ (by simp [Cell.Admissible, fuse])
    change m.s * m.p = 1 * (m.w * m.r) + 0 at this
    grind
  have hr : m.r * m.r = 1 := by
    have := h ⟨sigma,sigma,psi,psi,one,psi,one,sigma,one⟩ (by simp [Cell.Admissible, fuse])
    change 1 * 1 = m.s * (m.r * m.gamma) + 0 at this
    grind
  have hv : m.v = m.t := by
    have := h ⟨psi,sigma,sigma,sigma,sigma,one,one,sigma,sigma⟩ (by simp [Cell.Admissible, fuse])
    change m.t * 1 = 1 * (1 * m.v) + 0 at this
    grind
  have hu : m.t = m.u * m.r := by
    have := h ⟨sigma,sigma,sigma,psi,one,sigma,sigma,one,sigma⟩ (by simp [Cell.Admissible, fuse])
    change 1 * m.t = m.u * (m.gamma * m.r) + 0 at this
    grind
  have hz : m.z = m.beta * m.u := by
    have := h ⟨psi,sigma,sigma,sigma,sigma,one,psi,sigma,sigma⟩ (by simp [Cell.Admissible, fuse])
    change m.u * m.beta = 1 * (1 * m.z) + 0 at this
    grind
  have he : 1 = m.t * m.t + m.u * m.v := by
    have := h ⟨sigma,sigma,sigma,sigma,one,sigma,one,sigma,one⟩ (by simp [Cell.Admissible, fuse])
    change 1 * 1 = m.t * (1 * m.t) + (m.u * (1 * m.v) + 0) at this
    grind
  have hn : 0 = m.t * m.t + m.u * m.q * m.v := by
    have := h ⟨sigma,sigma,sigma,sigma,one,sigma,one,sigma,psi⟩ (by simp [Cell.Admissible, fuse])
    change 0 = m.t * (1 * m.t) + (m.u * (m.q * m.v) + 0) at this
    grind
  have r : m.r = 1 := by grind
  have q : m.q = -1 := by grind
  cases m
  simp only [solution, Parameters.mk.injEq] at *
  grind

attribute [local instance] Lean.Grind.Ring.intCast

/-- Send √2 to 2t. This works over every commutative ring satisfying
2t² = 1, with no choice of embedding into the complex numbers. -/
def evaluate (t : K) (x : Scalar) := (x.1 : K) + (x.2 : K) * (2*t)

theorem eval_times (t : K) (h : 2*t*t = 1) (x y : Scalar) :
    evaluate t (times x y) = evaluate t x * evaluate t y := by
  simp only [evaluate, times]
  grind

theorem eval_plus (t : K) (x y : Scalar) :
    evaluate t (plus x y) = evaluate t x + evaluate t y := by
  simp only [evaluate, plus]
  grind

set_option maxHeartbeats 1500000 in
theorem eval_entry (t : K) (a b c d l r : Charge) :
    evaluate t (entry false false a b c d l r) = 2 * F (solution t) a b c d l r := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [F, solution, entry, evaluate] <;> try grind
  cases l <;> cases r <;> simp <;> grind

theorem eval_short (t : K) (h : 2*t*t = 1) (p : Cell) :
    evaluate t (short (entry false false) p) = 8 * left (solution t) p := by
  unfold short left
  split
  · rw [eval_times _ h, eval_times _ h, eval_entry, eval_entry]
    simp only [evaluate]
    grind
  · simp only [evaluate]; grind

theorem eval_long (t : K) (h : 2*t*t = 1) (p : Cell) :
    evaluate t (long (entry false false) p) = 8 * right (solution t) p := by
  unfold long right
  generalize fuse p.b p.c = js
  induction js with
  | nil => simp only [List.foldr_nil, evaluate]; grind
  | cons j js ih =>
    simp only [List.foldr_cons]
    split
    · rw [eval_plus, ih, eval_times _ h, eval_times _ h, eval_entry, eval_entry, eval_entry]
      grind
    · exact ih

theorem cancel_two {t a b : K} (h : 2*t*t = 1) (he : 2*a = 2*b) : a = b := by
  calc
    _ = 2*a*t*t := by grind
    _ = 2*b*t*t := by rw [he]
    _ = _ := by grind

theorem sufficient (t : K) (h : 2*t*t = 1) : Pentagon (solution t) := by
  intro p valid
  have he := congrArg (evaluate t) (pentagon false p valid)
  rw [eval_short _ h, eval_long _ h] at he
  apply cancel_two h
  apply cancel_two h
  apply cancel_two h
  grind

theorem classification (m : Parameters K) :
    Pentagon m ↔ m = solution m.t ∧ 2*m.t*m.t = 1 := by
  refine ⟨forced m, ?_⟩
  rintro ⟨eq,h⟩
  rw [eq]
  exact sufficient _ h

end Canon.Ising.Reduced
